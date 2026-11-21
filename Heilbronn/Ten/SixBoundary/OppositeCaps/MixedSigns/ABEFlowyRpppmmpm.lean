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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRpppmm

/-! The scalar contradiction of the AB/EF route Rpppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmmpm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,8) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-38907272511/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-169334849/88000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((46947517701/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-96003216031/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-40136248281/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1588445261/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-33189315049/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-26481992093/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-538666861559/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-245811876747/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-13820754869/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-20058798773493/121000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,8) true) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht12 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (0,8,7) true) :: tb20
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

def seeds : List Endpoint := [⟨149, false, (5128436581/11000000000)⟩, ⟨145, false, (102223188881/200000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨135, false, (841757/1000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨239, false, (687619/1000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨26, false, (175756289793/1000000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨23, false, (13765444761/40000000000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (26181911293/250000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3095497779819/11000000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (101102777083/1000000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨349, true, (2875100660259/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (1961415863/10000000000)⟩, ⟨134, true, (97776811119/200000000000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (409059920733/1000000000000)⟩, ⟨249, true, (1047382027709/2750000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (5886328041/62500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (115591076043/343750000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (5128436581/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((5128436581/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (102223188881/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((102223188881/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (7412217900707/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((7412217900707/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (2953541813/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((2953541813/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (841757/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((841757/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (6824926183/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((6824926183/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (404660860071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((404660860071/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (5940703705451/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((5940703705451/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (4332199101961/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((4332199101961/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (374408637127/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((374408637127/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (380005057819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((380005057819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (826321/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((826321/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (329547706561/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((329547706561/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (687619/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((687619/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (687619/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((687619/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (382287248221/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((382287248221/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (15257115781/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((15257115781/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (348283656019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((348283656019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (118597/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((118597/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (12778194859/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((12778194859/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (1072017028191/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((1072017028191/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (248026543579/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((248026543579/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (841757/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((841757/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (387379075711/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((387379075711/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (208308121089/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((208308121089/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (232472047713/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((232472047713/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (175756289793/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((175756289793/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (12132831441/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((12132831441/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (310694803917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((310694803917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (13765444761/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((13765444761/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (26181911293/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-26181911293/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3095497779819/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3095497779819/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (173679/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-173679/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,8) false (101102777083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-101102777083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8800073817/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8800073817/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (2875100660259/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-2875100660259/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (1961415863/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-1961415863/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (97776811119/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-97776811119/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (158243/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-158243/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (409059920733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-409059920733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (1047382027709/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1047382027709/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (5886328041/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-5886328041/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (115591076043/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-115591076043/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(1,[26, 169]), (-1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(1,[236, 169]), (-1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(1,[237, 69]), (-1,[379, 26]), (-1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 6 3 5 7 9
def clause : Clause := [[(1,[357, 69]), (-1,[579, 36]), (-1,[379, 56]), (-1,[359, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 9 0 2 7 8
def clause : Clause := [[(-1,[27, 389]), (1,[278, 39]), (-1,[78, 239]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (1,[457, 39]), (-1,[57, 349]), (-1,[47, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 8 0 3 7 9
def clause : Clause := [[(-1,[37, 589]), (-1,[379, 58]), (-1,[79, 358]), (1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,7,5,9,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [[(1,[34, 69]), (-1,[36, 49]), (-1,[39, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,3,1,8,9⟩
def clause : Clause := [[(-1,[13, 89]), (-1,[38, 19]), (1,[39, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(-1,[36, 679]), (-1,[67, 369]), (1,[69, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(1,[57, 679]), (-1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(1,[357, 679]), (-1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 3 2 4 5 9
def clause : Clause := [[(-1,[245, 39]), (-1,[459, 23]), (-1,[259, 34]), (1,[249, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 3 2 5 8 9
def clause : Clause := [[(-1,[258, 39]), (-1,[589, 23]), (1,[289, 35]), (-1,[259, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 9 5 6 7 8
def clause : Clause := [[(-1,[567, 389]), (-1,[678, 359]), (1,[578, 369]), (-1,[568, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 5 3 6 7 9
def clause : Clause := [[(-1,[367, 459]), (-1,[679, 345]), (-1,[379, 456]), (1,[369, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 7 9 3 4 5 6
def clause : Clause := [[(-1,[345, 679]), (-1,[456, 379]), (1,[356, 479]), (-1,[346, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 7 9 3 5 6 8
def clause : Clause := [[(1,[356, 789]), (-1,[568, 379]), (-1,[368, 579]), (-1,[358, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.supportPent (3,7,9,5,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨0,3,4,7,8⟩
def clause : Clause := [[(1,[34, 78]), (-1,[37, 48]), (-1,[38, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨3,0,4,5,9⟩
def clause : Clause := [[(-1,[34, 359]), (1,[35, 349]), (-1,[39, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (-1,[36, 349]), (1,[39, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨5,0,6,7,9⟩
def clause : Clause := [[(-1,[56, 579]), (1,[57, 569]), (-1,[59, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(1,[46, 568]), (-1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(1,[56, 679]), (-1,[67, 569]), (-1,[69, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,2,5,7,9⟩
def clause : Clause := [[(1,[256, 679]), (-1,[267, 569]), (-1,[269, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(1,[237, 679]), (-1,[267, 379]), (-1,[279, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (1,[278, 679]), (-1,[279, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(1,[367, 789]), (-1,[378, 679]), (-1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(1,[457, 679]), (-1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (1,[578, 679]), (-1,[579, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨8,3,4,5,7⟩
def clause : Clause := [[(-1,[348, 578]), (1,[358, 478]), (-1,[378, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(-1,[29, 379]), (-1,[39, 279]), (1,[79, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨9,0,4,5,1⟩
def clause : Clause := [[(-1,[49, 159]), (1,[59, 149]), (-1,[19, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨9,0,5,6,7⟩
def clause : Clause := [[(-1,[59, 679]), (-1,[69, 579]), (1,[79, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(1,[259, 679]), (-1,[269, 579]), (-1,[279, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨9,4,5,7,8⟩
def clause : Clause := [[(-1,[459, 789]), (1,[479, 589]), (-1,[489, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 0 4 5 6 7 9
def clause : Clause := [[(-1,[567, 49]), (1,[679, 45]), (-1,[579, 46]), (-1,[569, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(-1,[267, 59]), (1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(-1,[347, 68]), (-1,[478, 36]), (1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 6 3 5 8 9
def clause : Clause := [[(-1,[358, 69]), (-1,[589, 36]), (1,[389, 56]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 0 8 2 3 7 9
def clause : Clause := [[(1,[237, 89]), (-1,[379, 28]), (-1,[279, 38]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(-1,[356, 78]), (-1,[567, 38]), (1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (-1,[369, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 8 5 6 7 9
def clause : Clause := [[(-1,[567, 89]), (1,[679, 58]), (-1,[579, 68]), (-1,[569, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 9 2 3 5 7
def clause : Clause := [[(1,[235, 79]), (-1,[357, 29]), (-1,[257, 39]), (-1,[237, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 0 9 2 5 7 8
def clause : Clause := [[(-1,[257, 89]), (-1,[578, 29]), (-1,[278, 59]), (1,[258, 79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 9 3 5 6 7
def clause : Clause := [[(1,[356, 79]), (-1,[567, 39]), (-1,[367, 59]), (-1,[357, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 2 5 0 3 7 8
def clause : Clause := [[(1,[37, 258]), (-1,[378, 25]), (-1,[78, 235]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 2 5 0 6 7 9
def clause : Clause := [[(-1,[67, 259]), (1,[679, 25]), (-1,[79, 256]), (-1,[69, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 2 5 3 6 7 8
def clause : Clause := [[(1,[367, 258]), (-1,[678, 235]), (-1,[378, 256]), (-1,[368, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 2 5 4 6 7 8
def clause : Clause := [[(-1,[467, 258]), (1,[678, 245]), (-1,[478, 256]), (-1,[468, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 2 9 0 3 7 8
def clause : Clause := [[(1,[37, 289]), (-1,[378, 29]), (-1,[78, 239]), (-1,[38, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 2 9 3 6 7 8
def clause : Clause := [[(1,[367, 289]), (-1,[678, 239]), (-1,[378, 269]), (-1,[368, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 3 5 0 4 6 7
def clause : Clause := [[(-1,[46, 357]), (1,[467, 35]), (-1,[67, 345]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 4 7 0 3 6 8
def clause : Clause := [[(-1,[36, 478]), (-1,[368, 47]), (-1,[68, 347]), (1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 72], ⟨679, false, (179799/1000000)⟩⟩, ⟨.polynomial 1, [25, 89, 63], ⟨69, false, (71857/250000)⟩⟩, ⟨.polynomial 2, [85, 80, 60], ⟨34, true, (382141/1000000)⟩⟩, ⟨.polynomial 3, [86, 74, 54], ⟨38, true, (143551/500000)⟩⟩, ⟨.polynomial 3, [25, 87, 75], ⟨368, false, (377697/1000000)⟩⟩, ⟨.polynomial 4, [24, 82, 51], ⟨57, false, (45291/100000)⟩⟩, ⟨.polynomial 5, [76, 67, 55], ⟨239, true, (280181/1000000)⟩⟩, ⟨.polynomial 6, [71, 69, 39], ⟨129, true, (290727/1000000)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (290727/1000000)⟩, ⟨239, true, (280181/1000000)⟩, ⟨57, false, (45291/100000)⟩, ⟨368, false, (377697/1000000)⟩, ⟨38, true, (143551/500000)⟩, ⟨34, true, (382141/1000000)⟩, ⟨69, false, (71857/250000)⟩, ⟨679, false, (179799/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [15, 72, 70], ⟨169, false, (22129/62500)⟩⟩, ⟨.polynomial 7, [94, 80, 92, 85, 30], ⟨56, true, (6799/40000)⟩⟩, ⟨.polynomial 8, [6, 85, 91, 86, 32], ⟨89, true, (154479/500000)⟩⟩, ⟨.polynomial 9, [94, 0, 92, 82, 9], ⟨38, true, (81129/250000)⟩⟩, ⟨.polynomial 9, [95, 1, 93, 83, 33], ⟨69, true, (16547/100000)⟩⟩, ⟨.polynomial 10, [82, 75, 80, 77, 20], ⟨246, true, (185093/1000000)⟩⟩, ⟨.polynomial 11, [99, 71, 2, 74, 37], ⟨358, true, (149587/1000000)⟩⟩, ⟨.polynomial 12, [3, 71, 96, 72, 38], ⟨389, true, (12049/62500)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (12049/62500)⟩, ⟨358, true, (149587/1000000)⟩, ⟨246, true, (185093/1000000)⟩, ⟨69, true, (16547/100000)⟩, ⟨38, true, (81129/250000)⟩, ⟨89, true, (154479/500000)⟩, ⟨56, true, (6799/40000)⟩, ⟨169, false, (22129/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [101, 65, 98, 70, 36], ⟨357, true, (116063/1000000)⟩⟩, ⟨.polynomial 14, [76, 62, 74, 65, 22], ⟨148, true, (141069/1000000)⟩⟩, ⟨.polynomial 15, [76, 63, 75, 65, 23], ⟨468, true, (25291/250000)⟩⟩, ⟨.polynomial 16, [109, 2, 104, 84, 33], ⟨57, true, (28191/200000)⟩⟩, ⟨.polynomial 17, [80, 57, 75, 64, 21], ⟨359, true, (13127/100000)⟩⟩, ⟨.polynomial 18, [90, 58, 13, 69, 31], ⟨149, true, (473/3125)⟩⟩, ⟨.polynomial 19, [96, 84, 9, 86, 48], ⟨169, true, (136767/1000000)⟩⟩, ⟨.polynomial 20, [111, 53, 94, 85, 21], ⟨268, true, (30091/250000)⟩⟩]
def state2 : List Endpoint := [⟨268, true, (30091/250000)⟩, ⟨169, true, (136767/1000000)⟩, ⟨149, true, (473/3125)⟩, ⟨359, true, (13127/100000)⟩, ⟨57, true, (28191/200000)⟩, ⟨468, true, (25291/250000)⟩, ⟨148, true, (141069/1000000)⟩, ⟨357, true, (116063/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [107, 54, 95, 74, 22], ⟨368, true, (90273/500000)⟩⟩, ⟨.polynomial 22, [89, 75, 87, 78, 16], ⟨236, true, (97711/1000000)⟩⟩, ⟨.polynomial 23, [14, 71, 102, 83, 29], ⟨48, true, (35761/250000)⟩⟩, ⟨.polynomial 24, [108, 64, 100, 6, 29], ⟨59, true, (113899/1000000)⟩⟩, ⟨.polynomial 25, [95, 65, 20, 72, 28], ⟨259, true, (66983/500000)⟩⟩, ⟨.polynomial 26, [64, 121, 91, 114, 0, 112, 49], ⟨256, true, (3433/31250)⟩⟩, ⟨.polynomial 27, [95, 111, 64, 122, 1, 112, 52], ⟨279, true, (131353/1000000)⟩⟩, ⟨.polynomial 28, [80, 119, 0, 114, 24, 103, 29], ⟨237, true, (81623/500000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (81623/500000)⟩, ⟨279, true, (131353/1000000)⟩, ⟨256, true, (3433/31250)⟩, ⟨259, true, (66983/500000)⟩, ⟨59, true, (113899/1000000)⟩, ⟨48, true, (35761/250000)⟩, ⟨236, true, (97711/1000000)⟩, ⟨368, true, (90273/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [66, 115, 81, 22, 11, 104, 30], ⟨357, true, (127561/1000000)⟩⟩, ⟨.polynomial 30, [78, 115, 18, 110, 90, 13, 38], ⟨78, true, (121263/1000000)⟩⟩, ⟨.polynomial 31, [116, 5, 83, 124, 115, 99, 48], ⟨79, true, (92977/500000)⟩⟩, ⟨.polynomial 32, [114, 100, 77, 125, 112, 101, 47], ⟨17, true, (68227/500000)⟩⟩, ⟨.polynomial 33, [79, 101, 77, 102, 78, 6, 48], ⟨167, true, (112587/1000000)⟩⟩, ⟨.polynomial 34, [18, 126, 108, 106, 10, 101, 45], ⟨46, true, (110773/1000000)⟩⟩, ⟨.polynomial 35, [123, 100, 17, 126, 10, 12, 58], ⟨256, true, (28179/250000)⟩⟩, ⟨.polynomial 36, [18, 126, 11, 7, 120, 104, 61], ⟨279, true, (142273/1000000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (142273/1000000)⟩, ⟨256, true, (28179/250000)⟩, ⟨46, true, (110773/1000000)⟩, ⟨167, true, (112587/1000000)⟩, ⟨17, true, (68227/500000)⟩, ⟨79, true, (92977/500000)⟩, ⟨78, true, (121263/1000000)⟩, ⟨357, true, (127561/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [123, 0, 112, 33, 122, 102, 64], ⟨367, true, (137793/1000000)⟩⟩, ⟨.polynomial 38, [132, 90, 118, 34, 128, 97, 61], ⟨247, true, (80117/500000)⟩⟩, ⟨.polynomial 39, [132, 91, 107, 123, 129, 21, 55], ⟨57, true, (9243/50000)⟩⟩, ⟨.polynomial 39, [133, 92, 108, 124, 130, 22, 37], ⟨239, true, (280659/1000000)⟩⟩, ⟨.polynomial 40, [131, 28, 10, 0, 130, 93, 64], ⟨278, true, (145921/1000000)⟩⟩, ⟨.polynomial 41, [125, 94, 2, 101, 122, 24, 65], ⟨457, true, (1733/15625)⟩⟩, ⟨.polynomial 42, [128, 79, 95, 122, 11, 31, 66], ⟨578, true, (109069/1000000)⟩⟩, ⟨.polynomial 43, [26, 119, 19, 6, 128, 83, 69], ⟨679, true, (109823/1000000)⟩⟩]
def state5 : List Endpoint := [⟨679, true, (109823/1000000)⟩, ⟨578, true, (109069/1000000)⟩, ⟨457, true, (1733/15625)⟩, ⟨278, true, (145921/1000000)⟩, ⟨239, true, (280659/1000000)⟩, ⟨57, true, (9243/50000)⟩, ⟨247, true, (80117/500000)⟩, ⟨367, true, (137793/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨679, true, (109823/1000000)⟩, ⟨578, true, (109069/1000000)⟩, ⟨457, true, (1733/15625)⟩, ⟨278, true, (145921/1000000)⟩, ⟨57, true, (9243/50000)⟩, ⟨247, true, (80117/500000)⟩, ⟨367, true, (137793/1000000)⟩, ⟨279, true, (142273/1000000)⟩, ⟨256, true, (28179/250000)⟩, ⟨46, true, (110773/1000000)⟩, ⟨167, true, (112587/1000000)⟩, ⟨17, true, (68227/500000)⟩, ⟨79, true, (92977/500000)⟩, ⟨78, true, (121263/1000000)⟩, ⟨357, true, (127561/1000000)⟩, ⟨237, true, (81623/500000)⟩, ⟨259, true, (66983/500000)⟩, ⟨59, true, (113899/1000000)⟩, ⟨48, true, (35761/250000)⟩, ⟨236, true, (97711/1000000)⟩, ⟨368, true, (90273/500000)⟩, ⟨268, true, (30091/250000)⟩, ⟨169, true, (136767/1000000)⟩, ⟨149, true, (473/3125)⟩, ⟨359, true, (13127/100000)⟩, ⟨148, true, (141069/1000000)⟩, ⟨389, true, (12049/62500)⟩, ⟨358, true, (149587/1000000)⟩, ⟨246, true, (185093/1000000)⟩, ⟨69, true, (16547/100000)⟩, ⟨38, true, (81129/250000)⟩, ⟨56, true, (6799/40000)⟩, ⟨368, false, (377697/1000000)⟩, ⟨34, true, (382141/1000000)⟩, ⟨69, false, (71857/250000)⟩, ⟨679, false, (179799/1000000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨135, false, (841757/1000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨239, false, (687619/1000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨23, false, (13765444761/40000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3095497779819/11000000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨349, true, (2875100660259/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (409059920733/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (115591076043/343750000000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36, 38, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 97, 100, 101, 103, 104, 105, 108, 110, 111, 112, 113, 114, 116, 117, 119, 120, 121, 122, 124, 125, 128, 129, 131, 132, 133, 135, 136, 137, 140] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [33, 65, 81, 12, 95, 75, 56], ⟨479, true, (54001/500000)⟩⟩, ⟨.polynomial 45, [28, 13, 94, 76, 31, 66, 57], ⟨789, true, (2121/20000)⟩⟩, ⟨.polynomial 46, [103, 11, 30], ⟨24, true, (194433/500000)⟩⟩, ⟨.polynomial 47, [104, 92, 24], ⟨28, true, (76591/250000)⟩⟩, ⟨.polynomial 48, [101, 94, 10], ⟨37, true, (323793/1000000)⟩⟩, ⟨.polynomial 49, [102, 94, 25], ⟨38, true, (183273/500000)⟩⟩, ⟨.polynomial 50, [100, 10, 8], ⟨45, true, (97193/250000)⟩⟩, ⟨.polynomial 51, [101, 18, 79], ⟨14, true, (161227/500000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (161227/500000)⟩, ⟨45, true, (97193/250000)⟩, ⟨38, true, (183273/500000)⟩, ⟨37, true, (323793/1000000)⟩, ⟨28, true, (76591/250000)⟩, ⟨24, true, (194433/500000)⟩, ⟨789, true, (2121/20000)⟩, ⟨479, true, (54001/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [12, 21, 9], ⟨58, true, (51899/125000)⟩⟩, ⟨.polynomial 53, [22, 21, 7], ⟨89, true, (413267/1000000)⟩⟩, ⟨.polynomial 54, [29, 94, 87], ⟨123, true, (283711/1000000)⟩⟩, ⟨.polynomial 55, [26, 18, 86], ⟨239, true, (398519/1000000)⟩⟩, ⟨.polynomial 56, [17, 19, 11], ⟨249, true, (410509/1000000)⟩⟩, ⟨.polynomial 57, [98, 16, 14], ⟨258, true, (34799/100000)⟩⟩, ⟨.polynomial 58, [98, 97, 24], ⟨127, true, (298587/1000000)⟩⟩, ⟨.polynomial 59, [99, 97, 37], ⟨129, true, (322767/1000000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (322767/1000000)⟩, ⟨127, true, (298587/1000000)⟩, ⟨258, true, (34799/100000)⟩, ⟨249, true, (410509/1000000)⟩, ⟨239, true, (398519/1000000)⟩, ⟨123, true, (283711/1000000)⟩, ⟨89, true, (413267/1000000)⟩, ⟨58, true, (51899/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [30, 22, 82], ⟨356, true, (179177/500000)⟩⟩, ⟨.polynomial 61, [23, 92, 17], ⟨369, true, (42577/125000)⟩⟩, ⟨.polynomial 62, [20, 89, 84], ⟨456, true, (18557/62500)⟩⟩, ⟨.polynomial 63, [90, 18, 19], ⟨469, true, (12433/40000)⟩⟩, ⟨.polynomial 64, [86, 21, 83], ⟨568, true, (295069/1000000)⟩⟩, ⟨.polynomial 65, [84, 21, 19], ⟨689, true, (308873/1000000)⟩⟩, ⟨.polynomial 66, [122, 80], ⟨279, true, (149883/1000000)⟩⟩, ⟨.polynomial 67, [18, 78], ⟨78, true, (1163/8000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (1163/8000)⟩, ⟨279, true, (149883/1000000)⟩, ⟨689, true, (308873/1000000)⟩, ⟨568, true, (295069/1000000)⟩, ⟨469, true, (12433/40000)⟩, ⟨456, true, (18557/62500)⟩, ⟨369, true, (42577/125000)⟩, ⟨356, true, (179177/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 68, [16, 77], ⟨15, true, (60533/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [86, 53, 34, 126, 42, 41, 98], ⟨569, true, (3329/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [86, 34, 57, 127, 117, 10, 93], ⟨169, true, (78689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 48, 116, 128, 121, 32, 97], ⟨467, true, (52417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 110, 57, 129, 32, 113, 93], ⟨567, true, (27761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [85, 12, 60, 126, 82, 69], ⟨456, false, (527509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [86, 44, 34, 25, 126, 47], ⟨79, true, (196223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [86, 51, 120, 128, 130, 22], ⟨56, true, (182997/1000000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (182997/1000000)⟩, ⟨79, true, (196223/1000000)⟩, ⟨456, false, (527509/1000000)⟩, ⟨567, true, (27761/250000)⟩, ⟨467, true, (52417/500000)⟩, ⟨169, true, (78689/500000)⟩, ⟨569, true, (3329/31250)⟩, ⟨15, true, (60533/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨56, true, (182997/1000000)⟩, ⟨79, true, (196223/1000000)⟩, ⟨456, false, (527509/1000000)⟩, ⟨567, true, (27761/250000)⟩, ⟨467, true, (52417/500000)⟩, ⟨169, true, (78689/500000)⟩, ⟨569, true, (3329/31250)⟩, ⟨15, true, (60533/500000)⟩, ⟨78, true, (1163/8000)⟩, ⟨279, true, (149883/1000000)⟩, ⟨689, true, (308873/1000000)⟩, ⟨568, true, (295069/1000000)⟩, ⟨469, true, (12433/40000)⟩, ⟨456, true, (18557/62500)⟩, ⟨369, true, (42577/125000)⟩, ⟨127, true, (298587/1000000)⟩, ⟨258, true, (34799/100000)⟩, ⟨249, true, (410509/1000000)⟩, ⟨239, true, (398519/1000000)⟩, ⟨123, true, (283711/1000000)⟩, ⟨89, true, (413267/1000000)⟩, ⟨14, true, (161227/500000)⟩, ⟨45, true, (97193/250000)⟩, ⟨38, true, (183273/500000)⟩, ⟨37, true, (323793/1000000)⟩, ⟨28, true, (76591/250000)⟩, ⟨24, true, (194433/500000)⟩, ⟨57, true, (9243/50000)⟩, ⟨367, true, (137793/1000000)⟩, ⟨256, true, (28179/250000)⟩, ⟨46, true, (110773/1000000)⟩, ⟨167, true, (112587/1000000)⟩, ⟨17, true, (68227/500000)⟩, ⟨259, true, (66983/500000)⟩, ⟨59, true, (113899/1000000)⟩, ⟨48, true, (35761/250000)⟩, ⟨368, true, (90273/500000)⟩, ⟨149, true, (473/3125)⟩, ⟨359, true, (13127/100000)⟩, ⟨148, true, (141069/1000000)⟩, ⟨389, true, (12049/62500)⟩, ⟨358, true, (149587/1000000)⟩, ⟨368, false, (377697/1000000)⟩, ⟨69, false, (71857/250000)⟩, ⟨679, false, (179799/1000000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨135, false, (841757/1000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨239, false, (687619/1000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨23, false, (13765444761/40000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3095497779819/11000000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨349, true, (2875100660259/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (409059920733/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 36, 38, 40, 41, 42, 43, 48, 49, 50, 52, 55, 56, 57, 58, 59, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 96, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [64, 36, 91, 97, 96, 20], ⟨69, true, (182679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [65, 37, 92, 98, 67, 83], ⟨346, false, (125943/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [66, 38, 93, 99, 67, 43], ⟨356, false, (8427/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [67, 39, 94, 100, 66, 43], ⟨369, false, (490587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [68, 40, 95, 101, 11, 84, 76], ⟨156, true, (13779/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [69, 41, 96, 102, 64, 52], ⟨568, false, (291009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [69, 20, 5, 103, 29, 46], ⟨368, true, (91567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 21, 6, 104, 42, 89, 80], ⟨468, true, (114863/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (114863/1000000)⟩, ⟨368, true, (91567/500000)⟩, ⟨568, false, (291009/500000)⟩, ⟨156, true, (13779/62500)⟩, ⟨369, false, (490587/1000000)⟩, ⟨356, false, (8427/15625)⟩, ⟨346, false, (125943/250000)⟩, ⟨69, true, (182679/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [71, 85, 9, 32, 111, 26], ⟨237, true, (883/5000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [72, 86, 10, 33, 108, 47], ⟨357, true, (1373/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [73, 87, 11, 34, 32, 93, 85], ⟨457, true, (144701/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [73, 0, 38, 106, 36, 100, 27], ⟨278, true, (178439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 1, 39, 107, 103, 4, 23], ⟨678, true, (128739/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [74, 87, 45, 108, 39, 103], ⟨247, true, (169829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [71, 4, 101, 5, 102, 94], ⟨157, true, (157851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [72, 5, 102, 6, 99, 29, 21], ⟨679, true, (32491/250000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (32491/250000)⟩, ⟨157, true, (157851/1000000)⟩, ⟨247, true, (169829/1000000)⟩, ⟨678, true, (128739/1000000)⟩, ⟨278, true, (178439/1000000)⟩, ⟨457, true, (144701/1000000)⟩, ⟨357, true, (1373/10000)⟩, ⟨237, true, (883/5000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [72, 93, 25, 7, 85, 83], ⟨27, false, (76243/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [71, 91, 32, 3, 50, 92, 88], ⟨579, true, (9761/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [69, 23, 102, 104, 37, 36], ⟨236, true, (117481/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [70, 24, 103, 105, 109, 36], ⟨246, true, (95099/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [71, 25, 104, 106, 74, 57], ⟨146, false, (515669/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 6, 99, 11, 103, 97, 60], ⟨478, true, (2521/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [19, 25, 50, 12, 121, 22], ⟨57, true, (47369/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [20, 26, 51, 13, 119, 57, 22], ⟨79, true, (250847/1000000)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (250847/1000000)⟩, ⟨57, true, (47369/250000)⟩, ⟨478, true, (2521/25000)⟩, ⟨146, false, (515669/1000000)⟩, ⟨246, true, (95099/500000)⟩, ⟨236, true, (117481/1000000)⟩, ⟨579, true, (9761/100000)⟩, ⟨27, false, (76243/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨79, true, (250847/1000000)⟩, ⟨57, true, (47369/250000)⟩, ⟨478, true, (2521/25000)⟩, ⟨146, false, (515669/1000000)⟩, ⟨246, true, (95099/500000)⟩, ⟨236, true, (117481/1000000)⟩, ⟨579, true, (9761/100000)⟩, ⟨27, false, (76243/200000)⟩, ⟨679, true, (32491/250000)⟩, ⟨678, true, (128739/1000000)⟩, ⟨278, true, (178439/1000000)⟩, ⟨237, true, (883/5000)⟩, ⟨368, true, (91567/500000)⟩, ⟨568, false, (291009/500000)⟩, ⟨156, true, (13779/62500)⟩, ⟨369, false, (490587/1000000)⟩, ⟨356, false, (8427/15625)⟩, ⟨346, false, (125943/250000)⟩, ⟨56, true, (182997/1000000)⟩, ⟨456, false, (527509/1000000)⟩, ⟨567, true, (27761/250000)⟩, ⟨467, true, (52417/500000)⟩, ⟨169, true, (78689/500000)⟩, ⟨15, true, (60533/500000)⟩, ⟨78, true, (1163/8000)⟩, ⟨279, true, (149883/1000000)⟩, ⟨689, true, (308873/1000000)⟩, ⟨568, true, (295069/1000000)⟩, ⟨469, true, (12433/40000)⟩, ⟨456, true, (18557/62500)⟩, ⟨14, true, (161227/500000)⟩, ⟨38, true, (183273/500000)⟩, ⟨37, true, (323793/1000000)⟩, ⟨367, true, (137793/1000000)⟩, ⟨256, true, (28179/250000)⟩, ⟨46, true, (110773/1000000)⟩, ⟨167, true, (112587/1000000)⟩, ⟨59, true, (113899/1000000)⟩, ⟨389, true, (12049/62500)⟩, ⟨358, true, (149587/1000000)⟩, ⟨368, false, (377697/1000000)⟩, ⟨69, false, (71857/250000)⟩, ⟨679, false, (179799/1000000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (2875100660259/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 45, 47, 48, 52, 53, 54, 55, 58, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 119, 121, 122, 124, 125, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [15, 8, 68, 33, 31, 78, 53], ⟨78, false, (151177/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [16, 9, 69, 34, 73, 30, 67], ⟨457, true, (148939/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [17, 10, 70, 35, 72, 30], ⟨479, true, (32041/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [18, 11, 71, 36, 42, 30, 66], ⟨578, true, (18287/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 8,9, false⟩, [19, 12, 72, 37, 42, 30], ⟨789, true, (13703/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [24, 25, 26, 3, 35, 28, 86], ⟨17, true, (146879/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 42, 27, 71, 83, 10], ⟨247, true, (17539/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [20, 16, 3, 27, 53, 24, 78], ⟨347, false, (375099/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, false, (375099/1000000)⟩, ⟨247, true, (17539/100000)⟩, ⟨17, true, (146879/1000000)⟩, ⟨789, true, (13703/125000)⟩, ⟨578, true, (18287/125000)⟩, ⟨479, true, (32041/250000)⟩, ⟨457, true, (148939/1000000)⟩, ⟨78, false, (151177/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [87, 28], ⟨35, true, (355447/500000)⟩⟩, ⟨.polynomial 0, [88, 17], ⟨39, true, (364907/500000)⟩⟩, ⟨.polynomial 70, [84, 31], ⟨124, true, (176171/250000)⟩⟩, ⟨.polynomial 71, [97, 46, 15], ⟨24, true, (393971/1000000)⟩⟩, ⟨.polynomial 72, [98, 30, 46], ⟨25, true, (388713/1000000)⟩⟩, ⟨.polynomial 3, [96, 91, 25], ⟨38, true, (184567/500000)⟩⟩, ⟨.polynomial 73, [71, 14, 82], ⟨37, false, (217901/500000)⟩⟩, ⟨.polynomial 4, [97, 16, 13], ⟨45, true, (86283/200000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (86283/200000)⟩, ⟨37, false, (217901/500000)⟩, ⟨38, true, (184567/500000)⟩, ⟨25, true, (388713/1000000)⟩, ⟨24, true, (393971/1000000)⟩, ⟨124, true, (176171/250000)⟩, ⟨39, true, (364907/500000)⟩, ⟨35, true, (355447/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [98, 10, 81], ⟨14, true, (332879/1000000)⟩⟩, ⟨.polynomial 75, [99, 17, 14], ⟨49, true, (472011/1000000)⟩⟩, ⟨.polynomial 76, [19, 42, 14], ⟨58, true, (481147/1000000)⟩⟩, ⟨.polynomial 77, [43, 19, 14], ⟨89, true, (252923/500000)⟩⟩, ⟨.polynomial 78, [25, 95, 89], ⟨123, true, (303481/1000000)⟩⟩, ⟨.polynomial 5, [32, 46, 89], ⟨239, true, (419483/1000000)⟩⟩, ⟨.polynomial 79, [15, 98, 20], ⟨245, true, (417329/1000000)⟩⟩, ⟨.polynomial 80, [16, 48, 20], ⟨249, true, (453437/1000000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (453437/1000000)⟩, ⟨245, true, (417329/1000000)⟩, ⟨239, true, (419483/1000000)⟩, ⟨123, true, (303481/1000000)⟩, ⟨89, true, (252923/500000)⟩, ⟨58, true, (481147/1000000)⟩, ⟨49, true, (472011/1000000)⟩, ⟨14, true, (332879/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [58, 99, 38], ⟨125, true, (21309/50000)⟩⟩, ⟨.polynomial 82, [101, 35, 21], ⟨258, true, (83547/200000)⟩⟩, ⟨.polynomial 6, [101, 99, 48], ⟨129, true, (171689/500000)⟩⟩, ⟨.polynomial 83, [60, 95, 35], ⟨369, true, (360757/1000000)⟩⟩, ⟨.polynomial 84, [26, 49, 48], ⟨456, true, (364817/1000000)⟩⟩, ⟨.polynomial 85, [49, 25, 38], ⟨568, true, (386079/1000000)⟩⟩, ⟨.polynomial 86, [39, 38, 25], ⟨689, true, (368327/1000000)⟩⟩, ⟨.polynomial 87, [114, 13, 21, 66, 72], ⟨34, true, (433989/1000000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (433989/1000000)⟩, ⟨689, true, (368327/1000000)⟩, ⟨568, true, (386079/1000000)⟩, ⟨456, true, (364817/1000000)⟩, ⟨369, true, (360757/1000000)⟩, ⟨129, true, (171689/500000)⟩, ⟨258, true, (83547/200000)⟩, ⟨125, true, (21309/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨34, true, (433989/1000000)⟩, ⟨689, true, (368327/1000000)⟩, ⟨568, true, (386079/1000000)⟩, ⟨456, true, (364817/1000000)⟩, ⟨369, true, (360757/1000000)⟩, ⟨129, true, (171689/500000)⟩, ⟨258, true, (83547/200000)⟩, ⟨125, true, (21309/50000)⟩, ⟨249, true, (453437/1000000)⟩, ⟨245, true, (417329/1000000)⟩, ⟨239, true, (419483/1000000)⟩, ⟨123, true, (303481/1000000)⟩, ⟨89, true, (252923/500000)⟩, ⟨58, true, (481147/1000000)⟩, ⟨49, true, (472011/1000000)⟩, ⟨14, true, (332879/1000000)⟩, ⟨45, true, (86283/200000)⟩, ⟨37, false, (217901/500000)⟩, ⟨38, true, (184567/500000)⟩, ⟨25, true, (388713/1000000)⟩, ⟨24, true, (393971/1000000)⟩, ⟨124, true, (176171/250000)⟩, ⟨39, true, (364907/500000)⟩, ⟨35, true, (355447/500000)⟩, ⟨347, false, (375099/1000000)⟩, ⟨78, false, (151177/500000)⟩, ⟨79, true, (250847/1000000)⟩, ⟨478, true, (2521/25000)⟩, ⟨579, true, (9761/100000)⟩, ⟨27, false, (76243/200000)⟩, ⟨679, true, (32491/250000)⟩, ⟨678, true, (128739/1000000)⟩, ⟨568, false, (291009/500000)⟩, ⟨369, false, (490587/1000000)⟩, ⟨356, false, (8427/15625)⟩, ⟨567, true, (27761/250000)⟩, ⟨467, true, (52417/500000)⟩, ⟨37, true, (323793/1000000)⟩, ⟨59, true, (113899/1000000)⟩, ⟨368, false, (377697/1000000)⟩, ⟨69, false, (71857/250000)⟩, ⟨679, false, (179799/1000000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (2875100660259/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 32, 34, 38, 39, 40, 41, 45, 47, 48, 52, 53, 64, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [59, 40, 81, 14, 22], ⟨46, false, (244981/1000000)⟩⟩, ⟨.polynomial 7, [24, 77, 82, 14, 58], ⟨56, true, (39333/200000)⟩⟩, ⟨.polynomial 88, [84, 14, 20, 80, 58], ⟨18, true, (4501/20000)⟩⟩, ⟨.polynomial 89, [84, 29, 25, 80, 20], ⟨69, true, (26159/125000)⟩⟩, ⟨.polynomial 9, [85, 16, 26, 80, 44], ⟨38, true, (399809/1000000)⟩⟩, ⟨.polynomial 90, [16, 77, 15, 79, 52], ⟨236, true, (24899/200000)⟩⟩, ⟨.polynomial 11, [29, 76, 1, 77, 65], ⟨358, true, (83497/500000)⟩⟩, ⟨.polynomial 12, [2, 76, 29, 77, 66], ⟨389, true, (55621/250000)⟩⟩]
def state17 : List Endpoint := [⟨389, true, (55621/250000)⟩, ⟨358, true, (83497/500000)⟩, ⟨236, true, (24899/200000)⟩, ⟨38, true, (399809/1000000)⟩, ⟨69, true, (26159/125000)⟩, ⟨18, true, (4501/20000)⟩, ⟨56, true, (39333/200000)⟩, ⟨46, false, (244981/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 91, [8, 74, 24, 78, 53], ⟨48, true, (2879/15625)⟩⟩, ⟨.polynomial 92, [0, 74, 23, 75, 64], ⟨489, true, (47763/500000)⟩⟩, ⟨.polynomial 93, [33, 76, 26, 3, 63], ⟨345, true, (11319/62500)⟩⟩, ⟨.polynomial 94, [92, 41, 88, 15, 51], ⟨367, true, (158777/1000000)⟩⟩, ⟨.polynomial 21, [93, 13, 88, 16, 52], ⟨368, true, (235901/1000000)⟩⟩, ⟨.polynomial 95, [90, 41, 39, 48, 54], ⟨57, true, (205411/1000000)⟩⟩, ⟨.polynomial 96, [2, 42, 81, 49, 55], ⟨357, true, (71817/500000)⟩⟩, ⟨.polynomial 23, [10, 81, 28, 85, 59], ⟨48, true, (190707/1000000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (190707/1000000)⟩, ⟨357, true, (71817/500000)⟩, ⟨57, true, (205411/1000000)⟩, ⟨368, true, (235901/1000000)⟩, ⟨367, true, (158777/1000000)⟩, ⟨345, true, (11319/62500)⟩, ⟨489, true, (47763/500000)⟩, ⟨48, true, (2879/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [86, 18, 3, 82, 60], ⟨468, true, (33661/250000)⟩⟩, ⟨.polynomial 98, [39, 82, 55, 86, 71], ⟨359, true, (140177/1000000)⟩⟩, ⟨.polynomial 24, [40, 81, 96, 0, 61], ⟨59, true, (15009/125000)⟩⟩, ⟨.polynomial 25, [27, 82, 24, 84, 61], ⟨259, true, (31789/200000)⟩⟩, ⟨.polynomial 99, [29, 42, 85, 106, 0, 20, 78], ⟨249, true, (113513/250000)⟩⟩, ⟨.polynomial 27, [96, 43, 49, 107, 1, 58, 79], ⟨279, true, (38139/250000)⟩⟩, ⟨.polynomial 100, [28, 44, 84, 108, 2, 17, 80], ⟨289, true, (8959/20000)⟩⟩, ⟨.polynomial 28, [90, 107, 1, 104, 33, 100, 63], ⟨237, true, (215179/1000000)⟩⟩]
def state19 : List Endpoint := [⟨237, true, (215179/1000000)⟩, ⟨289, true, (8959/20000)⟩, ⟨279, true, (38139/250000)⟩, ⟨249, true, (113513/250000)⟩, ⟨259, true, (31789/200000)⟩, ⟨59, true, (15009/125000)⟩, ⟨359, true, (140177/1000000)⟩, ⟨468, true, (33661/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [13, 100, 90, 105, 94, 22, 23], ⟨358, true, (178713/1000000)⟩⟩, ⟨.polynomial 30, [91, 62, 0, 105, 95, 11, 50], ⟨345, true, (43549/200000)⟩⟩, ⟨.polynomial 30, [92, 63, 1, 106, 96, 12, 71], ⟨78, true, (6029/40000)⟩⟩, ⟨.polynomial 102, [101, 39, 99, 24, 32, 103, 88], ⟨169, true, (94547/500000)⟩⟩, ⟨.polynomial 32, [43, 103, 92, 47, 108, 35, 79], ⟨17, true, (161953/1000000)⟩⟩, ⟨.polynomial 103, [99, 114, 13, 40, 24, 50, 77], ⟨34, true, (442143/1000000)⟩⟩, ⟨.polynomial 34, [13, 115, 106, 51, 14, 104, 78], ⟨46, true, (24323/200000)⟩⟩, ⟨.polynomial 36, [13, 114, 12, 7, 53, 106, 89], ⟨279, true, (157787/1000000)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (157787/1000000)⟩, ⟨46, true, (24323/200000)⟩, ⟨34, true, (442143/1000000)⟩, ⟨17, true, (161953/1000000)⟩, ⟨169, true, (94547/500000)⟩, ⟨78, true, (6029/40000)⟩, ⟨345, true, (43549/200000)⟩, ⟨358, true, (178713/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨279, true, (157787/1000000)⟩, ⟨46, true, (24323/200000)⟩, ⟨34, true, (442143/1000000)⟩, ⟨17, true, (161953/1000000)⟩, ⟨169, true, (94547/500000)⟩, ⟨78, true, (6029/40000)⟩, ⟨345, true, (43549/200000)⟩, ⟨358, true, (178713/1000000)⟩, ⟨237, true, (215179/1000000)⟩, ⟨289, true, (8959/20000)⟩, ⟨249, true, (113513/250000)⟩, ⟨259, true, (31789/200000)⟩, ⟨59, true, (15009/125000)⟩, ⟨359, true, (140177/1000000)⟩, ⟨48, true, (190707/1000000)⟩, ⟨357, true, (71817/500000)⟩, ⟨489, true, (47763/500000)⟩, ⟨389, true, (55621/250000)⟩, ⟨236, true, (24899/200000)⟩, ⟨38, true, (399809/1000000)⟩, ⟨69, true, (26159/125000)⟩, ⟨56, true, (39333/200000)⟩, ⟨568, true, (386079/1000000)⟩, ⟨456, true, (364817/1000000)⟩, ⟨129, true, (171689/500000)⟩, ⟨239, true, (419483/1000000)⟩, ⟨37, false, (217901/500000)⟩, ⟨24, true, (393971/1000000)⟩, ⟨39, true, (364907/500000)⟩, ⟨35, true, (355447/500000)⟩, ⟨347, false, (375099/1000000)⟩, ⟨79, true, (250847/1000000)⟩, ⟨478, true, (2521/25000)⟩, ⟨579, true, (9761/100000)⟩, ⟨27, false, (76243/200000)⟩, ⟨679, true, (32491/250000)⟩, ⟨678, true, (128739/1000000)⟩, ⟨568, false, (291009/500000)⟩, ⟨369, false, (490587/1000000)⟩, ⟨356, false, (8427/15625)⟩, ⟨567, true, (27761/250000)⟩, ⟨467, true, (52417/500000)⟩, ⟨37, true, (323793/1000000)⟩, ⟨368, false, (377697/1000000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (2875100660259/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 22, 24, 26, 27, 28, 30, 34, 35, 37, 42, 49, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 104, [2, 68, 1, 25, 77, 10, 58], ⟨346, true, (56761/200000)⟩⟩, ⟨.polynomial 37, [78, 1, 74, 26, 43, 69, 59], ⟨367, true, (44251/250000)⟩⟩, ⟨.polynomial 105, [79, 11, 74, 27, 21, 70, 60], ⟨368, true, (31117/125000)⟩⟩, ⟨.polynomial 106, [78, 3, 76, 27, 6, 71, 61], ⟨167, true, (65131/500000)⟩⟩, ⟨.polynomial 38, [31, 68, 80, 29, 82, 70, 59], ⟨247, true, (38113/200000)⟩⟩, ⟨.polynomial 107, [26, 69, 45, 33, 78, 18, 43], ⟨57, true, (229047/1000000)⟩⟩, ⟨.polynomial 108, [46, 23, 42, 19, 28, 70, 44], ⟨578, true, (40083/250000)⟩⟩, ⟨.polynomial 109, [5, 69, 42, 13, 71, 30, 45], ⟨457, true, (40099/250000)⟩⟩]
def state21 : List Endpoint := [⟨457, true, (40099/250000)⟩, ⟨578, true, (40083/250000)⟩, ⟨57, true, (229047/1000000)⟩, ⟨247, true, (38113/200000)⟩, ⟨167, true, (65131/500000)⟩, ⟨368, true, (31117/125000)⟩, ⟨367, true, (44251/250000)⟩, ⟨346, true, (56761/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 110, [37, 40, 15, 84, 27, 0, 61], ⟨347, true, (199821/1000000)⟩⟩, ⟨.polynomial 43, [22, 82, 21, 7, 37, 49, 66], ⟨679, true, (34253/250000)⟩⟩, ⟨.polynomial 111, [16, 0, 33, 74, 9, 43, 49], ⟨479, true, (42397/250000)⟩⟩, ⟨.polynomial 112, [33, 75, 8, 44, 18, 1, 50], ⟨789, true, (39257/250000)⟩⟩, ⟨.polynomial 113, [89, 13, 11], ⟨34, true, (24921/50000)⟩⟩, ⟨.polynomial 114, [39, 89, 43], ⟨34, false, (717901/1000000)⟩⟩, ⟨.polynomial 48, [91, 87, 12], ⟨37, true, (90751/250000)⟩⟩, ⟨.polynomial 49, [92, 87, 12], ⟨38, true, (54367/125000)⟩⟩]
def state22 : List Endpoint := [⟨38, true, (54367/125000)⟩, ⟨37, true, (90751/250000)⟩, ⟨34, false, (717901/1000000)⟩, ⟨34, true, (24921/50000)⟩, ⟨789, true, (39257/250000)⟩, ⟨479, true, (42397/250000)⟩, ⟨679, true, (34253/250000)⟩, ⟨347, true, (199821/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 115, [1, 71, 80], ⟨79, false, (64729/200000)⟩⟩, ⟨.polynomial 50, [93, 11, 9], ⟨45, true, (482443/1000000)⟩⟩, ⟨.polynomial 53, [23, 49, 6], ⟨89, true, (2793/5000)⟩⟩, ⟨.polynomial 54, [37, 89, 84], ⟨123, true, (62099/200000)⟩⟩, ⟨.polynomial 55, [28, 20, 84], ⟨239, true, (232983/500000)⟩⟩, ⟨.polynomial 58, [91, 90, 17], ⟨127, true, (158131/500000)⟩⟩, ⟨.polynomial 60, [37, 20, 62], ⟨356, true, (215841/500000)⟩⟩, ⟨.polynomial 60, [62, 21, 63], ⟨357, false, (3141/12500)⟩⟩]
def state23 : List Endpoint := [⟨357, false, (3141/12500)⟩, ⟨356, true, (215841/500000)⟩, ⟨127, true, (158131/500000)⟩, ⟨239, true, (232983/500000)⟩, ⟨123, true, (62099/200000)⟩, ⟨89, true, (2793/5000)⟩, ⟨45, true, (482443/1000000)⟩, ⟨79, false, (64729/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 61, [22, 88, 14], ⟨369, true, (50877/125000)⟩⟩, ⟨.polynomial 62, [17, 66, 65], ⟨456, true, (188137/500000)⟩⟩, ⟨.polynomial 63, [67, 15, 16], ⟨469, true, (205717/500000)⟩⟩, ⟨.polynomial 64, [67, 20, 63], ⟨568, true, (80023/200000)⟩⟩, ⟨.polynomial 116, [12, 54], ⟨378, true, (249651/1000000)⟩⟩, ⟨.polynomial 67, [14, 85], ⟨78, true, (8149/50000)⟩⟩, ⟨.polynomial 117, [1, 6], ⟨358, true, (188329/1000000)⟩⟩, ⟨.polynomial 118, [2, 76], ⟨357, true, (14481/100000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (14481/100000)⟩, ⟨358, true, (188329/1000000)⟩, ⟨78, true, (8149/50000)⟩, ⟨378, true, (249651/1000000)⟩, ⟨568, true, (80023/200000)⟩, ⟨469, true, (205717/500000)⟩, ⟨456, true, (188137/500000)⟩, ⟨369, true, (50877/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [66, 101, 105, 111, 44, 43, 65], ⟨569, true, (29513/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [91, 101, 53, 112, 27, 104, 66], ⟨567, true, (12063/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [91, 11, 55, 111, 88, 80], ⟨456, false, (5211/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [92, 3, 29, 20, 49, 102, 98], ⟨478, true, (6863/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 7,9, true⟩, [62, 34, 109, 113, 19, 100], ⟨679, false, (41417/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [93, 34, 109, 114, 65, 18], ⟨69, true, (42513/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [94, 35, 110, 115, 24, 105], ⟨346, false, (116419/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [95, 36, 111, 116, 96, 8], ⟨356, false, (66617/125000)⟩⟩]
def state25 : List Endpoint := [⟨356, false, (66617/125000)⟩, ⟨346, false, (116419/250000)⟩, ⟨69, true, (42513/200000)⟩, ⟨679, false, (41417/250000)⟩, ⟨478, true, (6863/62500)⟩, ⟨456, false, (5211/10000)⟩, ⟨567, true, (12063/100000)⟩, ⟨569, true, (29513/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨356, false, (66617/125000)⟩, ⟨346, false, (116419/250000)⟩, ⟨69, true, (42513/200000)⟩, ⟨679, false, (41417/250000)⟩, ⟨478, true, (6863/62500)⟩, ⟨456, false, (5211/10000)⟩, ⟨567, true, (12063/100000)⟩, ⟨569, true, (29513/250000)⟩, ⟨358, true, (188329/1000000)⟩, ⟨78, true, (8149/50000)⟩, ⟨378, true, (249651/1000000)⟩, ⟨568, true, (80023/200000)⟩, ⟨469, true, (205717/500000)⟩, ⟨456, true, (188137/500000)⟩, ⟨369, true, (50877/125000)⟩, ⟨127, true, (158131/500000)⟩, ⟨239, true, (232983/500000)⟩, ⟨123, true, (62099/200000)⟩, ⟨45, true, (482443/1000000)⟩, ⟨79, false, (64729/200000)⟩, ⟨38, true, (54367/125000)⟩, ⟨37, true, (90751/250000)⟩, ⟨34, false, (717901/1000000)⟩, ⟨34, true, (24921/50000)⟩, ⟨789, true, (39257/250000)⟩, ⟨479, true, (42397/250000)⟩, ⟨347, true, (199821/1000000)⟩, ⟨57, true, (229047/1000000)⟩, ⟨247, true, (38113/200000)⟩, ⟨368, true, (31117/125000)⟩, ⟨367, true, (44251/250000)⟩, ⟨279, true, (157787/1000000)⟩, ⟨46, true, (24323/200000)⟩, ⟨169, true, (94547/500000)⟩, ⟨345, true, (43549/200000)⟩, ⟨259, true, (31789/200000)⟩, ⟨59, true, (15009/125000)⟩, ⟨359, true, (140177/1000000)⟩, ⟨48, true, (190707/1000000)⟩, ⟨489, true, (47763/500000)⟩, ⟨389, true, (55621/250000)⟩, ⟨39, true, (364907/500000)⟩, ⟨35, true, (355447/500000)⟩, ⟨79, true, (250847/1000000)⟩, ⟨568, false, (291009/500000)⟩, ⟨368, false, (377697/1000000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (2875100660259/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 34, 35, 37, 38, 40, 41, 44, 46, 51, 52, 53, 54, 56, 57, 68, 69, 71, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 29, 74, 78, 77, 26, 4], ⟨467, true, (28349/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [58, 15, 3, 79, 58], ⟨36, false, (40017/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [59, 16, 4, 80, 61, 38], ⟨56, false, (287587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [60, 17, 5, 81, 60], ⟨69, false, (279633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [61, 18, 6, 82, 27, 72], ⟨346, true, (145689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [62, 19, 7, 83, 25, 45], ⟨368, true, (253597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [63, 20, 8, 84, 63], ⟨369, false, (118521/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [64, 21, 9, 85, 45, 76, 46], ⟨468, true, (144309/1000000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (144309/1000000)⟩, ⟨369, false, (118521/250000)⟩, ⟨368, true, (253597/1000000)⟩, ⟨346, true, (145689/500000)⟩, ⟨69, false, (279633/1000000)⟩, ⟨56, false, (287587/1000000)⟩, ⟨36, false, (40017/250000)⟩, ⟨467, true, (28349/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [65, 74, 51, 29, 67, 44], ⟨57, false, (146761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [66, 75, 52, 30, 90, 25], ⟨237, true, (114023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [67, 76, 53, 31, 52, 47], ⟨357, true, (9379/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [68, 77, 54, 32, 29, 45, 75], ⟨457, true, (17959/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [68, 0, 39, 89, 86, 4, 23], ⟨678, true, (156097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [66, 1, 86, 41, 83, 25, 20], ⟨679, true, (5807/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 77, 29, 42, 49, 78, 76], ⟨579, true, (100421/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [65, 48, 85, 87, 32, 31], ⟨236, true, (133707/1000000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (133707/1000000)⟩, ⟨579, true, (100421/1000000)⟩, ⟨679, true, (5807/40000)⟩, ⟨678, true, (156097/1000000)⟩, ⟨457, true, (17959/100000)⟩, ⟨357, true, (9379/62500)⟩, ⟨237, true, (114023/500000)⟩, ⟨57, false, (146761/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [16, 22, 46, 5, 57, 52, 18], ⟨79, true, (284131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [17, 23, 47, 6, 64, 62], ⟨378, false, (317749/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [11, 4, 84, 48, 16, 75], ⟨37, false, (209681/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [12, 5, 85, 49, 39, 93, 73], ⟨78, false, (22903/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [13, 6, 86, 50, 54, 33, 84], ⟨457, true, (11673/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [14, 7, 87, 51, 29, 32, 82], ⟨578, true, (182437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,5, true⟩, [27, 28, 21, 1, 27], ⟨457, false, (143537/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [67, 10, 1, 29, 71, 24, 92], ⟨347, false, (342139/1000000)⟩⟩]
def state28 : List Endpoint := [⟨347, false, (342139/1000000)⟩, ⟨457, false, (143537/500000)⟩, ⟨578, true, (182437/1000000)⟩, ⟨457, true, (11673/62500)⟩, ⟨78, false, (22903/100000)⟩, ⟨37, false, (209681/500000)⟩, ⟨378, false, (317749/1000000)⟩, ⟨79, true, (284131/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨347, false, (342139/1000000)⟩, ⟨457, false, (143537/500000)⟩, ⟨578, true, (182437/1000000)⟩, ⟨457, true, (11673/62500)⟩, ⟨78, false, (22903/100000)⟩, ⟨37, false, (209681/500000)⟩, ⟨378, false, (317749/1000000)⟩, ⟨79, true, (284131/1000000)⟩, ⟨236, true, (133707/1000000)⟩, ⟨579, true, (100421/1000000)⟩, ⟨679, true, (5807/40000)⟩, ⟨678, true, (156097/1000000)⟩, ⟨357, true, (9379/62500)⟩, ⟨237, true, (114023/500000)⟩, ⟨57, false, (146761/500000)⟩, ⟨368, true, (253597/1000000)⟩, ⟨346, true, (145689/500000)⟩, ⟨69, false, (279633/1000000)⟩, ⟨56, false, (287587/1000000)⟩, ⟨467, true, (28349/250000)⟩, ⟨356, false, (66617/125000)⟩, ⟨69, true, (42513/200000)⟩, ⟨679, false, (41417/250000)⟩, ⟨478, true, (6863/62500)⟩, ⟨567, true, (12063/100000)⟩, ⟨78, true, (8149/50000)⟩, ⟨378, true, (249651/1000000)⟩, ⟨79, false, (64729/200000)⟩, ⟨37, true, (90751/250000)⟩, ⟨34, false, (717901/1000000)⟩, ⟨789, true, (39257/250000)⟩, ⟨479, true, (42397/250000)⟩, ⟨57, true, (229047/1000000)⟩, ⟨367, true, (44251/250000)⟩, ⟨279, true, (157787/1000000)⟩, ⟨46, true, (24323/200000)⟩, ⟨345, true, (43549/200000)⟩, ⟨59, true, (15009/125000)⟩, ⟨359, true, (140177/1000000)⟩, ⟨568, false, (291009/500000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 33, 34, 43, 45, 46, 48, 49, 51, 54, 55, 56, 58, 60, 61, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [64, 10], ⟨39, true, (29801/40000)⟩⟩, ⟨.polynomial 1, [70, 22, 60], ⟨29, true, (79713/200000)⟩⟩, ⟨.polynomial 2, [69, 37, 18], ⟨34, true, (505993/1000000)⟩⟩, ⟨.polynomial 119, [31, 35, 15], ⟨35, true, (148423/200000)⟩⟩, ⟨.polynomial 120, [9, 71, 68], ⟨367, false, (116681/500000)⟩⟩, ⟨.polynomial 3, [72, 68, 20], ⟨38, true, (439597/1000000)⟩⟩, ⟨.polynomial 73, [56, 13, 62], ⟨37, false, (201259/500000)⟩⟩, ⟨.polynomial 4, [73, 39, 10], ⟨45, true, (101763/200000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (101763/200000)⟩, ⟨37, false, (201259/500000)⟩, ⟨38, true, (439597/1000000)⟩, ⟨367, false, (116681/500000)⟩, ⟨35, true, (148423/200000)⟩, ⟨34, true, (505993/1000000)⟩, ⟨29, true, (79713/200000)⟩, ⟨39, true, (29801/40000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 75, [74, 15, 39], ⟨49, true, (546719/1000000)⟩⟩, ⟨.polynomial 76, [41, 34, 11], ⟨58, true, (8976/15625)⟩⟩, ⟨.polynomial 77, [35, 17, 40], ⟨89, true, (604139/1000000)⟩⟩, ⟨.polynomial 78, [19, 72, 68], ⟨123, true, (319707/1000000)⟩⟩, ⟨.polynomial 5, [25, 46, 68], ⟨239, true, (478833/1000000)⟩⟩, ⟨.polynomial 121, [25, 46, 37], ⟨356, true, (223849/500000)⟩⟩, ⟨.polynomial 83, [47, 70, 24], ⟨369, true, (415179/1000000)⟩⟩, ⟨.polynomial 84, [18, 34, 39], ⟨456, true, (210397/500000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (210397/500000)⟩, ⟨369, true, (415179/1000000)⟩, ⟨356, true, (223849/500000)⟩, ⟨239, true, (478833/1000000)⟩, ⟨123, true, (319707/1000000)⟩, ⟨89, true, (604139/1000000)⟩, ⟨58, true, (8976/15625)⟩, ⟨49, true, (546719/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 85, [40, 18, 27], ⟨568, true, (114791/250000)⟩⟩, ⟨.polynomial 122, [46, 21, 11, 83, 45], ⟨48, false, (340323/1000000)⟩⟩, ⟨.polynomial 123, [14, 82, 85, 50, 11], ⟨56, true, (112191/500000)⟩⟩, ⟨.polynomial 89, [86, 26, 18, 83, 12], ⟨69, true, (237781/1000000)⟩⟩, ⟨.polynomial 9, [87, 9, 19, 83, 37], ⟨38, true, (448703/1000000)⟩⟩, ⟨.polynomial 90, [9, 80, 8, 82, 65], ⟨236, true, (13751/100000)⟩⟩, ⟨.polynomial 124, [19, 60, 21, 58, 73], ⟨349, true, (34623/125000)⟩⟩, ⟨.polynomial 125, [20, 8, 90, 0, 73], ⟨346, true, (302491/1000000)⟩⟩]
def state31 : List Endpoint := [⟨346, true, (302491/1000000)⟩, ⟨349, true, (34623/125000)⟩, ⟨236, true, (13751/100000)⟩, ⟨38, true, (448703/1000000)⟩, ⟨69, true, (237781/1000000)⟩, ⟨56, true, (112191/500000)⟩, ⟨48, false, (340323/1000000)⟩, ⟨568, true, (114791/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [20, 80, 52, 62, 74], ⟨357, true, (153789/1000000)⟩⟩, ⟨.polynomial 91, [22, 80, 17, 83, 67], ⟨48, true, (216067/1000000)⟩⟩, ⟨.polynomial 91, [23, 81, 18, 84, 8], ⟨345, true, (69329/250000)⟩⟩, ⟨.polynomial 92, [1, 81, 18, 82, 76], ⟨489, true, (111031/1000000)⟩⟩, ⟨.polynomial 15, [4, 83, 86, 12, 70], ⟨468, true, (153997/1000000)⟩⟩, ⟨.polynomial 126, [25, 83, 66, 2, 78], ⟨359, true, (160139/1000000)⟩⟩, ⟨.polynomial 127, [11, 39, 67, 54, 44], ⟨569, true, (126113/1000000)⟩⟩, ⟨.polynomial 128, [98, 55, 95, 17, 26], ⟨56, true, (226491/1000000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (226491/1000000)⟩, ⟨569, true, (126113/1000000)⟩, ⟨359, true, (160139/1000000)⟩, ⟨468, true, (153997/1000000)⟩, ⟨489, true, (111031/1000000)⟩, ⟨345, true, (69329/250000)⟩, ⟨48, true, (216067/1000000)⟩, ⟨357, true, (153789/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨56, true, (226491/1000000)⟩, ⟨569, true, (126113/1000000)⟩, ⟨359, true, (160139/1000000)⟩, ⟨468, true, (153997/1000000)⟩, ⟨489, true, (111031/1000000)⟩, ⟨357, true, (153789/1000000)⟩, ⟨236, true, (13751/100000)⟩, ⟨38, true, (448703/1000000)⟩, ⟨69, true, (237781/1000000)⟩, ⟨568, true, (114791/250000)⟩, ⟨456, true, (210397/500000)⟩, ⟨369, true, (415179/1000000)⟩, ⟨356, true, (223849/500000)⟩, ⟨58, true, (8976/15625)⟩, ⟨49, true, (546719/1000000)⟩, ⟨37, false, (201259/500000)⟩, ⟨367, false, (116681/500000)⟩, ⟨34, true, (505993/1000000)⟩, ⟨29, true, (79713/200000)⟩, ⟨39, true, (29801/40000)⟩, ⟨347, false, (342139/1000000)⟩, ⟨457, false, (143537/500000)⟩, ⟨78, false, (22903/100000)⟩, ⟨378, false, (317749/1000000)⟩, ⟨79, true, (284131/1000000)⟩, ⟨579, true, (100421/1000000)⟩, ⟨678, true, (156097/1000000)⟩, ⟨57, false, (146761/500000)⟩, ⟨56, false, (287587/1000000)⟩, ⟨467, true, (28349/250000)⟩, ⟨356, false, (66617/125000)⟩, ⟨679, false, (41417/250000)⟩, ⟨478, true, (6863/62500)⟩, ⟨567, true, (12063/100000)⟩, ⟨378, true, (249651/1000000)⟩, ⟨79, false, (64729/200000)⟩, ⟨37, true, (90751/250000)⟩, ⟨568, false, (291009/500000)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨89, false, (382287248221/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 7, 10, 11, 12, 15, 16, 17, 18, 22, 23, 25, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 43, 46, 50, 51, 52, 54, 55, 56, 58, 59, 60, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 129, [61, 9, 57, 12, 28], ⟨368, true, (293261/1000000)⟩⟩, ⟨.polynomial 130, [1, 4, 58, 11, 38], ⟨46, true, (25433/200000)⟩⟩, ⟨.polynomial 131, [60, 3, 10, 35, 33], ⟨56, true, (243933/1000000)⟩⟩, ⟨.polynomial 132, [58, 4, 57, 36, 34], ⟨256, true, (8657/62500)⟩⟩, ⟨.polynomial 133, [66, 29, 28, 60, 31], ⟨279, true, (185477/1000000)⟩⟩, ⟨.polynomial 134, [41, 37, 65, 39, 25], ⟨78, true, (46091/250000)⟩⟩, ⟨.polynomial 134, [42, 38, 66, 40, 28], ⟨347, true, (137707/500000)⟩⟩, ⟨.polynomial 134, [29, 27, 67, 41, 43], ⟨478, false, (151907/1000000)⟩⟩]
def state33 : List Endpoint := [⟨478, false, (151907/1000000)⟩, ⟨347, true, (137707/500000)⟩, ⟨78, true, (46091/250000)⟩, ⟨279, true, (185477/1000000)⟩, ⟨256, true, (8657/62500)⟩, ⟨56, true, (243933/1000000)⟩, ⟨46, true, (25433/200000)⟩, ⟨368, true, (293261/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 135, [44, 41, 66, 13, 35], ⟨367, true, (24739/125000)⟩⟩, ⟨.polynomial 136, [3, 61, 33, 43, 24], ⟨789, true, (218821/1000000)⟩⟩, ⟨.polynomial 137, [70, 0, 34, 42, 32], ⟨479, true, (5627/25000)⟩⟩, ⟨.polynomial 95, [69, 36, 35, 44, 42], ⟨57, true, (13163/50000)⟩⟩, ⟨.polynomial 95, [70, 37, 36, 45, 39], ⟨679, true, (37147/250000)⟩⟩, ⟨.polynomial 138, [68, 65, 8, 4, 44], ⟨237, true, (273783/1000000)⟩⟩, ⟨.polynomial 139, [69, 4, 9, 40, 45], ⟨278, true, (297599/1000000)⟩⟩, ⟨.polynomial 96, [6, 40, 67, 48, 46], ⟨357, true, (187683/1000000)⟩⟩]
def state34 : List Endpoint := [⟨357, true, (187683/1000000)⟩, ⟨278, true, (297599/1000000)⟩, ⟨237, true, (273783/1000000)⟩, ⟨679, true, (37147/250000)⟩, ⟨57, true, (13163/50000)⟩, ⟨479, true, (5627/25000)⟩, ⟨789, true, (218821/1000000)⟩, ⟨367, true, (24739/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 140, [50, 3, 68, 42, 32], ⟨789, true, (221167/1000000)⟩⟩, ⟨.polynomial 141, [46, 42, 6, 50, 48], ⟨457, true, (116313/500000)⟩⟩, ⟨.polynomial 141, [39, 49, 47, 43, 51], ⟨479, false, (299857/1000000)⟩⟩, ⟨.polynomial 142, [52, 2, 44, 45, 50], ⟨578, true, (12783/50000)⟩⟩, ⟨.polynomial 23, [27, 71, 33, 73, 59], ⟨48, true, (55373/250000)⟩⟩, ⟨.polynomial 97, [74, 30, 20, 72, 60], ⟨468, true, (81441/500000)⟩⟩, ⟨.polynomial 143, [75, 2, 56, 73, 14], ⟨358, true, (309359/1000000)⟩⟩, ⟨.polynomial 144, [41, 75, 42, 18, 58], ⟨239, true, (541493/1000000)⟩⟩]
def state35 : List Endpoint := [⟨239, true, (541493/1000000)⟩, ⟨358, true, (309359/1000000)⟩, ⟨468, true, (81441/500000)⟩, ⟨48, true, (55373/250000)⟩, ⟨578, true, (12783/50000)⟩, ⟨479, false, (299857/1000000)⟩, ⟨457, true, (116313/500000)⟩, ⟨789, true, (221167/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 145, [32, 19, 48, 78, 55], ⟨29, true, (425713/1000000)⟩⟩, ⟨.polynomial 145, [33, 20, 49, 79, 73], ⟨679, true, (148971/1000000)⟩⟩, ⟨.polynomial 146, [40, 75, 85, 76, 64], ⟨59, true, (15951/125000)⟩⟩, ⟨.polynomial 147, [0, 1, 35, 52, 62], ⟨569, true, (26503/200000)⟩⟩, ⟨.polynomial 148, [82, 53, 23, 0, 59], ⟨259, true, (51183/250000)⟩⟩, ⟨.polynomial 149, [79, 12, 33, 54, 10], ⟨589, true, (52889/500000)⟩⟩, ⟨.polynomial 150, [42, 90, 63, 47, 14, 28, 46], ⟨45, true, (2169/4000)⟩⟩, ⟨.polynomial 151, [43, 10, 30, 0, 8, 29, 68], ⟨34, true, (51119/100000)⟩⟩]
def state36 : List Endpoint := [⟨34, true, (51119/100000)⟩, ⟨45, true, (2169/4000)⟩, ⟨589, true, (52889/500000)⟩, ⟨259, true, (51183/250000)⟩, ⟨569, true, (26503/200000)⟩, ⟨59, true, (15951/125000)⟩, ⟨679, true, (148971/1000000)⟩, ⟨29, true, (425713/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 152, [65, 46, 57, 30, 4, 92, 63], ⟨45, true, (13739/25000)⟩⟩, ⟨.polynomial 153, [88, 6, 28, 30, 87, 21, 64], ⟨25, true, (492519/1000000)⟩⟩, ⟨.polynomial 154, [27, 91, 66, 95, 87, 92, 57], ⟨46, true, (139967/1000000)⟩⟩, ⟨.polynomial 155, [12, 43, 5, 96, 37, 92, 63], ⟨389, true, (170887/500000)⟩⟩, ⟨.polynomial 30, [87, 72, 13, 96, 89, 24, 58], ⟨345, true, (379919/1000000)⟩⟩, ⟨.polynomial 30, [88, 73, 14, 97, 90, 25, 77], ⟨78, true, (199207/1000000)⟩⟩, ⟨.polynomial 156, [44, 0, 93, 45, 24, 95, 54], ⟨28, true, (40531/100000)⟩⟩, ⟨.polynomial 157, [91, 0, 34, 46, 15, 1, 83], ⟨237, true, (149617/500000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (149617/500000)⟩, ⟨28, true, (40531/100000)⟩, ⟨78, true, (199207/1000000)⟩, ⟨345, true, (379919/1000000)⟩, ⟨389, true, (170887/500000)⟩, ⟨46, true, (139967/1000000)⟩, ⟨25, true, (492519/1000000)⟩, ⟨45, true, (13739/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨237, true, (149617/500000)⟩, ⟨78, true, (199207/1000000)⟩, ⟨345, true, (379919/1000000)⟩, ⟨389, true, (170887/500000)⟩, ⟨46, true, (139967/1000000)⟩, ⟨25, true, (492519/1000000)⟩, ⟨45, true, (13739/25000)⟩, ⟨34, true, (51119/100000)⟩, ⟨259, true, (51183/250000)⟩, ⟨569, true, (26503/200000)⟩, ⟨59, true, (15951/125000)⟩, ⟨679, true, (148971/1000000)⟩, ⟨29, true, (425713/1000000)⟩, ⟨239, true, (541493/1000000)⟩, ⟨358, true, (309359/1000000)⟩, ⟨468, true, (81441/500000)⟩, ⟨48, true, (55373/250000)⟩, ⟨578, true, (12783/50000)⟩, ⟨457, true, (116313/500000)⟩, ⟨357, true, (187683/1000000)⟩, ⟨278, true, (297599/1000000)⟩, ⟨279, true, (185477/1000000)⟩, ⟨256, true, (8657/62500)⟩, ⟨38, true, (448703/1000000)⟩, ⟨69, true, (237781/1000000)⟩, ⟨369, true, (415179/1000000)⟩, ⟨356, true, (223849/500000)⟩, ⟨37, false, (201259/500000)⟩, ⟨367, false, (116681/500000)⟩, ⟨39, true, (29801/40000)⟩, ⟨579, true, (100421/1000000)⟩, ⟨57, false, (146761/500000)⟩, ⟨467, true, (28349/250000)⟩, ⟨356, false, (66617/125000)⟩, ⟨679, false, (41417/250000)⟩, ⟨478, true, (6863/62500)⟩, ⟨567, true, (12063/100000)⟩, ⟨378, true, (249651/1000000)⟩, ⟨79, false, (64729/200000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨258, false, (374408637127/500000000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩]
theorem retainChecked38 : references state37 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 35, 36, 47, 48, 51, 52, 55, 56, 59, 65, 67, 69, 70, 71, 72, 73, 74, 75, 81, 82, 83, 85, 86, 87, 88, 90, 92, 94, 96, 97, 98, 100, 101, 102] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 158, [2, 1, 18, 23, 19, 16, 42], ⟨347, true, (29053/100000)⟩⟩, ⟨.polynomial 159, [27, 2, 37, 24, 20, 51, 43], ⟨367, true, (105371/500000)⟩⟩, ⟨.polynomial 160, [13, 25, 49, 52, 27, 3, 30], ⟨89, true, (677913/1000000)⟩⟩, ⟨.polynomial 161, [37, 45, 33, 53, 12, 4, 39], ⟨89, false, (37571/50000)⟩⟩, ⟨.polynomial 161, [40, 1, 34, 54, 13, 5, 38], ⟨58, true, (177333/250000)⟩⟩, ⟨.polynomial 162, [24, 17, 54, 34, 5, 15, 43], ⟨235, true, (28947/50000)⟩⟩, ⟨.polynomial 163, [55, 3, 23, 18, 26, 16, 44], ⟨258, true, (25937/40000)⟩⟩, ⟨.polynomial 164, [43, 36, 5, 17, 26, 31, 45], ⟨356, true, (49867/100000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (49867/100000)⟩, ⟨258, true, (25937/40000)⟩, ⟨235, true, (28947/50000)⟩, ⟨58, true, (177333/250000)⟩, ⟨89, false, (37571/50000)⟩, ⟨89, true, (677913/1000000)⟩, ⟨367, true, (105371/500000)⟩, ⟨347, true, (29053/100000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 164, [44, 37, 6, 18, 27, 32, 41], ⟨79, true, (60567/200000)⟩⟩, ⟨.polynomial 165, [36, 50, 16, 58, 61, 3, 14], ⟨347, false, (332811/1000000)⟩⟩, ⟨.polynomial 165, [37, 51, 17, 59, 62, 4, 9], ⟨25, false, (141049/250000)⟩⟩, ⟨.polynomial 166, [64, 4, 61, 5, 34, 33, 0], ⟨368, true, (39059/125000)⟩⟩, ⟨.polynomial 167, [49, 17, 13, 6, 35, 61, 52], ⟨37, true, (46743/125000)⟩⟩, ⟨.polynomial 167, [50, 18, 14, 7, 36, 62, 40], ⟨258, true, (695661/1000000)⟩⟩, ⟨.polynomial 31, [1, 22, 61, 19, 43, 63, 52], ⟨235, true, (3701/6250)⟩⟩, ⟨.polynomial 168, [67, 1, 50, 20, 31, 64, 56], ⟨78, true, (52867/250000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (52867/250000)⟩, ⟨235, true, (3701/6250)⟩, ⟨258, true, (695661/1000000)⟩, ⟨37, true, (46743/125000)⟩, ⟨368, true, (39059/125000)⟩, ⟨25, false, (141049/250000)⟩, ⟨347, false, (332811/1000000)⟩, ⟨79, true, (60567/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 169, [67, 24, 7, 38, 40, 65, 50], ⟨25, true, (100321/200000)⟩⟩, ⟨.polynomial 170, [45, 57, 54, 39, 5, 66, 2], ⟨678, false, (187629/1000000)⟩⟩, ⟨.polynomial 171, [0, 59, 53, 40, 33, 67, 4], ⟨467, false, (134129/1000000)⟩⟩, ⟨.polynomial 171, [51, 5, 54, 41, 34, 68, 60], ⟨678, true, (82873/500000)⟩⟩, ⟨.polynomial 172, [34, 32, 15, 33, 43, 28, 64], ⟨289, true, (144379/200000)⟩⟩, ⟨.polynomial 37, [74, 42, 72, 34, 8, 69, 49], ⟨29, true, (219369/500000)⟩⟩, ⟨.polynomial 105, [75, 1, 72, 35, 45, 70, 67], ⟨368, true, (168161/500000)⟩⟩, ⟨.polynomial 173, [60, 1, 7, 36, 46, 44, 62], ⟨37, true, (47457/125000)⟩⟩]
def state40 : List Endpoint := [⟨37, true, (47457/125000)⟩, ⟨368, true, (168161/500000)⟩, ⟨29, true, (219369/500000)⟩, ⟨289, true, (144379/200000)⟩, ⟨678, true, (82873/500000)⟩, ⟨467, false, (134129/1000000)⟩, ⟨678, false, (187629/1000000)⟩, ⟨25, true, (100321/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨37, true, (47457/125000)⟩, ⟨368, true, (168161/500000)⟩, ⟨678, true, (82873/500000)⟩, ⟨467, false, (134129/1000000)⟩, ⟨678, false, (187629/1000000)⟩, ⟨25, true, (100321/200000)⟩, ⟨78, true, (52867/250000)⟩, ⟨347, false, (332811/1000000)⟩, ⟨79, true, (60567/200000)⟩, ⟨356, true, (49867/100000)⟩, ⟨89, false, (37571/50000)⟩, ⟨345, true, (379919/1000000)⟩, ⟨389, true, (170887/500000)⟩, ⟨46, true, (139967/1000000)⟩, ⟨45, true, (13739/25000)⟩, ⟨59, true, (15951/125000)⟩, ⟨358, true, (309359/1000000)⟩, ⟨357, true, (187683/1000000)⟩, ⟨279, true, (185477/1000000)⟩, ⟨38, true, (448703/1000000)⟩, ⟨367, false, (116681/500000)⟩, ⟨39, true, (29801/40000)⟩, ⟨57, false, (146761/500000)⟩, ⟨478, true, (6863/62500)⟩, ⟨378, true, (249651/1000000)⟩, ⟨289, false, (404660860071/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 4, 5, 6, 7, 8, 14, 15, 16, 20, 26, 27, 28, 30, 34, 38, 43, 45, 47, 52, 53, 55, 59, 61, 63, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 174, [20, 25, 24, 31, 1, 18, 2], ⟨239, false, (623047/1000000)⟩⟩, ⟨.polynomial 175, [4, 29, 14, 18, 35, 12, 10], ⟨47, false, (51439/500000)⟩⟩, ⟨.polynomial 176, [36, 18, 8, 11, 35, 19, 6], ⟨35, true, (808391/1000000)⟩⟩, ⟨.polynomial 39, [25, 2, 8, 33, 35, 24, 40], ⟨359, false, (119967/500000)⟩⟩, ⟨.polynomial 177, [4, 33, 34, 18, 12, 15, 31], ⟨457, true, (258411/1000000)⟩⟩, ⟨.polynomial 110, [2, 28, 21, 40, 24, 0, 31], ⟨347, true, (30607/100000)⟩⟩, ⟨.polynomial 110, [32, 13, 3, 29, 22, 41, 1], ⟨38, false, (527643/1000000)⟩⟩, ⟨.polynomial 178, [22, 1, 28, 2, 3, 5, 35], ⟨479, true, (24579/100000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (24579/100000)⟩, ⟨38, false, (527643/1000000)⟩, ⟨347, true, (30607/100000)⟩, ⟨457, true, (258411/1000000)⟩, ⟨359, false, (119967/500000)⟩, ⟨35, true, (808391/1000000)⟩, ⟨47, false, (51439/500000)⟩, ⟨239, false, (623047/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨479, true, (24579/100000)⟩, ⟨38, false, (527643/1000000)⟩, ⟨347, true, (30607/100000)⟩, ⟨368, true, (168161/500000)⟩, ⟨467, false, (134129/1000000)⟩, ⟨89, false, (37571/50000)⟩, ⟨389, true, (170887/500000)⟩, ⟨39, true, (29801/40000)⟩, ⟨478, true, (6863/62500)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 9, 11, 18, 20, 29, 31, 41, 43, 44] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 179, [1, 4, 11, 8, 3, 10, 9], ⟨347, false, (157431/500000)⟩⟩, ⟨.polynomial 179, [12, 9, 4, 11, 10, 3, 5], ⟨38, true, (521547/1000000)⟩⟩, ⟨.polynomial 180, [7, 1, 8, 12, 9, 10, 2], ⟨38, false, (500423/1000000)⟩⟩]
def state42 : List Endpoint := [⟨38, false, (500423/1000000)⟩, ⟨38, true, (521547/1000000)⟩, ⟨347, false, (157431/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  exact false_of_endpoints (index := areaIndex (0,3,8))
    (l := 1) (u := 0) (low := (521547/1000000)) (high := (500423/1000000))
    hstate42 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmmpm
