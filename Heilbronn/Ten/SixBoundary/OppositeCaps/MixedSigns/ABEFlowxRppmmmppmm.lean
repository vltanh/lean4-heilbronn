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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRppmmmppm

/-! The scalar contradiction of the AB/EF route Rppmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmppmm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10998899547/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((7794142751/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((79316885849/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-180008765753/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2215871991/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4886159661/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-121639/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-9629006951/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2064368783/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-82962339521/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2205501173/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (60384894003/100000000000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨146, false, (126871/200000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (15339803951/25000000000)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨134, false, (859717/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨123, false, (120650104629/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨14, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨13, false, (317172389611/500000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨27, false, (104079000651/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨289, true, (184613711907/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (195373951771/500000000000)⟩, ⟨249, true, (59878624397/200000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (7446089237/20000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (60384894003/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((60384894003/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (812330713283/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((812330713283/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (303751597149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((303751597149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (363671/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((363671/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (126871/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((126871/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (15339803951/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((15339803951/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (20717/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((20717/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872141/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872141/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (185381517789/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((185381517789/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (859717/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((859717/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (558816663217/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((558816663217/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (817875186827/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((817875186827/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (161566205087/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((161566205087/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (859717/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((859717/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (122191521163/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((122191521163/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (120650104629/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((120650104629/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (140337/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((140337/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (120650104629/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((120650104629/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (6941/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((6941/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (363671/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((363671/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (363671/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((363671/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (12553910763/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((12553910763/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (665801953/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((665801953/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (317172389611/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((317172389611/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872141/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872141/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (105687255379/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((105687255379/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (104079000651/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((104079000651/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (33841815991/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((33841815991/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (140283/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-140283/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (112093/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-112093/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (561024127407/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-561024127407/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (127859/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127859/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (184613711907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-184613711907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (195373951771/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-195373951771/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (59878624397/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-59878624397/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (7446089237/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7446089237/20000000000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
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
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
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
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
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
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [100, 82, 98, 89, 25], ⟨28, true, (20751/200000)⟩⟩, ⟨.polynomial 1, [93, 79, 92, 82, 24], ⟨15, true, (108727/1000000)⟩⟩, ⟨.polynomial 2, [90, 78, 88, 84, 22], ⟨56, true, (12441/100000)⟩⟩, ⟨.polynomial 3, [72, 64, 71, 67, 14], ⟨246, true, (165323/1000000)⟩⟩, ⟨.polynomial 4, [104, 57, 96, 74, 21], ⟨38, true, (104307/1000000)⟩⟩, ⟨.polynomial 5, [77, 62, 75, 63, 11], ⟨234, true, (127319/1000000)⟩⟩, ⟨.polynomial 5, [78, 63, 76, 64, 24], ⟨138, true, (64751/500000)⟩⟩, ⟨.polynomial 6, [100, 49, 92, 65, 28], ⟨347, true, (59669/500000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (59669/500000)⟩, ⟨138, true, (64751/500000)⟩, ⟨234, true, (127319/1000000)⟩, ⟨38, true, (104307/1000000)⟩, ⟨246, true, (165323/1000000)⟩, ⟨56, true, (12441/100000)⟩, ⟨15, true, (108727/1000000)⟩, ⟨28, true, (20751/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [77, 49, 4, 50, 12], ⟨247, true, (125981/1000000)⟩⟩, ⟨.polynomial 8, [107, 63, 101, 75, 26], ⟨57, true, (128959/1000000)⟩⟩, ⟨.polynomial 9, [8, 41, 92, 46, 11], ⟨59, true, (23359/200000)⟩⟩, ⟨.polynomial 10, [78, 42, 76, 47, 12], ⟨259, true, (83073/500000)⟩⟩, ⟨.polynomial 11, [103, 48, 90, 68, 17], ⟨15, true, (22629/200000)⟩⟩, ⟨.polynomial 12, [85, 49, 76, 69, 25], ⟨139, true, (44583/200000)⟩⟩, ⟨.polynomial 13, [83, 50, 77, 61, 26], ⟨149, true, (7923/62500)⟩⟩, ⟨.polynomial 14, [10, 60, 97, 72, 35], ⟨358, true, (102073/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (102073/1000000)⟩, ⟨149, true, (7923/62500)⟩, ⟨139, true, (44583/200000)⟩, ⟨15, true, (22629/200000)⟩, ⟨259, true, (83073/500000)⟩, ⟨59, true, (23359/200000)⟩, ⟨57, true, (128959/1000000)⟩, ⟨247, true, (125981/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [50, 116, 77, 108, 4, 106, 39], ⟨256, true, (106509/1000000)⟩⟩, ⟨.polynomial 16, [90, 102, 71, 116, 83, 110, 39], ⟨237, true, (68917/500000)⟩⟩, ⟨.polynomial 17, [82, 101, 79, 105, 81, 104, 46], ⟨169, true, (115007/1000000)⟩⟩, ⟨.polynomial 18, [74, 104, 54, 112, 73, 105, 41], ⟨367, true, (27569/250000)⟩⟩, ⟨.polynomial 19, [71, 102, 70, 7, 13, 17, 45], ⟨168, true, (52271/500000)⟩⟩, ⟨.polynomial 20, [70, 10, 50, 113, 69, 11, 40], ⟨379, true, (100731/1000000)⟩⟩, ⟨.polynomial 21, [109, 88, 64, 120, 107, 89, 37], ⟨17, true, (72209/500000)⟩⟩, ⟨.polynomial 22, [66, 89, 64, 90, 65, 6, 38], ⟨167, true, (118161/1000000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (118161/1000000)⟩, ⟨17, true, (72209/500000)⟩, ⟨379, true, (100731/1000000)⟩, ⟨168, true, (52271/500000)⟩, ⟨367, true, (27569/250000)⟩, ⟨169, true, (115007/1000000)⟩, ⟨237, true, (68917/500000)⟩, ⟨256, true, (106509/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [116, 87, 76, 121, 13, 96, 36], ⟨39, true, (308309/1000000)⟩⟩, ⟨.polynomial 24, [9, 121, 107, 96, 20, 8, 50], ⟨268, true, (48813/500000)⟩⟩, ⟨.polynomial 25, [82, 87, 62, 97, 78, 90, 31], ⟨256, true, (1571/12500)⟩⟩, ⟨.polynomial 26, [79, 122, 16, 9, 2, 93, 52], ⟨279, true, (140587/1000000)⟩⟩, ⟨.polynomial 27, [105, 88, 102, 89, 104, 0, 54], ⟨678, true, (106333/1000000)⟩⟩, ⟨.polynomial 28, [124, 13, 103, 102, 28, 83, 54], ⟨278, true, (132969/1000000)⟩⟩, ⟨.polynomial 29, [116, 23, 106, 88, 114, 81, 54], ⟨468, true, (7107/50000)⟩⟩, ⟨.polynomial 30, [100, 9, 16, 13, 94, 23, 44], ⟨137, true, (74691/500000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (74691/500000)⟩, ⟨468, true, (7107/50000)⟩, ⟨278, true, (132969/1000000)⟩, ⟨678, true, (106333/1000000)⟩, ⟨279, true, (140587/1000000)⟩, ⟨256, true, (1571/12500)⟩, ⟨268, true, (48813/500000)⟩, ⟨39, true, (308309/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨137, true, (74691/500000)⟩, ⟨468, true, (7107/50000)⟩, ⟨278, true, (132969/1000000)⟩, ⟨678, true, (106333/1000000)⟩, ⟨279, true, (140587/1000000)⟩, ⟨256, true, (1571/12500)⟩, ⟨268, true, (48813/500000)⟩, ⟨167, true, (118161/1000000)⟩, ⟨17, true, (72209/500000)⟩, ⟨379, true, (100731/1000000)⟩, ⟨168, true, (52271/500000)⟩, ⟨367, true, (27569/250000)⟩, ⟨169, true, (115007/1000000)⟩, ⟨237, true, (68917/500000)⟩, ⟨358, true, (102073/1000000)⟩, ⟨149, true, (7923/62500)⟩, ⟨139, true, (44583/200000)⟩, ⟨15, true, (22629/200000)⟩, ⟨259, true, (83073/500000)⟩, ⟨59, true, (23359/200000)⟩, ⟨57, true, (128959/1000000)⟩, ⟨247, true, (125981/1000000)⟩, ⟨347, true, (59669/500000)⟩, ⟨138, true, (64751/500000)⟩, ⟨234, true, (127319/1000000)⟩, ⟨246, true, (165323/1000000)⟩, ⟨56, true, (12441/100000)⟩, ⟨589, false, (60384894003/100000000000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨134, false, (859717/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨123, false, (120650104629/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨14, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨27, false, (104079000651/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 83, 86, 88, 89, 90, 91, 93, 94, 95, 96, 98, 101, 102, 104, 107, 108, 109, 110, 111, 112, 114, 117, 118, 122, 124, 126, 128, 129, 132] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [79, 55, 15, 78, 76, 66, 38], ⟨157, true, (7913/62500)⟩⟩, ⟨.polynomial 32, [25, 13, 73, 75, 82, 62, 40], ⟨369, true, (168263/1000000)⟩⟩, ⟨.polynomial 33, [81, 54, 17, 4, 78, 62, 40], ⟨178, true, (1661/12500)⟩⟩, ⟨.polynomial 34, [20, 55, 89, 58, 91, 56, 31], ⟨79, true, (124347/1000000)⟩⟩, ⟨.polynomial 35, [98, 94, 29], ⟨24, true, (351323/1000000)⟩⟩, ⟨.polynomial 36, [99, 31, 10], ⟨25, true, (34309/100000)⟩⟩, ⟨.polynomial 37, [54, 26, 75], ⟨37, false, (325091/500000)⟩⟩, ⟨.polynomial 38, [98, 91, 18], ⟨37, true, (74069/250000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (74069/250000)⟩, ⟨37, false, (325091/500000)⟩, ⟨25, true, (34309/100000)⟩, ⟨24, true, (351323/1000000)⟩, ⟨79, true, (124347/1000000)⟩, ⟨178, true, (1661/12500)⟩, ⟨369, true, (168263/1000000)⟩, ⟨157, true, (7913/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [97, 28, 74], ⟨45, true, (314959/1000000)⟩⟩, ⟨.polynomial 40, [98, 17, 72], ⟨14, true, (165209/500000)⟩⟩, ⟨.polynomial 41, [100, 93, 11], ⟨48, true, (16407/50000)⟩⟩, ⟨.polynomial 42, [100, 7, 70], ⟨49, true, (310347/1000000)⟩⟩, ⟨.polynomial 43, [99, 95, 22], ⟨18, true, (145271/500000)⟩⟩, ⟨.polynomial 44, [97, 96, 16], ⟨78, true, (292333/1000000)⟩⟩, ⟨.polynomial 45, [27, 92, 83], ⟨235, true, (161917/500000)⟩⟩, ⟨.polynomial 46, [54, 36, 78], ⟨127, false, (20023/31250)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (20023/31250)⟩, ⟨235, true, (161917/500000)⟩, ⟨78, true, (292333/1000000)⟩, ⟨18, true, (145271/500000)⟩, ⟨49, true, (310347/1000000)⟩, ⟨48, true, (16407/50000)⟩, ⟨14, true, (165209/500000)⟩, ⟨45, true, (314959/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [37, 20, 75], ⟨249, true, (22473/62500)⟩⟩, ⟨.polynomial 48, [95, 19, 73], ⟨258, true, (318969/1000000)⟩⟩, ⟨.polynomial 49, [95, 93, 25], ⟨127, true, (304161/1000000)⟩⟩, ⟨.polynomial 50, [96, 25, 29], ⟨128, true, (4612/15625)⟩⟩, ⟨.polynomial 51, [97, 94, 32], ⟨129, true, (301007/1000000)⟩⟩, ⟨.polynomial 52, [90, 30, 76], ⟨359, true, (286731/1000000)⟩⟩, ⟨.polynomial 53, [85, 84, 29], ⟨146, true, (304161/1000000)⟩⟩, ⟨.polynomial 54, [9, 73], ⟨278, true, (17953/125000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (17953/125000)⟩, ⟨146, true, (304161/1000000)⟩, ⟨359, true, (286731/1000000)⟩, ⟨129, true, (301007/1000000)⟩, ⟨128, true, (4612/15625)⟩, ⟨127, true, (304161/1000000)⟩, ⟨258, true, (318969/1000000)⟩, ⟨249, true, (22473/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [14, 71], ⟨15, true, (127679/1000000)⟩⟩, ⟨.polynomial 56, [4, 9], ⟨179, true, (112477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [76, 101, 110, 120, 111, 5, 0], ⟨169, true, (133653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 101, 109, 121, 119, 12, 5], ⟨356, true, (45617/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 102, 110, 122, 20, 41, 37], ⟨367, true, (70837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [78, 103, 111, 123, 117, 11, 83], ⟨568, true, (35907/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [79, 104, 112, 124, 16, 6, 82], ⟨678, true, (13699/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 3, 57, 122, 20, 102, 96], ⟨468, true, (191391/1000000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (191391/1000000)⟩, ⟨678, true, (13699/100000)⟩, ⟨568, true, (35907/100000)⟩, ⟨367, true, (70837/500000)⟩, ⟨356, true, (45617/125000)⟩, ⟨169, true, (133653/1000000)⟩, ⟨179, true, (112477/1000000)⟩, ⟨15, true, (127679/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 3, 116, 123, 7, 102, 31], ⟨156, true, (94449/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [79, 96, 41, 122, 28, 112], ⟨247, true, (133657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [79, 2, 117, 124, 25, 122], ⟨56, true, (8063/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 5, 118, 0, 131, 20, 115], ⟨236, true, (58871/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [80, 92, 22, 56, 132, 21, 116], ⟨237, true, (6831/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [79, 106, 115, 0, 133, 85], ⟨37, false, (78579/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [80, 107, 116, 1, 32, 130], ⟨57, true, (137453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [81, 108, 117, 2, 18, 55, 96], ⟨179, true, (137787/1000000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (137787/1000000)⟩, ⟨57, true, (137453/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨237, true, (6831/40000)⟩, ⟨236, true, (58871/500000)⟩, ⟨56, true, (8063/62500)⟩, ⟨247, true, (133657/1000000)⟩, ⟨156, true, (94449/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨179, true, (137787/1000000)⟩, ⟨57, true, (137453/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨237, true, (6831/40000)⟩, ⟨236, true, (58871/500000)⟩, ⟨56, true, (8063/62500)⟩, ⟨247, true, (133657/1000000)⟩, ⟨156, true, (94449/500000)⟩, ⟨468, true, (191391/1000000)⟩, ⟨678, true, (13699/100000)⟩, ⟨356, true, (45617/125000)⟩, ⟨169, true, (133653/1000000)⟩, ⟨15, true, (127679/1000000)⟩, ⟨146, true, (304161/1000000)⟩, ⟨359, true, (286731/1000000)⟩, ⟨129, true, (301007/1000000)⟩, ⟨128, true, (4612/15625)⟩, ⟨127, true, (304161/1000000)⟩, ⟨249, true, (22473/62500)⟩, ⟨18, true, (145271/500000)⟩, ⟨49, true, (310347/1000000)⟩, ⟨14, true, (165209/500000)⟩, ⟨178, true, (1661/12500)⟩, ⟨369, true, (168263/1000000)⟩, ⟨157, true, (7913/62500)⟩, ⟨137, true, (74691/500000)⟩, ⟨256, true, (1571/12500)⟩, ⟨379, true, (100731/1000000)⟩, ⟨168, true, (52271/500000)⟩, ⟨358, true, (102073/1000000)⟩, ⟨149, true, (7923/62500)⟩, ⟨259, true, (83073/500000)⟩, ⟨59, true, (23359/200000)⟩, ⟨347, true, (59669/500000)⟩, ⟨138, true, (64751/500000)⟩, ⟨246, true, (165323/1000000)⟩, ⟨589, false, (60384894003/100000000000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨134, false, (859717/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨123, false, (120650104629/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨27, false, (104079000651/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 18, 19, 20, 21, 23, 27, 28, 30, 37, 38, 39, 40, 45, 49, 50, 54, 55, 58, 59, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 123, 124, 125, 129, 130, 131, 133, 134, 135, 136] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [50, 73, 80, 4, 31, 14, 63], ⟨569, true, (134143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [50, 72, 82, 7, 91, 21, 33], ⟨79, true, (42737/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [51, 73, 83, 8, 81, 68, 1], ⟨679, true, (130313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 16, 83, 38, 86, 79, 37], ⟨368, true, (100019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 72, 21, 10, 35, 73, 67], ⟨579, true, (6307/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [50, 16, 84, 85, 87, 23], ⟨246, true, (87669/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [51, 17, 85, 86, 54, 36], ⟨146, false, (552467/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [52, 18, 86, 87, 88, 31, 2], ⟨567, true, (99909/1000000)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (99909/1000000)⟩, ⟨146, false, (552467/1000000)⟩, ⟨246, true, (87669/500000)⟩, ⟨579, true, (6307/62500)⟩, ⟨368, true, (100019/1000000)⟩, ⟨679, true, (130313/1000000)⟩, ⟨79, true, (42737/250000)⟩, ⟨569, true, (134143/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 76, 33, 41, 22, 77, 71], ⟨579, true, (28489/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [52, 74, 36, 42, 13, 3, 88], ⟨267, true, (13411/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 75, 37, 43, 83, 23, 21], ⟨167, true, (128227/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [52, 2, 38, 85, 87, 81, 75], ⟨478, true, (29773/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [5, 1, 79, 80, 88, 46, 8], ⟨378, true, (50163/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [52, 35, 1, 81, 82, 76, 74], ⟨579, true, (58391/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [52, 74, 79, 2, 35, 33, 100], ⟨17, true, (79793/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [53, 75, 80, 3, 97, 31, 30], ⟨127, true, (44671/125000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (44671/125000)⟩, ⟨17, true, (79793/500000)⟩, ⟨579, true, (58391/500000)⟩, ⟨378, true, (50163/500000)⟩, ⟨478, true, (29773/250000)⟩, ⟨167, true, (128227/1000000)⟩, ⟨267, true, (13411/125000)⟩, ⟨579, true, (28489/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [54, 76, 81, 4, 29, 44, 27], ⟨167, true, (140807/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 77, 3, 79, 27, 13, 40], ⟨367, true, (151329/1000000)⟩⟩, ⟨.polynomial 57, [100, 63], ⟨249, true, (9837/25000)⟩⟩, ⟨.polynomial 58, [104, 11], ⟨35, true, (699759/1000000)⟩⟩, ⟨.polynomial 59, [105, 12], ⟨58, true, (699759/1000000)⟩⟩, ⟨.polynomial 60, [11, 88], ⟨124, true, (353569/500000)⟩⟩, ⟨.polynomial 61, [113, 27, 48], ⟨25, true, (43461/125000)⟩⟩, ⟨.polynomial 62, [112, 108, 5], ⟨37, true, (337329/1000000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (337329/1000000)⟩, ⟨25, true, (43461/125000)⟩, ⟨124, true, (353569/500000)⟩, ⟨58, true, (699759/1000000)⟩, ⟨35, true, (699759/1000000)⟩, ⟨249, true, (9837/25000)⟩, ⟨367, true, (151329/1000000)⟩, ⟨167, true, (140807/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨37, true, (337329/1000000)⟩, ⟨25, true, (43461/125000)⟩, ⟨124, true, (353569/500000)⟩, ⟨58, true, (699759/1000000)⟩, ⟨35, true, (699759/1000000)⟩, ⟨249, true, (9837/25000)⟩, ⟨167, true, (140807/1000000)⟩, ⟨127, true, (44671/125000)⟩, ⟨17, true, (79793/500000)⟩, ⟨579, true, (58391/500000)⟩, ⟨378, true, (50163/500000)⟩, ⟨478, true, (29773/250000)⟩, ⟨267, true, (13411/125000)⟩, ⟨146, false, (552467/1000000)⟩, ⟨368, true, (100019/1000000)⟩, ⟨679, true, (130313/1000000)⟩, ⟨79, true, (42737/250000)⟩, ⟨179, true, (137787/1000000)⟩, ⟨57, true, (137453/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨237, true, (6831/40000)⟩, ⟨236, true, (58871/500000)⟩, ⟨156, true, (94449/500000)⟩, ⟨468, true, (191391/1000000)⟩, ⟨678, true, (13699/100000)⟩, ⟨169, true, (133653/1000000)⟩, ⟨15, true, (127679/1000000)⟩, ⟨18, true, (145271/500000)⟩, ⟨256, true, (1571/12500)⟩, ⟨379, true, (100731/1000000)⟩, ⟨358, true, (102073/1000000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨27, false, (104079000651/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 17, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 33, 35, 36, 43, 50, 51, 53, 61, 62, 63, 64, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [73, 18, 58], ⟨45, true, (323453/1000000)⟩⟩, ⟨.polynomial 64, [74, 9, 56], ⟨14, true, (172793/500000)⟩⟩, ⟨.polynomial 65, [76, 72, 25], ⟨48, true, (377391/1000000)⟩⟩, ⟨.polynomial 66, [76, 19, 56], ⟨49, true, (89237/250000)⟩⟩, ⟨.polynomial 67, [75, 74, 28], ⟨78, true, (32299/100000)⟩⟩, ⟨.polynomial 68, [25, 73, 66], ⟨235, true, (14271/40000)⟩⟩, ⟨.polynomial 69, [27, 73, 66], ⟨123, true, (151871/500000)⟩⟩, ⟨.polynomial 70, [35, 74, 29], ⟨125, true, (203789/500000)⟩⟩]
def state12 : List Endpoint := [⟨125, true, (203789/500000)⟩, ⟨123, true, (151871/500000)⟩, ⟨235, true, (14271/40000)⟩, ⟨78, true, (32299/100000)⟩, ⟨49, true, (89237/250000)⟩, ⟨48, true, (377391/1000000)⟩, ⟨14, true, (172793/500000)⟩, ⟨45, true, (323453/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [75, 74, 33], ⟨129, true, (319653/1000000)⟩⟩, ⟨.polynomial 72, [70, 38, 18], ⟨359, true, (310513/1000000)⟩⟩, ⟨.polynomial 73, [65, 64, 16], ⟨146, true, (326807/1000000)⟩⟩, ⟨.polynomial 74, [65, 64, 26], ⟨469, true, (316313/1000000)⟩⟩, ⟨.polynomial 75, [63, 21, 62], ⟨589, true, (151391/500000)⟩⟩, ⟨.polynomial 2, [12, 83, 87, 16, 57], ⟨56, true, (13083/100000)⟩⟩, ⟨.polynomial 3, [16, 80, 19, 81, 50], ⟨246, true, (2862/15625)⟩⟩, ⟨.polynomial 4, [93, 45, 19, 84, 56], ⟨38, true, (106273/1000000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (106273/1000000)⟩, ⟨246, true, (2862/15625)⟩, ⟨56, true, (13083/100000)⟩, ⟨589, true, (151391/500000)⟩, ⟨469, true, (316313/1000000)⟩, ⟨146, true, (326807/1000000)⟩, ⟨359, true, (310513/1000000)⟩, ⟨129, true, (319653/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 5, [9, 79, 85, 80, 58], ⟨138, true, (33329/250000)⟩⟩, ⟨.polynomial 7, [19, 71, 2, 72, 30], ⟨247, true, (14987/100000)⟩⟩, ⟨.polynomial 8, [19, 79, 22, 86, 59], ⟨57, true, (69413/500000)⟩⟩, ⟨.polynomial 9, [45, 6, 22, 71, 50], ⟨59, true, (63851/500000)⟩⟩, ⟨.polynomial 12, [13, 72, 11, 82, 57], ⟨139, true, (126793/500000)⟩⟩, ⟨.polynomial 13, [23, 73, 12, 80, 58], ⟨149, true, (27047/200000)⟩⟩, ⟨.polynomial 14, [6, 79, 25, 85, 66], ⟨358, true, (103061/1000000)⟩⟩, ⟨.polynomial 17, [90, 19, 89, 21, 14, 97, 72], ⟨169, true, (35113/250000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (35113/250000)⟩, ⟨358, true, (103061/1000000)⟩, ⟨149, true, (27047/200000)⟩, ⟨139, true, (126793/500000)⟩, ⟨59, true, (63851/500000)⟩, ⟨57, true, (69413/500000)⟩, ⟨247, true, (14987/100000)⟩, ⟨138, true, (33329/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [84, 27, 38, 50, 7, 10, 70], ⟨168, true, (109259/1000000)⟩⟩, ⟨.polynomial 21, [23, 93, 80, 26, 98, 17, 65], ⟨17, true, (167571/1000000)⟩⟩, ⟨.polynomial 76, [100, 17, 14, 103, 22, 93, 65], ⟨69, true, (6713/62500)⟩⟩, ⟨.polynomial 24, [4, 103, 30, 48, 11, 55, 73], ⟨268, true, (60387/500000)⟩⟩, ⟨.polynomial 25, [90, 94, 80, 49, 18, 95, 62], ⟨256, true, (66631/500000)⟩⟩, ⟨.polynomial 77, [81, 49, 8, 97, 19, 36, 64], ⟨279, true, (86243/500000)⟩⟩, ⟨.polynomial 31, [32, 39, 8, 98, 21, 88, 68], ⟨157, true, (154593/1000000)⟩⟩, ⟨.polynomial 78, [109, 82, 25, 26, 32, 41, 77], ⟨278, true, (182041/1000000)⟩⟩]
def state15 : List Endpoint := [⟨278, true, (182041/1000000)⟩, ⟨157, true, (154593/1000000)⟩, ⟨279, true, (86243/500000)⟩, ⟨256, true, (66631/500000)⟩, ⟨268, true, (60387/500000)⟩, ⟨69, true, (6713/62500)⟩, ⟨17, true, (167571/1000000)⟩, ⟨168, true, (109259/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [34, 82, 10, 0, 23, 43, 70], ⟨178, true, (79503/500000)⟩⟩, ⟨.polynomial 79, [37, 83, 10, 49, 17, 42, 76], ⟨379, true, (6851/62500)⟩⟩, ⟨.polynomial 34, [60, 84, 61, 43, 37, 51, 65], ⟨79, true, (87539/500000)⟩⟩, ⟨.polynomial 80, [111, 8, 101], ⟨29, true, (9169/31250)⟩⟩, ⟨.polynomial 39, [109, 17, 94], ⟨45, true, (162413/500000)⟩⟩, ⟨.polynomial 40, [110, 11, 92], ⟨14, true, (353571/1000000)⟩⟩, ⟨.polynomial 42, [111, 3, 91], ⟨49, true, (180539/500000)⟩⟩, ⟨.polynomial 47, [21, 9, 92], ⟨249, true, (103839/250000)⟩⟩]
def state16 : List Endpoint := [⟨249, true, (103839/250000)⟩, ⟨49, true, (180539/500000)⟩, ⟨14, true, (353571/1000000)⟩, ⟨45, true, (162413/500000)⟩, ⟨29, true, (9169/31250)⟩, ⟨79, true, (87539/500000)⟩, ⟨379, true, (6851/62500)⟩, ⟨178, true, (79503/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨249, true, (103839/250000)⟩, ⟨49, true, (180539/500000)⟩, ⟨14, true, (353571/1000000)⟩, ⟨45, true, (162413/500000)⟩, ⟨29, true, (9169/31250)⟩, ⟨379, true, (6851/62500)⟩, ⟨178, true, (79503/500000)⟩, ⟨278, true, (182041/1000000)⟩, ⟨157, true, (154593/1000000)⟩, ⟨279, true, (86243/500000)⟩, ⟨256, true, (66631/500000)⟩, ⟨268, true, (60387/500000)⟩, ⟨69, true, (6713/62500)⟩, ⟨168, true, (109259/1000000)⟩, ⟨169, true, (35113/250000)⟩, ⟨358, true, (103061/1000000)⟩, ⟨149, true, (27047/200000)⟩, ⟨59, true, (63851/500000)⟩, ⟨57, true, (69413/500000)⟩, ⟨247, true, (14987/100000)⟩, ⟨138, true, (33329/250000)⟩, ⟨246, true, (2862/15625)⟩, ⟨56, true, (13083/100000)⟩, ⟨589, true, (151391/500000)⟩, ⟨469, true, (316313/1000000)⟩, ⟨146, true, (326807/1000000)⟩, ⟨235, true, (14271/40000)⟩, ⟨78, true, (32299/100000)⟩, ⟨48, true, (377391/1000000)⟩, ⟨37, true, (337329/1000000)⟩, ⟨124, true, (353569/500000)⟩, ⟨58, true, (699759/1000000)⟩, ⟨35, true, (699759/1000000)⟩, ⟨167, true, (140807/1000000)⟩, ⟨579, true, (58391/500000)⟩, ⟨267, true, (13411/125000)⟩, ⟨179, true, (137787/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨237, true, (6831/40000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨27, false, (104079000651/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 34, 35, 37, 40, 42, 43, 44, 46, 49, 52, 57, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [76, 7, 59], ⟨258, true, (368041/1000000)⟩⟩, ⟨.polynomial 50, [76, 12, 14], ⟨128, true, (323033/1000000)⟩⟩, ⟨.polynomial 51, [77, 76, 16], ⟨129, true, (81613/250000)⟩⟩, ⟨.polynomial 52, [72, 8, 37], ⟨359, true, (159699/500000)⟩⟩, ⟨.polynomial 55, [6, 57], ⟨15, true, (1093/8000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [61, 40, 84, 89, 85, 2, 41], ⟨169, true, (35681/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 80, 18, 90, 38, 32, 2], ⟨356, true, (78787/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [62, 81, 19, 91, 36, 45, 12], ⟨367, true, (81061/500000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (81061/500000)⟩, ⟨356, true, (78787/200000)⟩, ⟨169, true, (35681/250000)⟩, ⟨15, true, (1093/8000)⟩, ⟨359, true, (159699/500000)⟩, ⟨129, true, (81613/250000)⟩, ⟨128, true, (323033/1000000)⟩, ⟨258, true, (368041/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [63, 82, 20, 92, 39, 7, 31], ⟨568, true, (38591/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [64, 83, 21, 93, 36, 16, 67], ⟨678, true, (75787/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 3, 32, 93, 38, 81, 75], ⟨468, true, (44291/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 80, 29, 40, 39, 82, 76], ⟨478, true, (4933/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [49, 4, 91, 95, 7, 82, 20], ⟨156, true, (100993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [50, 5, 92, 96, 30, 9, 47], ⟨569, true, (149573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [66, 3, 92, 96, 17, 45], ⟨56, true, (65503/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [67, 4, 93, 97, 69, 88, 30], ⟨356, false, (619587/1000000)⟩⟩]
def state18 : List Endpoint := [⟨356, false, (619587/1000000)⟩, ⟨56, true, (65503/500000)⟩, ⟨569, true, (149573/1000000)⟩, ⟨156, true, (100993/500000)⟩, ⟨478, true, (4933/40000)⟩, ⟨468, true, (44291/200000)⟩, ⟨678, true, (75787/500000)⟩, ⟨568, true, (38591/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 7, 94, 1, 102, 42, 93], ⟨236, true, (121273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 76, 44, 35, 103, 43, 94], ⟨237, true, (38239/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [66, 84, 94, 37, 22, 19, 35], ⟨79, true, (3769/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 85, 95, 38, 93, 43, 5], ⟨679, true, (14087/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 45, 95, 41, 97, 91, 40], ⟨368, true, (101589/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [65, 15, 95, 96, 51, 21], ⟨246, true, (23351/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [66, 16, 96, 97, 69, 38], ⟨146, false, (275529/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [67, 17, 97, 98, 99, 31, 57], ⟨567, true, (13401/125000)⟩⟩]
def state19 : List Endpoint := [⟨567, true, (13401/125000)⟩, ⟨146, false, (275529/500000)⟩, ⟨246, true, (23351/125000)⟩, ⟨368, true, (101589/1000000)⟩, ⟨679, true, (14087/100000)⟩, ⟨79, true, (3769/20000)⟩, ⟨237, true, (38239/200000)⟩, ⟨236, true, (121273/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 16, 93, 56, 9], ⟨57, true, (17593/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 58, 87, 88, 55, 3], ⟨247, true, (150867/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 59, 88, 89, 97, 46, 5], ⟨378, true, (101253/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [68, 33, 15, 90, 91, 87, 50], ⟨579, true, (119823/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [68, 86, 89, 16, 58, 26, 25], ⟨127, true, (5977/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [69, 87, 90, 17, 7, 40, 103], ⟨267, true, (27903/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [70, 88, 91, 18, 55, 43, 24], ⟨167, true, (29871/200000)⟩⟩, ⟨.polynomial 58, [110, 7], ⟨35, true, (353529/500000)⟩⟩]
def state20 : List Endpoint := [⟨35, true, (353529/500000)⟩, ⟨167, true, (29871/200000)⟩, ⟨267, true, (27903/250000)⟩, ⟨127, true, (5977/15625)⟩, ⟨579, true, (119823/1000000)⟩, ⟨378, true, (101253/1000000)⟩, ⟨247, true, (150867/1000000)⟩, ⟨57, true, (17593/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨35, true, (353529/500000)⟩, ⟨167, true, (29871/200000)⟩, ⟨267, true, (27903/250000)⟩, ⟨127, true, (5977/15625)⟩, ⟨579, true, (119823/1000000)⟩, ⟨378, true, (101253/1000000)⟩, ⟨247, true, (150867/1000000)⟩, ⟨57, true, (17593/125000)⟩, ⟨567, true, (13401/125000)⟩, ⟨146, false, (275529/500000)⟩, ⟨368, true, (101589/1000000)⟩, ⟨679, true, (14087/100000)⟩, ⟨79, true, (3769/20000)⟩, ⟨237, true, (38239/200000)⟩, ⟨236, true, (121273/1000000)⟩, ⟨356, false, (619587/1000000)⟩, ⟨56, true, (65503/500000)⟩, ⟨156, true, (100993/500000)⟩, ⟨478, true, (4933/40000)⟩, ⟨468, true, (44291/200000)⟩, ⟨678, true, (75787/500000)⟩, ⟨367, true, (81061/500000)⟩, ⟨169, true, (35681/250000)⟩, ⟨15, true, (1093/8000)⟩, ⟨14, true, (353571/1000000)⟩, ⟨379, true, (6851/62500)⟩, ⟨279, true, (86243/500000)⟩, ⟨256, true, (66631/500000)⟩, ⟨358, true, (103061/1000000)⟩, ⟨149, true, (27047/200000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 27, 34, 37, 41, 42, 47, 48, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [70, 8], ⟨58, true, (353529/500000)⟩⟩, ⟨.polynomial 60, [3, 54], ⟨124, true, (355731/500000)⟩⟩, ⟨.polynomial 61, [76, 18, 29], ⟨25, true, (89317/250000)⟩⟩, ⟨.polynomial 62, [76, 73, 24], ⟨37, true, (174061/500000)⟩⟩, ⟨.polynomial 63, [75, 11, 61], ⟨45, true, (40843/125000)⟩⟩, ⟨.polynomial 65, [77, 74, 24], ⟨48, true, (81491/200000)⟩⟩, ⟨.polynomial 66, [77, 18, 58], ⟨49, true, (7489/20000)⟩⟩, ⟨.polynomial 67, [77, 76, 27], ⟨78, true, (168787/500000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (168787/500000)⟩, ⟨49, true, (7489/20000)⟩, ⟨48, true, (81491/200000)⟩, ⟨45, true, (40843/125000)⟩, ⟨37, true, (174061/500000)⟩, ⟨25, true, (89317/250000)⟩, ⟨124, true, (355731/500000)⟩, ⟨58, true, (353529/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [21, 75, 68], ⟨235, true, (75439/200000)⟩⟩, ⟨.polynomial 69, [23, 75, 68], ⟨123, true, (307273/1000000)⟩⟩, ⟨.polynomial 81, [16, 36, 62], ⟨249, true, (416353/1000000)⟩⟩, ⟨.polynomial 70, [38, 77, 28], ⟨125, true, (53531/125000)⟩⟩, ⟨.polynomial 71, [78, 77, 34], ⟨129, true, (82181/250000)⟩⟩, ⟨.polynomial 72, [73, 38, 17], ⟨359, true, (322439/1000000)⟩⟩, ⟨.polynomial 73, [68, 67, 15], ⟨146, true, (67071/200000)⟩⟩, ⟨.polynomial 74, [68, 67, 26], ⟨469, true, (32687/100000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (32687/100000)⟩, ⟨146, true, (67071/200000)⟩, ⟨359, true, (322439/1000000)⟩, ⟨129, true, (82181/250000)⟩, ⟨125, true, (53531/125000)⟩, ⟨249, true, (416353/1000000)⟩, ⟨123, true, (307273/1000000)⟩, ⟨235, true, (75439/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 75, [66, 20, 65], ⟨589, true, (305823/1000000)⟩⟩, ⟨.polynomial 2, [12, 86, 89, 16, 61], ⟨56, true, (16523/125000)⟩⟩, ⟨.polynomial 3, [16, 83, 7, 84, 54], ⟨246, true, (93847/500000)⟩⟩, ⟨.polynomial 4, [95, 47, 19, 87, 60], ⟨38, true, (107371/1000000)⟩⟩, ⟨.polynomial 5, [10, 82, 88, 83, 62], ⟨138, true, (6693/50000)⟩⟩, ⟨.polynomial 7, [19, 74, 2, 75, 30], ⟨247, true, (151747/1000000)⟩⟩, ⟨.polynomial 82, [22, 30, 4, 82, 37], ⟨57, true, (17773/125000)⟩⟩, ⟨.polynomial 9, [46, 6, 22, 74, 54], ⟨59, true, (132383/1000000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (132383/1000000)⟩, ⟨57, true, (17773/125000)⟩, ⟨247, true, (151747/1000000)⟩, ⟨138, true, (6693/50000)⟩, ⟨38, true, (107371/1000000)⟩, ⟨246, true, (93847/500000)⟩, ⟨56, true, (16523/125000)⟩, ⟨589, true, (305823/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 83, [14, 53, 11, 87, 63], ⟨139, true, (262849/1000000)⟩⟩, ⟨.polynomial 13, [23, 76, 12, 83, 62], ⟨149, true, (68641/500000)⟩⟩, ⟨.polynomial 14, [6, 82, 25, 88, 70], ⟨358, true, (20827/200000)⟩⟩, ⟨.polynomial 17, [93, 20, 92, 51, 14, 99, 75], ⟨169, true, (363/2500)⟩⟩, ⟨.polynomial 19, [87, 27, 38, 51, 7, 10, 74], ⟨168, true, (111599/1000000)⟩⟩, ⟨.polynomial 21, [53, 96, 83, 26, 100, 17, 69], ⟨17, true, (173391/1000000)⟩⟩, ⟨.polynomial 76, [102, 17, 14, 105, 23, 96, 69], ⟨69, true, (4457/40000)⟩⟩, ⟨.polynomial 24, [4, 105, 30, 45, 11, 58, 77], ⟨268, true, (31457/250000)⟩⟩]
def state24 : List Endpoint := [⟨268, true, (31457/250000)⟩, ⟨69, true, (4457/40000)⟩, ⟨17, true, (173391/1000000)⟩, ⟨168, true, (111599/1000000)⟩, ⟨169, true, (363/2500)⟩, ⟨358, true, (20827/200000)⟩, ⟨149, true, (68641/500000)⟩, ⟨139, true, (262849/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [93, 97, 83, 46, 18, 98, 66], ⟨256, true, (27069/200000)⟩⟩, ⟨.polynomial 77, [84, 46, 8, 100, 19, 36, 68], ⟨279, true, (2373/12500)⟩⟩, ⟨.polynomial 31, [32, 38, 8, 101, 21, 91, 72], ⟨157, true, (19897/125000)⟩⟩, ⟨.polynomial 78, [111, 85, 26, 27, 32, 40, 81], ⟨278, true, (197393/1000000)⟩⟩, ⟨.polynomial 33, [34, 85, 10, 0, 23, 54, 74], ⟨178, true, (82817/500000)⟩⟩, ⟨.polynomial 79, [37, 86, 10, 49, 17, 41, 80], ⟨379, true, (22647/200000)⟩⟩, ⟨.polynomial 80, [112, 7, 103], ⟨29, true, (11897/40000)⟩⟩, ⟨.polynomial 39, [110, 16, 96], ⟨45, true, (41023/125000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (41023/125000)⟩, ⟨29, true, (11897/40000)⟩, ⟨379, true, (22647/200000)⟩, ⟨178, true, (82817/500000)⟩, ⟨278, true, (197393/1000000)⟩, ⟨157, true, (19897/125000)⟩, ⟨279, true, (2373/12500)⟩, ⟨256, true, (27069/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨45, true, (41023/125000)⟩, ⟨29, true, (11897/40000)⟩, ⟨379, true, (22647/200000)⟩, ⟨178, true, (82817/500000)⟩, ⟨278, true, (197393/1000000)⟩, ⟨157, true, (19897/125000)⟩, ⟨279, true, (2373/12500)⟩, ⟨256, true, (27069/200000)⟩, ⟨268, true, (31457/250000)⟩, ⟨69, true, (4457/40000)⟩, ⟨17, true, (173391/1000000)⟩, ⟨168, true, (111599/1000000)⟩, ⟨169, true, (363/2500)⟩, ⟨358, true, (20827/200000)⟩, ⟨149, true, (68641/500000)⟩, ⟨59, true, (132383/1000000)⟩, ⟨57, true, (17773/125000)⟩, ⟨247, true, (151747/1000000)⟩, ⟨138, true, (6693/50000)⟩, ⟨246, true, (93847/500000)⟩, ⟨56, true, (16523/125000)⟩, ⟨589, true, (305823/1000000)⟩, ⟨469, true, (32687/100000)⟩, ⟨146, true, (67071/200000)⟩, ⟨235, true, (75439/200000)⟩, ⟨78, true, (168787/500000)⟩, ⟨49, true, (7489/20000)⟩, ⟨48, true, (81491/200000)⟩, ⟨37, true, (174061/500000)⟩, ⟨124, true, (355731/500000)⟩, ⟨58, true, (353529/500000)⟩, ⟨35, true, (353529/500000)⟩, ⟨167, true, (29871/200000)⟩, ⟨579, true, (119823/1000000)⟩, ⟨237, true, (38239/200000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 31, 32, 33, 34, 36, 38, 39, 40, 41, 44, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 40, [76, 10, 59], ⟨14, true, (359391/1000000)⟩⟩, ⟨.polynomial 47, [18, 7, 58], ⟨249, true, (434587/1000000)⟩⟩, ⟨.polynomial 48, [74, 6, 57], ⟨258, true, (383393/1000000)⟩⟩, ⟨.polynomial 50, [74, 11, 14], ⟨128, true, (330427/1000000)⟩⟩, ⟨.polynomial 51, [75, 74, 16], ⟨129, true, (207/625)⟩⟩, ⟨.polynomial 52, [70, 7, 38], ⟨359, true, (163029/500000)⟩⟩, ⟨.polynomial 55, [5, 56], ⟨15, true, (69437/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 77, 16, 86, 38, 31, 1], ⟨356, true, (403893/1000000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (403893/1000000)⟩, ⟨15, true, (69437/500000)⟩, ⟨359, true, (163029/500000)⟩, ⟨129, true, (207/625)⟩, ⟨128, true, (330427/1000000)⟩, ⟨258, true, (383393/1000000)⟩, ⟨249, true, (434587/1000000)⟩, ⟨14, true, (359391/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 78, 17, 87, 36, 42, 10], ⟨367, true, (171011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [61, 79, 18, 88, 39, 6, 30], ⟨568, true, (49099/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [62, 80, 19, 89, 35, 14, 64], ⟨678, true, (79027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 3, 31, 89, 38, 78, 72], ⟨468, true, (1909/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [63, 77, 28, 40, 39, 79, 73], ⟨478, true, (126531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [48, 4, 88, 91, 6, 79, 18], ⟨156, true, (204247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [49, 5, 89, 92, 29, 8, 47], ⟨569, true, (123/800)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 3, 89, 92, 15, 45], ⟨56, true, (8273/62500)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (8273/62500)⟩, ⟨569, true, (123/800)⟩, ⟨156, true, (204247/1000000)⟩, ⟨478, true, (126531/1000000)⟩, ⟨468, true, (1909/8000)⟩, ⟨678, true, (79027/500000)⟩, ⟨568, true, (49099/125000)⟩, ⟨367, true, (171011/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [65, 4, 90, 93, 67, 85, 29], ⟨356, false, (619449/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 7, 91, 1, 98, 41, 90], ⟨236, true, (61731/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 73, 43, 34, 99, 42, 91], ⟨237, true, (101787/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [64, 81, 91, 36, 20, 45, 34], ⟨79, true, (194353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [65, 82, 92, 37, 90, 42, 5], ⟨679, true, (17961/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 44, 92, 40, 94, 88, 39], ⟨368, true, (637/6250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 34, 92, 93, 51, 20], ⟨246, true, (190729/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 35, 93, 94, 67, 37], ⟨146, false, (550717/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, false, (550717/1000000)⟩, ⟨246, true, (190729/1000000)⟩, ⟨368, true, (637/6250)⟩, ⟨679, true, (17961/125000)⟩, ⟨79, true, (194353/1000000)⟩, ⟨237, true, (101787/500000)⟩, ⟨236, true, (61731/500000)⟩, ⟨356, false, (619449/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 36, 94, 95, 96, 29, 57], ⟨567, true, (108477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 16, 90, 56, 9], ⟨57, true, (143691/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 58, 84, 85, 55, 3], ⟨247, true, (152353/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 59, 85, 86, 94, 45, 5], ⟨378, true, (50703/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [66, 31, 15, 87, 88, 84, 49], ⟨579, true, (30053/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [66, 83, 86, 16, 58, 25, 24], ⟨127, true, (194459/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [67, 84, 87, 17, 7, 38, 100], ⟨267, true, (56493/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 85, 88, 18, 54, 42, 43], ⟨167, true, (152851/1000000)⟩⟩]
def state29 : List Endpoint := [⟨167, true, (152851/1000000)⟩, ⟨267, true, (56493/500000)⟩, ⟨127, true, (194459/500000)⟩, ⟨579, true, (30053/250000)⟩, ⟨378, true, (50703/500000)⟩, ⟨247, true, (152353/1000000)⟩, ⟨57, true, (143691/1000000)⟩, ⟨567, true, (108477/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨167, true, (152851/1000000)⟩, ⟨267, true, (56493/500000)⟩, ⟨127, true, (194459/500000)⟩, ⟨579, true, (30053/250000)⟩, ⟨378, true, (50703/500000)⟩, ⟨247, true, (152353/1000000)⟩, ⟨57, true, (143691/1000000)⟩, ⟨567, true, (108477/1000000)⟩, ⟨146, false, (550717/1000000)⟩, ⟨368, true, (637/6250)⟩, ⟨679, true, (17961/125000)⟩, ⟨79, true, (194353/1000000)⟩, ⟨237, true, (101787/500000)⟩, ⟨236, true, (61731/500000)⟩, ⟨356, false, (619449/1000000)⟩, ⟨56, true, (8273/62500)⟩, ⟨156, true, (204247/1000000)⟩, ⟨478, true, (126531/1000000)⟩, ⟨468, true, (1909/8000)⟩, ⟨678, true, (79027/500000)⟩, ⟨367, true, (171011/1000000)⟩, ⟨15, true, (69437/500000)⟩, ⟨129, true, (207/625)⟩, ⟨14, true, (359391/1000000)⟩, ⟨379, true, (22647/200000)⟩, ⟨279, true, (2373/12500)⟩, ⟨256, true, (27069/200000)⟩, ⟨358, true, (20827/200000)⟩, ⟨149, true, (68641/500000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 31, 34, 38, 39, 45, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [69, 7], ⟨35, true, (708327/1000000)⟩⟩, ⟨.polynomial 59, [70, 8], ⟨58, true, (708327/1000000)⟩⟩, ⟨.polynomial 60, [3, 54], ⟨124, true, (178209/250000)⟩⟩, ⟨.polynomial 61, [76, 18, 29], ⟨25, true, (360713/1000000)⟩⟩, ⟨.polynomial 62, [76, 73, 24], ⟨37, true, (357011/1000000)⟩⟩, ⟨.polynomial 63, [75, 11, 61], ⟨45, true, (329691/1000000)⟩⟩, ⟨.polynomial 65, [77, 74, 24], ⟨48, true, (3397/8000)⟩⟩, ⟨.polynomial 66, [77, 18, 58], ⟨49, true, (380353/1000000)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (380353/1000000)⟩, ⟨48, true, (3397/8000)⟩, ⟨45, true, (329691/1000000)⟩, ⟨37, true, (357011/1000000)⟩, ⟨25, true, (360713/1000000)⟩, ⟨124, true, (178209/250000)⟩, ⟨58, true, (708327/1000000)⟩, ⟨35, true, (708327/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 67, [77, 76, 27], ⟨78, true, (172027/500000)⟩⟩, ⟨.polynomial 68, [21, 75, 68], ⟨235, true, (194787/500000)⟩⟩, ⟨.polynomial 69, [23, 75, 68], ⟨123, true, (154731/500000)⟩⟩, ⟨.polynomial 81, [16, 36, 62], ⟨249, true, (435193/1000000)⟩⟩, ⟨.polynomial 70, [38, 77, 28], ⟨125, true, (27037/62500)⟩⟩, ⟨.polynomial 72, [72, 37, 16], ⟨359, true, (326447/1000000)⟩⟩, ⟨.polynomial 73, [67, 66, 14], ⟨146, true, (338851/1000000)⟩⟩, ⟨.polynomial 74, [67, 66, 25], ⟨469, true, (41211/125000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (41211/125000)⟩, ⟨146, true, (338851/1000000)⟩, ⟨359, true, (326447/1000000)⟩, ⟨125, true, (27037/62500)⟩, ⟨249, true, (435193/1000000)⟩, ⟨123, true, (154731/500000)⟩, ⟨235, true, (194787/500000)⟩, ⟨78, true, (172027/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 75, [65, 19, 64], ⟨589, true, (76553/250000)⟩⟩, ⟨.polynomial 2, [11, 85, 88, 15, 60], ⟨56, true, (132723/1000000)⟩⟩, ⟨.polynomial 3, [15, 82, 6, 83, 53], ⟨246, true, (95529/500000)⟩⟩, ⟨.polynomial 4, [94, 46, 18, 86, 59], ⟨38, true, (53841/500000)⟩⟩, ⟨.polynomial 5, [9, 81, 87, 82, 61], ⟨138, true, (67099/500000)⟩⟩, ⟨.polynomial 7, [18, 73, 2, 74, 29], ⟨247, true, (152641/1000000)⟩⟩, ⟨.polynomial 82, [21, 29, 4, 81, 36], ⟨57, true, (143967/1000000)⟩⟩, ⟨.polynomial 9, [44, 6, 21, 73, 53], ⟨59, true, (66721/500000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (66721/500000)⟩, ⟨57, true, (143967/1000000)⟩, ⟨247, true, (152641/1000000)⟩, ⟨138, true, (67099/500000)⟩, ⟨38, true, (53841/500000)⟩, ⟨246, true, (95529/500000)⟩, ⟨56, true, (132723/1000000)⟩, ⟨589, true, (76553/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 83, [13, 52, 46, 86, 62], ⟨139, true, (132773/500000)⟩⟩, ⟨.polynomial 13, [22, 75, 47, 82, 61], ⟨149, true, (137863/1000000)⟩⟩, ⟨.polynomial 14, [6, 81, 24, 87, 69], ⟨358, true, (104337/1000000)⟩⟩, ⟨.polynomial 17, [92, 19, 91, 50, 49, 98, 74], ⟨169, true, (147151/1000000)⟩⟩, ⟨.polynomial 19, [86, 26, 37, 49, 7, 10, 73], ⟨168, true, (112183/1000000)⟩⟩, ⟨.polynomial 21, [52, 95, 82, 25, 99, 16, 68], ⟨17, true, (175463/1000000)⟩⟩, ⟨.polynomial 76, [101, 52, 14, 104, 22, 95, 68], ⟨69, true, (28159/250000)⟩⟩, ⟨.polynomial 24, [4, 104, 29, 44, 11, 57, 76], ⟨268, true, (32027/250000)⟩⟩]
def state33 : List Endpoint := [⟨268, true, (32027/250000)⟩, ⟨69, true, (28159/250000)⟩, ⟨17, true, (175463/1000000)⟩, ⟨168, true, (112183/1000000)⟩, ⟨169, true, (147151/1000000)⟩, ⟨358, true, (104337/1000000)⟩, ⟨149, true, (137863/1000000)⟩, ⟨139, true, (132773/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [92, 96, 82, 45, 18, 97, 65], ⟨256, true, (6809/50000)⟩⟩, ⟨.polynomial 77, [83, 45, 8, 99, 19, 35, 67], ⟨279, true, (97799/500000)⟩⟩, ⟨.polynomial 31, [31, 37, 8, 100, 56, 90, 71], ⟨157, true, (6403/40000)⟩⟩, ⟨.polynomial 78, [110, 84, 25, 26, 31, 39, 80], ⟨278, true, (102771/500000)⟩⟩, ⟨.polynomial 33, [33, 84, 10, 0, 58, 53, 73], ⟨178, true, (169017/1000000)⟩⟩, ⟨.polynomial 79, [36, 85, 10, 48, 17, 40, 79], ⟨379, true, (14277/125000)⟩⟩, ⟨.polynomial 80, [111, 7, 102], ⟨29, true, (74659/250000)⟩⟩, ⟨.polynomial 39, [109, 16, 95], ⟨45, true, (329967/1000000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (329967/1000000)⟩, ⟨29, true, (74659/250000)⟩, ⟨379, true, (14277/125000)⟩, ⟨178, true, (169017/1000000)⟩, ⟨278, true, (102771/500000)⟩, ⟨157, true, (6403/40000)⟩, ⟨279, true, (97799/500000)⟩, ⟨256, true, (6809/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨45, true, (329967/1000000)⟩, ⟨29, true, (74659/250000)⟩, ⟨379, true, (14277/125000)⟩, ⟨178, true, (169017/1000000)⟩, ⟨278, true, (102771/500000)⟩, ⟨157, true, (6403/40000)⟩, ⟨279, true, (97799/500000)⟩, ⟨256, true, (6809/50000)⟩, ⟨268, true, (32027/250000)⟩, ⟨69, true, (28159/250000)⟩, ⟨17, true, (175463/1000000)⟩, ⟨168, true, (112183/1000000)⟩, ⟨169, true, (147151/1000000)⟩, ⟨358, true, (104337/1000000)⟩, ⟨149, true, (137863/1000000)⟩, ⟨59, true, (66721/500000)⟩, ⟨57, true, (143967/1000000)⟩, ⟨247, true, (152641/1000000)⟩, ⟨138, true, (67099/500000)⟩, ⟨246, true, (95529/500000)⟩, ⟨56, true, (132723/1000000)⟩, ⟨589, true, (76553/250000)⟩, ⟨469, true, (41211/125000)⟩, ⟨146, true, (338851/1000000)⟩, ⟨235, true, (194787/500000)⟩, ⟨78, true, (172027/500000)⟩, ⟨49, true, (380353/1000000)⟩, ⟨48, true, (3397/8000)⟩, ⟨37, true, (357011/1000000)⟩, ⟨124, true, (178209/250000)⟩, ⟨58, true, (708327/1000000)⟩, ⟨35, true, (708327/1000000)⟩, ⟨167, true, (152851/1000000)⟩, ⟨579, true, (30053/250000)⟩, ⟨237, true, (101787/500000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 30, 31, 32, 33, 35, 37, 38, 39, 40, 43, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [76, 10, 59], ⟨14, true, (361463/1000000)⟩⟩, ⟨.polynomial 47, [18, 7, 58], ⟨249, true, (441239/1000000)⟩⟩, ⟨.polynomial 48, [74, 6, 57], ⟨258, true, (195771/500000)⟩⟩, ⟨.polynomial 50, [74, 11, 14], ⟨128, true, (333291/1000000)⟩⟩, ⟨.polynomial 51, [75, 74, 16], ⟨129, true, (333151/1000000)⟩⟩, ⟨.polynomial 52, [70, 7, 38], ⟨359, true, (81857/250000)⟩⟩, ⟨.polynomial 55, [5, 56], ⟨15, true, (5587/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 77, 16, 86, 38, 31, 1], ⟨356, true, (407709/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (407709/1000000)⟩, ⟨15, true, (5587/40000)⟩, ⟨359, true, (81857/250000)⟩, ⟨129, true, (333151/1000000)⟩, ⟨128, true, (333291/1000000)⟩, ⟨258, true, (195771/500000)⟩, ⟨249, true, (441239/1000000)⟩, ⟨14, true, (361463/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 78, 17, 87, 36, 42, 10], ⟨367, true, (21999/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [61, 79, 18, 88, 39, 6, 30], ⟨568, true, (12349/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [62, 80, 19, 89, 35, 14, 64], ⟨678, true, (161171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 3, 31, 89, 38, 78, 72], ⟨468, true, (62007/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [63, 77, 28, 40, 39, 79, 73], ⟨478, true, (64181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [48, 4, 88, 91, 6, 79, 18], ⟨156, true, (12809/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [49, 5, 89, 92, 29, 8, 47], ⟨569, true, (154571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 3, 89, 92, 15, 45], ⟨56, true, (132759/1000000)⟩⟩]
def state36 : List Endpoint := [⟨56, true, (132759/1000000)⟩, ⟨569, true, (154571/1000000)⟩, ⟨156, true, (12809/62500)⟩, ⟨478, true, (64181/500000)⟩, ⟨468, true, (62007/250000)⟩, ⟨678, true, (161171/1000000)⟩, ⟨568, true, (12349/31250)⟩, ⟨367, true, (21999/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [65, 4, 90, 93, 67, 85, 29], ⟨356, false, (619423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 7, 91, 1, 98, 41, 90], ⟨236, true, (124789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 73, 43, 34, 99, 42, 91], ⟨237, true, (42121/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [64, 81, 91, 36, 20, 45, 34], ⟨79, true, (49043/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [65, 82, 92, 37, 90, 42, 5], ⟨679, true, (144411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 44, 92, 40, 94, 88, 39], ⟨368, true, (20431/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 34, 92, 93, 51, 20], ⟨246, true, (3001/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 35, 93, 94, 67, 37], ⟨146, false, (27531/50000)⟩⟩]
def state37 : List Endpoint := [⟨146, false, (27531/50000)⟩, ⟨246, true, (3001/15625)⟩, ⟨368, true, (20431/200000)⟩, ⟨679, true, (144411/1000000)⟩, ⟨79, true, (49043/250000)⟩, ⟨237, true, (42121/200000)⟩, ⟨236, true, (124789/1000000)⟩, ⟨356, false, (619423/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 36, 94, 95, 96, 29, 57], ⟨567, true, (108691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 16, 90, 56, 9], ⟨57, true, (144223/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 58, 84, 85, 55, 3], ⟨247, true, (76419/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 59, 85, 86, 94, 45, 5], ⟨378, true, (1586/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [66, 31, 15, 87, 88, 84, 49], ⟨579, true, (120261/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [66, 83, 86, 16, 58, 25, 24], ⟨127, true, (6114/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [67, 84, 87, 17, 7, 38, 100], ⟨267, true, (113539/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 85, 88, 18, 54, 42, 43], ⟨167, true, (154271/1000000)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (154271/1000000)⟩, ⟨267, true, (113539/1000000)⟩, ⟨127, true, (6114/15625)⟩, ⟨579, true, (120261/1000000)⟩, ⟨378, true, (1586/15625)⟩, ⟨247, true, (76419/500000)⟩, ⟨57, true, (144223/1000000)⟩, ⟨567, true, (108691/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨167, true, (154271/1000000)⟩, ⟨267, true, (113539/1000000)⟩, ⟨127, true, (6114/15625)⟩, ⟨579, true, (120261/1000000)⟩, ⟨378, true, (1586/15625)⟩, ⟨247, true, (76419/500000)⟩, ⟨57, true, (144223/1000000)⟩, ⟨567, true, (108691/1000000)⟩, ⟨146, false, (27531/50000)⟩, ⟨368, true, (20431/200000)⟩, ⟨679, true, (144411/1000000)⟩, ⟨79, true, (49043/250000)⟩, ⟨237, true, (42121/200000)⟩, ⟨236, true, (124789/1000000)⟩, ⟨356, false, (619423/1000000)⟩, ⟨56, true, (132759/1000000)⟩, ⟨156, true, (12809/62500)⟩, ⟨478, true, (64181/500000)⟩, ⟨468, true, (62007/250000)⟩, ⟨678, true, (161171/1000000)⟩, ⟨367, true, (21999/125000)⟩, ⟨15, true, (5587/40000)⟩, ⟨129, true, (333151/1000000)⟩, ⟨14, true, (361463/1000000)⟩, ⟨379, true, (14277/125000)⟩, ⟨279, true, (97799/500000)⟩, ⟨256, true, (6809/50000)⟩, ⟨358, true, (104337/1000000)⟩, ⟨149, true, (137863/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 31, 34, 38, 39, 45, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 58, [69, 7], ⟨35, true, (708541/1000000)⟩⟩, ⟨.polynomial 59, [70, 8], ⟨58, true, (708541/1000000)⟩⟩, ⟨.polynomial 60, [3, 54], ⟨124, true, (713389/1000000)⟩⟩, ⟨.polynomial 61, [76, 18, 29], ⟨25, true, (361939/1000000)⟩⟩, ⟨.polynomial 62, [76, 73, 24], ⟨37, true, (45249/125000)⟩⟩, ⟨.polynomial 63, [75, 11, 61], ⟨45, true, (330223/1000000)⟩⟩, ⟨.polynomial 65, [77, 74, 24], ⟨48, true, (108507/250000)⟩⟩, ⟨.polynomial 66, [77, 18, 58], ⟨49, true, (95543/250000)⟩⟩]
def state39 : List Endpoint := [⟨49, true, (95543/250000)⟩, ⟨48, true, (108507/250000)⟩, ⟨45, true, (330223/1000000)⟩, ⟨37, true, (45249/125000)⟩, ⟨25, true, (361939/1000000)⟩, ⟨124, true, (713389/1000000)⟩, ⟨58, true, (708541/1000000)⟩, ⟨35, true, (708541/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [77, 76, 27], ⟨78, true, (347171/1000000)⟩⟩, ⟨.polynomial 68, [21, 75, 68], ⟨235, true, (79321/200000)⟩⟩, ⟨.polynomial 69, [23, 75, 68], ⟨123, true, (310789/1000000)⟩⟩, ⟨.polynomial 81, [16, 36, 62], ⟨249, true, (110359/250000)⟩⟩, ⟨.polynomial 70, [38, 77, 28], ⟨125, true, (108531/250000)⟩⟩, ⟨.polynomial 72, [72, 37, 16], ⟨359, true, (327477/1000000)⟩⟩, ⟨.polynomial 73, [67, 66, 14], ⟨146, true, (340271/1000000)⟩⟩, ⟨.polynomial 74, [67, 66, 25], ⟨469, true, (330411/1000000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (330411/1000000)⟩, ⟨146, true, (340271/1000000)⟩, ⟨359, true, (327477/1000000)⟩, ⟨125, true, (108531/250000)⟩, ⟨249, true, (110359/250000)⟩, ⟨123, true, (310789/1000000)⟩, ⟨235, true, (79321/200000)⟩, ⟨78, true, (347171/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 75, [65, 19, 64], ⟨589, true, (306261/1000000)⟩⟩, ⟨.polynomial 2, [11, 85, 88, 15, 60], ⟨56, true, (132819/1000000)⟩⟩, ⟨.polynomial 3, [15, 82, 6, 83, 53], ⟨246, true, (192189/1000000)⟩⟩, ⟨.polynomial 4, [94, 46, 18, 86, 59], ⟨38, true, (107737/1000000)⟩⟩, ⟨.polynomial 5, [9, 81, 87, 82, 61], ⟨138, true, (67201/500000)⟩⟩, ⟨.polynomial 7, [18, 73, 2, 74, 29], ⟨247, true, (19119/125000)⟩⟩, ⟨.polynomial 82, [21, 29, 4, 81, 36], ⟨57, true, (14427/100000)⟩⟩, ⟨.polynomial 9, [44, 6, 21, 73, 53], ⟨59, true, (133777/1000000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (133777/1000000)⟩, ⟨57, true, (14427/100000)⟩, ⟨247, true, (19119/125000)⟩, ⟨138, true, (67201/500000)⟩, ⟨38, true, (107737/1000000)⟩, ⟨246, true, (192189/1000000)⟩, ⟨56, true, (132819/1000000)⟩, ⟨589, true, (306261/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 83, [13, 52, 46, 86, 62], ⟨139, true, (267241/1000000)⟩⟩, ⟨.polynomial 13, [22, 75, 47, 82, 61], ⟨149, true, (138261/1000000)⟩⟩, ⟨.polynomial 14, [6, 81, 24, 87, 69], ⟨358, true, (104371/1000000)⟩⟩, ⟨.polynomial 17, [92, 19, 91, 50, 49, 98, 74], ⟨169, true, (73977/500000)⟩⟩, ⟨.polynomial 19, [86, 26, 37, 49, 7, 10, 73], ⟨168, true, (112383/1000000)⟩⟩, ⟨.polynomial 21, [52, 95, 82, 25, 99, 16, 68], ⟨17, true, (88099/500000)⟩⟩, ⟨.polynomial 76, [101, 52, 14, 104, 22, 95, 68], ⟨69, true, (56561/500000)⟩⟩, ⟨.polynomial 24, [4, 104, 29, 44, 11, 57, 76], ⟨268, true, (32333/250000)⟩⟩]
def state42 : List Endpoint := [⟨268, true, (32333/250000)⟩, ⟨69, true, (56561/500000)⟩, ⟨17, true, (88099/500000)⟩, ⟨168, true, (112383/1000000)⟩, ⟨169, true, (73977/500000)⟩, ⟨358, true, (104371/1000000)⟩, ⟨149, true, (138261/1000000)⟩, ⟨139, true, (267241/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 25, [92, 96, 82, 45, 18, 97, 65], ⟨256, true, (68249/500000)⟩⟩, ⟨.polynomial 77, [83, 45, 8, 99, 19, 35, 67], ⟨279, true, (4947/25000)⟩⟩, ⟨.polynomial 31, [31, 37, 8, 100, 56, 90, 71], ⟨157, true, (160471/1000000)⟩⟩, ⟨.polynomial 78, [110, 84, 25, 26, 31, 39, 80], ⟨278, true, (52479/250000)⟩⟩, ⟨.polynomial 33, [33, 84, 10, 0, 58, 53, 73], ⟨178, true, (170991/1000000)⟩⟩, ⟨.polynomial 79, [36, 85, 10, 48, 17, 40, 79], ⟨379, true, (114479/1000000)⟩⟩, ⟨.polynomial 80, [111, 7, 102], ⟨29, true, (149561/500000)⟩⟩, ⟨.polynomial 39, [109, 16, 95], ⟨45, true, (33027/100000)⟩⟩]
def state43 : List Endpoint := [⟨45, true, (33027/100000)⟩, ⟨29, true, (149561/500000)⟩, ⟨379, true, (114479/1000000)⟩, ⟨178, true, (170991/1000000)⟩, ⟨278, true, (52479/250000)⟩, ⟨157, true, (160471/1000000)⟩, ⟨279, true, (4947/25000)⟩, ⟨256, true, (68249/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨45, true, (33027/100000)⟩, ⟨29, true, (149561/500000)⟩, ⟨379, true, (114479/1000000)⟩, ⟨178, true, (170991/1000000)⟩, ⟨278, true, (52479/250000)⟩, ⟨157, true, (160471/1000000)⟩, ⟨279, true, (4947/25000)⟩, ⟨256, true, (68249/500000)⟩, ⟨268, true, (32333/250000)⟩, ⟨69, true, (56561/500000)⟩, ⟨17, true, (88099/500000)⟩, ⟨168, true, (112383/1000000)⟩, ⟨169, true, (73977/500000)⟩, ⟨358, true, (104371/1000000)⟩, ⟨149, true, (138261/1000000)⟩, ⟨59, true, (133777/1000000)⟩, ⟨57, true, (14427/100000)⟩, ⟨247, true, (19119/125000)⟩, ⟨138, true, (67201/500000)⟩, ⟨246, true, (192189/1000000)⟩, ⟨56, true, (132819/1000000)⟩, ⟨589, true, (306261/1000000)⟩, ⟨469, true, (330411/1000000)⟩, ⟨146, true, (340271/1000000)⟩, ⟨235, true, (79321/200000)⟩, ⟨78, true, (347171/1000000)⟩, ⟨49, true, (95543/250000)⟩, ⟨48, true, (108507/250000)⟩, ⟨37, true, (45249/125000)⟩, ⟨124, true, (713389/1000000)⟩, ⟨58, true, (708541/1000000)⟩, ⟨35, true, (708541/1000000)⟩, ⟨167, true, (154271/1000000)⟩, ⟨579, true, (120261/1000000)⟩, ⟨237, true, (42121/200000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 30, 31, 32, 33, 35, 37, 38, 39, 40, 43, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [76, 10, 59], ⟨14, true, (181099/500000)⟩⟩, ⟨.polynomial 47, [18, 7, 58], ⟨249, true, (55479/125000)⟩⟩, ⟨.polynomial 48, [74, 6, 57], ⟨258, true, (98979/250000)⟩⟩, ⟨.polynomial 50, [74, 11, 14], ⟨128, true, (66943/200000)⟩⟩, ⟨.polynomial 51, [75, 74, 16], ⟨129, true, (166977/500000)⟩⟩, ⟨.polynomial 52, [70, 7, 38], ⟨359, true, (16387/50000)⟩⟩, ⟨.polynomial 55, [5, 56], ⟨15, true, (139959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 77, 16, 86, 38, 31, 1], ⟨356, true, (409499/1000000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (409499/1000000)⟩, ⟨15, true, (139959/1000000)⟩, ⟨359, true, (16387/50000)⟩, ⟨129, true, (166977/500000)⟩, ⟨128, true, (66943/200000)⟩, ⟨258, true, (98979/250000)⟩, ⟨249, true, (55479/125000)⟩, ⟨14, true, (181099/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 78, 17, 87, 36, 42, 10], ⟨367, true, (22327/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [61, 79, 18, 88, 39, 6, 30], ⟨568, true, (396251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [62, 80, 19, 89, 35, 14, 64], ⟨678, true, (162759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 3, 31, 89, 38, 78, 72], ⟨468, true, (253123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [63, 77, 28, 40, 39, 79, 73], ⟨478, true, (25873/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [48, 4, 88, 91, 6, 79, 18], ⟨156, true, (205203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [49, 5, 89, 92, 29, 8, 47], ⟨569, true, (30959/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 3, 89, 92, 15, 45], ⟨56, true, (5313/40000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (5313/40000)⟩, ⟨569, true, (30959/200000)⟩, ⟨156, true, (205203/1000000)⟩, ⟨478, true, (25873/200000)⟩, ⟨468, true, (253123/1000000)⟩, ⟨678, true, (162759/1000000)⟩, ⟨568, true, (396251/1000000)⟩, ⟨367, true, (22327/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [65, 4, 90, 93, 67, 85, 29], ⟨356, false, (619419/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 7, 91, 1, 98, 41, 90], ⟨236, true, (125543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 73, 43, 34, 99, 42, 91], ⟨237, true, (53621/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [64, 81, 91, 36, 20, 45, 34], ⟨79, true, (49189/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [65, 82, 92, 37, 90, 42, 5], ⟨679, true, (4519/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 44, 92, 40, 94, 88, 39], ⟨368, true, (20451/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 34, 92, 93, 51, 20], ⟨246, true, (48147/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 35, 93, 94, 67, 37], ⟨146, false, (275277/500000)⟩⟩]
def state46 : List Endpoint := [⟨146, false, (275277/500000)⟩, ⟨246, true, (48147/250000)⟩, ⟨368, true, (20451/200000)⟩, ⟨679, true, (4519/31250)⟩, ⟨79, true, (49189/250000)⟩, ⟨237, true, (53621/250000)⟩, ⟨236, true, (125543/1000000)⟩, ⟨356, false, (619419/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 36, 94, 95, 96, 29, 57], ⟨567, true, (21753/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 16, 90, 56, 9], ⟨57, true, (36089/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 58, 84, 85, 55, 3], ⟨247, true, (76519/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 59, 85, 86, 94, 45, 5], ⟨378, true, (101557/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [66, 31, 15, 87, 88, 84, 49], ⟨579, true, (30067/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [66, 83, 86, 16, 58, 25, 24], ⟨127, true, (98039/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [67, 84, 87, 17, 7, 38, 100], ⟨267, true, (113807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 85, 88, 18, 54, 42, 43], ⟨167, true, (38711/250000)⟩⟩]
def state47 : List Endpoint := [⟨167, true, (38711/250000)⟩, ⟨267, true, (113807/1000000)⟩, ⟨127, true, (98039/250000)⟩, ⟨579, true, (30067/250000)⟩, ⟨378, true, (101557/1000000)⟩, ⟨247, true, (76519/500000)⟩, ⟨57, true, (36089/250000)⟩, ⟨567, true, (21753/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨167, true, (38711/250000)⟩, ⟨267, true, (113807/1000000)⟩, ⟨127, true, (98039/250000)⟩, ⟨579, true, (30067/250000)⟩, ⟨378, true, (101557/1000000)⟩, ⟨247, true, (76519/500000)⟩, ⟨57, true, (36089/250000)⟩, ⟨567, true, (21753/200000)⟩, ⟨146, false, (275277/500000)⟩, ⟨368, true, (20451/200000)⟩, ⟨679, true, (4519/31250)⟩, ⟨79, true, (49189/250000)⟩, ⟨237, true, (53621/250000)⟩, ⟨236, true, (125543/1000000)⟩, ⟨356, false, (619419/1000000)⟩, ⟨56, true, (5313/40000)⟩, ⟨156, true, (205203/1000000)⟩, ⟨478, true, (25873/200000)⟩, ⟨468, true, (253123/1000000)⟩, ⟨678, true, (162759/1000000)⟩, ⟨367, true, (22327/125000)⟩, ⟨15, true, (139959/1000000)⟩, ⟨129, true, (166977/500000)⟩, ⟨14, true, (181099/500000)⟩, ⟨379, true, (114479/1000000)⟩, ⟨279, true, (4947/25000)⟩, ⟨256, true, (68249/500000)⟩, ⟨358, true, (104371/1000000)⟩, ⟨149, true, (138261/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 31, 34, 38, 39, 45, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 58, [69, 7], ⟨35, true, (141723/200000)⟩⟩, ⟨.polynomial 59, [70, 8], ⟨58, true, (141723/200000)⟩⟩, ⟨.polynomial 60, [3, 54], ⟨124, true, (713657/1000000)⟩⟩, ⟨.polynomial 61, [76, 18, 29], ⟨25, true, (362323/1000000)⟩⟩, ⟨.polynomial 62, [76, 73, 24], ⟨37, true, (45577/125000)⟩⟩, ⟨.polynomial 63, [75, 11, 61], ⟨45, true, (82589/250000)⟩⟩, ⟨.polynomial 65, [77, 74, 24], ⟨48, true, (439123/1000000)⟩⟩, ⟨.polynomial 66, [77, 18, 58], ⟨49, true, (95689/250000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (95689/250000)⟩, ⟨48, true, (439123/1000000)⟩, ⟨45, true, (82589/250000)⟩, ⟨37, true, (45577/125000)⟩, ⟨25, true, (362323/1000000)⟩, ⟨124, true, (713657/1000000)⟩, ⟨58, true, (141723/200000)⟩, ⟨35, true, (141723/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [77, 76, 27], ⟨78, true, (348759/1000000)⟩⟩, ⟨.polynomial 68, [21, 75, 68], ⟨235, true, (100121/250000)⟩⟩, ⟨.polynomial 69, [23, 75, 68], ⟨123, true, (311543/1000000)⟩⟩, ⟨.polynomial 81, [16, 36, 62], ⟨249, true, (221959/500000)⟩⟩, ⟨.polynomial 70, [38, 77, 28], ⟨125, true, (434701/1000000)⟩⟩, ⟨.polynomial 72, [72, 37, 16], ⟨359, true, (327747/1000000)⟩⟩, ⟨.polynomial 73, [67, 66, 14], ⟨146, true, (85211/250000)⟩⟩, ⟨.polynomial 74, [67, 66, 25], ⟨469, true, (20663/62500)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (20663/62500)⟩, ⟨146, true, (85211/250000)⟩, ⟨359, true, (327747/1000000)⟩, ⟨125, true, (434701/1000000)⟩, ⟨249, true, (221959/500000)⟩, ⟨123, true, (311543/1000000)⟩, ⟨235, true, (100121/250000)⟩, ⟨78, true, (348759/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 75, [65, 19, 64], ⟨589, true, (76567/250000)⟩⟩, ⟨.polynomial 2, [11, 85, 88, 15, 60], ⟨56, true, (26569/200000)⟩⟩, ⟨.polynomial 3, [15, 82, 6, 83, 53], ⟨246, true, (192647/1000000)⟩⟩, ⟨.polynomial 4, [94, 46, 18, 86, 59], ⟨38, true, (107751/1000000)⟩⟩, ⟨.polynomial 5, [9, 81, 87, 82, 61], ⟨138, true, (134519/1000000)⟩⟩, ⟨.polynomial 7, [18, 73, 2, 74, 29], ⟨247, true, (153093/1000000)⟩⟩, ⟨.polynomial 82, [21, 29, 4, 81, 36], ⟨57, true, (36093/250000)⟩⟩, ⟨.polynomial 9, [44, 6, 21, 73, 53], ⟨59, true, (133893/1000000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (133893/1000000)⟩, ⟨57, true, (36093/250000)⟩, ⟨247, true, (153093/1000000)⟩, ⟨138, true, (134519/1000000)⟩, ⟨38, true, (107751/1000000)⟩, ⟨246, true, (192647/1000000)⟩, ⟨56, true, (26569/200000)⟩, ⟨589, true, (76567/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 83, [13, 52, 46, 86, 62], ⟨139, true, (26803/100000)⟩⟩, ⟨.polynomial 13, [22, 75, 47, 82, 61], ⟨149, true, (138429/1000000)⟩⟩, ⟨.polynomial 14, [6, 81, 24, 87, 69], ⟨358, true, (52191/500000)⟩⟩, ⟨.polynomial 17, [92, 19, 91, 50, 49, 98, 74], ⟨169, true, (74123/500000)⟩⟩, ⟨.polynomial 19, [86, 26, 37, 49, 7, 10, 73], ⟨168, true, (56231/500000)⟩⟩, ⟨.polynomial 21, [52, 95, 82, 25, 99, 16, 68], ⟨17, true, (22057/125000)⟩⟩, ⟨.polynomial 76, [101, 52, 14, 104, 22, 95, 68], ⟨69, true, (113293/1000000)⟩⟩, ⟨.polynomial 24, [4, 104, 29, 44, 11, 57, 76], ⟨268, true, (64999/500000)⟩⟩]
def state51 : List Endpoint := [⟨268, true, (64999/500000)⟩, ⟨69, true, (113293/1000000)⟩, ⟨17, true, (22057/125000)⟩, ⟨168, true, (56231/500000)⟩, ⟨169, true, (74123/500000)⟩, ⟨358, true, (52191/500000)⟩, ⟨149, true, (138429/1000000)⟩, ⟨139, true, (26803/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 25, [92, 96, 82, 45, 18, 97, 65], ⟨256, true, (34159/250000)⟩⟩, ⟨.polynomial 77, [83, 45, 8, 99, 19, 35, 67], ⟨279, true, (198823/1000000)⟩⟩, ⟨.polynomial 31, [31, 37, 8, 100, 56, 90, 71], ⟨157, true, (160629/1000000)⟩⟩, ⟨.polynomial 78, [110, 84, 25, 26, 31, 39, 80], ⟨278, true, (6633/31250)⟩⟩, ⟨.polynomial 33, [33, 84, 10, 0, 58, 53, 73], ⟨178, true, (172009/1000000)⟩⟩, ⟨.polynomial 79, [36, 85, 10, 48, 17, 40, 79], ⟨379, true, (114563/1000000)⟩⟩, ⟨.polynomial 80, [111, 7, 102], ⟨29, true, (299293/1000000)⟩⟩, ⟨.polynomial 39, [109, 16, 95], ⟨45, true, (82593/250000)⟩⟩]
def state52 : List Endpoint := [⟨45, true, (82593/250000)⟩, ⟨29, true, (299293/1000000)⟩, ⟨379, true, (114563/1000000)⟩, ⟨178, true, (172009/1000000)⟩, ⟨278, true, (6633/31250)⟩, ⟨157, true, (160629/1000000)⟩, ⟨279, true, (198823/1000000)⟩, ⟨256, true, (34159/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨45, true, (82593/250000)⟩, ⟨29, true, (299293/1000000)⟩, ⟨379, true, (114563/1000000)⟩, ⟨178, true, (172009/1000000)⟩, ⟨278, true, (6633/31250)⟩, ⟨157, true, (160629/1000000)⟩, ⟨279, true, (198823/1000000)⟩, ⟨256, true, (34159/250000)⟩, ⟨268, true, (64999/500000)⟩, ⟨69, true, (113293/1000000)⟩, ⟨17, true, (22057/125000)⟩, ⟨168, true, (56231/500000)⟩, ⟨169, true, (74123/500000)⟩, ⟨358, true, (52191/500000)⟩, ⟨149, true, (138429/1000000)⟩, ⟨59, true, (133893/1000000)⟩, ⟨57, true, (36093/250000)⟩, ⟨247, true, (153093/1000000)⟩, ⟨138, true, (134519/1000000)⟩, ⟨246, true, (192647/1000000)⟩, ⟨56, true, (26569/200000)⟩, ⟨589, true, (76567/250000)⟩, ⟨469, true, (20663/62500)⟩, ⟨146, true, (85211/250000)⟩, ⟨235, true, (100121/250000)⟩, ⟨78, true, (348759/1000000)⟩, ⟨49, true, (95689/250000)⟩, ⟨48, true, (439123/1000000)⟩, ⟨37, true, (45577/125000)⟩, ⟨124, true, (713657/1000000)⟩, ⟨58, true, (141723/200000)⟩, ⟨35, true, (141723/200000)⟩, ⟨167, true, (38711/250000)⟩, ⟨579, true, (30067/250000)⟩, ⟨237, true, (53621/250000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨148, false, (363671/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 30, 31, 32, 33, 35, 37, 38, 39, 40, 43, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [75, 10, 59], ⟨14, true, (45307/125000)⟩⟩, ⟨.polynomial 47, [18, 7, 58], ⟨249, true, (111229/250000)⟩⟩, ⟨.polynomial 48, [73, 6, 57], ⟨258, true, (24891/62500)⟩⟩, ⟨.polynomial 50, [73, 11, 14], ⟨128, true, (16773/50000)⟩⟩, ⟨.polynomial 51, [74, 73, 16], ⟨129, true, (167123/500000)⟩⟩, ⟨.polynomial 52, [69, 7, 38], ⟨359, true, (327831/1000000)⟩⟩, ⟨.polynomial 55, [5, 56], ⟨15, true, (140059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 76, 16, 85, 38, 31, 1], ⟨356, true, (410421/1000000)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (410421/1000000)⟩, ⟨15, true, (140059/1000000)⟩, ⟨359, true, (327831/1000000)⟩, ⟨129, true, (167123/500000)⟩, ⟨128, true, (16773/50000)⟩, ⟨258, true, (24891/62500)⟩, ⟨249, true, (111229/250000)⟩, ⟨14, true, (45307/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 77, 17, 86, 36, 42, 10], ⟨367, true, (22499/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [61, 78, 18, 87, 39, 6, 30], ⟨568, true, (396799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [62, 79, 19, 88, 35, 14, 64], ⟨678, true, (81789/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 3, 31, 88, 38, 77, 72], ⟨468, true, (127941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [63, 76, 28, 40, 39, 78, 73], ⟨478, true, (32477/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [48, 4, 87, 90, 6, 78, 18], ⟨156, true, (205297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [49, 5, 88, 91, 29, 8, 47], ⟨569, true, (38719/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 3, 88, 91, 15, 45], ⟨56, true, (132847/1000000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (132847/1000000)⟩, ⟨569, true, (38719/250000)⟩, ⟨156, true, (205297/1000000)⟩, ⟨478, true, (32477/250000)⟩, ⟨468, true, (127941/500000)⟩, ⟨678, true, (81789/500000)⟩, ⟨568, true, (396799/1000000)⟩, ⟨367, true, (22499/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [65, 4, 89, 92, 67, 84, 29], ⟨356, false, (309709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 7, 90, 1, 97, 41, 89], ⟨236, true, (62979/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 73, 43, 34, 98, 42, 90], ⟨237, true, (216599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [64, 81, 90, 36, 20, 45, 34], ⟨79, true, (24619/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [65, 82, 91, 37, 89, 42, 5], ⟨679, true, (144673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 44, 91, 40, 93, 87, 39], ⟨368, true, (102303/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 34, 91, 92, 51, 20], ⟨246, true, (192813/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 35, 92, 93, 67, 37], ⟨146, false, (275263/500000)⟩⟩]
def state55 : List Endpoint := [⟨146, false, (275263/500000)⟩, ⟨246, true, (192813/1000000)⟩, ⟨368, true, (102303/1000000)⟩, ⟨679, true, (144673/1000000)⟩, ⟨79, true, (24619/125000)⟩, ⟨237, true, (216599/1000000)⟩, ⟨236, true, (62979/500000)⟩, ⟨356, false, (309709/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 36, 93, 94, 95, 29, 57], ⟨567, true, (108793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 16, 89, 56, 9], ⟨57, true, (28881/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 58, 84, 85, 55, 3], ⟨247, true, (153129/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 59, 85, 86, 93, 45, 5], ⟨378, true, (20317/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [66, 31, 15, 87, 88, 84, 49], ⟨579, true, (120269/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [66, 83, 86, 16, 58, 25, 24], ⟨127, true, (196257/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [67, 84, 87, 17, 7, 38, 99], ⟨267, true, (113943/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 85, 88, 18, 54, 42, 43], ⟨167, true, (38769/250000)⟩⟩]
def state56 : List Endpoint := [⟨167, true, (38769/250000)⟩, ⟨267, true, (113943/1000000)⟩, ⟨127, true, (196257/500000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨378, true, (20317/200000)⟩, ⟨247, true, (153129/1000000)⟩, ⟨57, true, (28881/200000)⟩, ⟨567, true, (108793/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨167, true, (38769/250000)⟩, ⟨267, true, (113943/1000000)⟩, ⟨127, true, (196257/500000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨378, true, (20317/200000)⟩, ⟨247, true, (153129/1000000)⟩, ⟨57, true, (28881/200000)⟩, ⟨567, true, (108793/1000000)⟩, ⟨146, false, (275263/500000)⟩, ⟨368, true, (102303/1000000)⟩, ⟨679, true, (144673/1000000)⟩, ⟨79, true, (24619/125000)⟩, ⟨237, true, (216599/1000000)⟩, ⟨236, true, (62979/500000)⟩, ⟨356, false, (309709/500000)⟩, ⟨56, true, (132847/1000000)⟩, ⟨156, true, (205297/1000000)⟩, ⟨468, true, (127941/500000)⟩, ⟨678, true, (81789/500000)⟩, ⟨367, true, (22499/125000)⟩, ⟨15, true, (140059/1000000)⟩, ⟨129, true, (167123/500000)⟩, ⟨14, true, (45307/125000)⟩, ⟨379, true, (114563/1000000)⟩, ⟨279, true, (198823/1000000)⟩, ⟨256, true, (34159/250000)⟩, ⟨358, true, (52191/500000)⟩, ⟨149, true, (138429/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 25, 27, 31, 34, 38, 39, 45, 46, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [66, 7], ⟨35, true, (708643/1000000)⟩⟩, ⟨.polynomial 59, [67, 8], ⟨58, true, (708643/1000000)⟩⟩, ⟨.polynomial 60, [3, 52], ⟨124, true, (713793/1000000)⟩⟩, ⟨.polynomial 61, [73, 18, 28], ⟨25, true, (362483/1000000)⟩⟩, ⟨.polynomial 62, [73, 70, 23], ⟨37, true, (45749/125000)⟩⟩, ⟨.polynomial 63, [72, 11, 59], ⟨45, true, (66081/200000)⟩⟩, ⟨.polynomial 65, [74, 71, 23], ⟨48, true, (220941/500000)⟩⟩, ⟨.polynomial 66, [74, 18, 56], ⟨49, true, (47869/125000)⟩⟩]
def state57 : List Endpoint := [⟨49, true, (47869/125000)⟩, ⟨48, true, (220941/500000)⟩, ⟨45, true, (66081/200000)⟩, ⟨37, true, (45749/125000)⟩, ⟨25, true, (362483/1000000)⟩, ⟨124, true, (713793/1000000)⟩, ⟨58, true, (708643/1000000)⟩, ⟨35, true, (708643/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 67, [74, 73, 26], ⟨78, true, (174789/500000)⟩⟩, ⟨.polynomial 68, [21, 72, 65], ⟨235, true, (402599/1000000)⟩⟩, ⟨.polynomial 69, [23, 72, 65], ⟨123, true, (155979/500000)⟩⟩, ⟨.polynomial 84, [16, 74, 65], ⟨245, true, (339129/1000000)⟩⟩, ⟨.polynomial 81, [17, 36, 61], ⟨249, true, (55619/125000)⟩⟩, ⟨.polynomial 70, [38, 75, 29], ⟨125, true, (434933/1000000)⟩⟩, ⟨.polynomial 72, [70, 37, 17], ⟨359, true, (40979/125000)⟩⟩, ⟨.polynomial 73, [66, 65, 15], ⟨146, true, (85269/250000)⟩⟩]
def state58 : List Endpoint := [⟨146, true, (85269/250000)⟩, ⟨359, true, (40979/125000)⟩, ⟨125, true, (434933/1000000)⟩, ⟨249, true, (55619/125000)⟩, ⟨245, true, (339129/1000000)⟩, ⟨123, true, (155979/500000)⟩, ⟨235, true, (402599/1000000)⟩, ⟨78, true, (174789/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 74, [66, 65, 26], ⟨469, true, (330673/1000000)⟩⟩, ⟨.polynomial 75, [64, 20, 63], ⟨589, true, (306269/1000000)⟩⟩, ⟨.polynomial 2, [12, 83, 86, 16, 59], ⟨56, true, (26571/200000)⟩⟩, ⟨.polynomial 3, [16, 80, 6, 81, 52], ⟨246, true, (192841/1000000)⟩⟩, ⟨.polynomial 4, [92, 46, 19, 84, 58], ⟨38, true, (26939/250000)⟩⟩, ⟨.polynomial 5, [10, 79, 85, 80, 60], ⟨138, true, (134583/1000000)⟩⟩, ⟨.polynomial 85, [10, 49, 19, 74, 57], ⟨145, true, (70143/500000)⟩⟩, ⟨.polynomial 7, [20, 73, 3, 74, 31], ⟨247, true, (153157/1000000)⟩⟩]
def state59 : List Endpoint := [⟨247, true, (153157/1000000)⟩, ⟨145, true, (70143/500000)⟩, ⟨138, true, (134583/1000000)⟩, ⟨38, true, (26939/250000)⟩, ⟨246, true, (192841/1000000)⟩, ⟨56, true, (26571/200000)⟩, ⟨589, true, (306269/1000000)⟩, ⟨469, true, (330673/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [23, 31, 5, 80, 38], ⟨57, true, (144411/1000000)⟩⟩, ⟨.polynomial 9, [45, 7, 23, 73, 54], ⟨59, true, (26787/200000)⟩⟩, ⟨.polynomial 83, [15, 53, 47, 85, 62], ⟨139, true, (67087/250000)⟩⟩, ⟨.polynomial 13, [24, 75, 48, 4, 61], ⟨149, true, (2164/15625)⟩⟩, ⟨.polynomial 14, [7, 81, 26, 86, 69], ⟨358, true, (104387/1000000)⟩⟩, ⟨.polynomial 17, [91, 21, 90, 51, 50, 97, 74], ⟨169, true, (37087/250000)⟩⟩, ⟨.polynomial 19, [85, 28, 39, 50, 8, 11, 73], ⟨168, true, (22499/200000)⟩⟩, ⟨.polynomial 21, [53, 94, 82, 27, 98, 17, 68], ⟨17, true, (35311/200000)⟩⟩]
def state60 : List Endpoint := [⟨17, true, (35311/200000)⟩, ⟨168, true, (22499/200000)⟩, ⟨169, true, (37087/250000)⟩, ⟨358, true, (104387/1000000)⟩, ⟨149, true, (2164/15625)⟩, ⟨139, true, (67087/250000)⟩, ⟨59, true, (26787/200000)⟩, ⟨57, true, (144411/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 76, [100, 53, 15, 103, 24, 94, 68], ⟨69, true, (113353/1000000)⟩⟩, ⟨.polynomial 24, [4, 103, 31, 46, 12, 58, 76], ⟨268, true, (65179/500000)⟩⟩, ⟨.polynomial 25, [91, 95, 82, 47, 19, 96, 65], ⟨256, true, (136703/1000000)⟩⟩, ⟨.polynomial 77, [83, 47, 8, 98, 20, 37, 67], ⟨279, true, (39851/200000)⟩⟩, ⟨.polynomial 31, [33, 39, 8, 99, 57, 90, 71], ⟨157, true, (40173/250000)⟩⟩, ⟨.polynomial 78, [109, 84, 27, 28, 33, 41, 80], ⟨278, true, (21351/100000)⟩⟩, ⟨.polynomial 79, [37, 84, 9, 49, 17, 41, 78], ⟨379, true, (114591/1000000)⟩⟩, ⟨.polynomial 80, [109, 6, 100], ⟨29, true, (299353/1000000)⟩⟩]
def state61 : List Endpoint := [⟨29, true, (299353/1000000)⟩, ⟨379, true, (114591/1000000)⟩, ⟨278, true, (21351/100000)⟩, ⟨157, true, (40173/250000)⟩, ⟨279, true, (39851/200000)⟩, ⟨256, true, (136703/1000000)⟩, ⟨268, true, (65179/500000)⟩, ⟨69, true, (113353/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨29, true, (299353/1000000)⟩, ⟨379, true, (114591/1000000)⟩, ⟨278, true, (21351/100000)⟩, ⟨157, true, (40173/250000)⟩, ⟨279, true, (39851/200000)⟩, ⟨256, true, (136703/1000000)⟩, ⟨268, true, (65179/500000)⟩, ⟨69, true, (113353/1000000)⟩, ⟨17, true, (35311/200000)⟩, ⟨168, true, (22499/200000)⟩, ⟨169, true, (37087/250000)⟩, ⟨358, true, (104387/1000000)⟩, ⟨149, true, (2164/15625)⟩, ⟨59, true, (26787/200000)⟩, ⟨57, true, (144411/1000000)⟩, ⟨247, true, (153157/1000000)⟩, ⟨138, true, (134583/1000000)⟩, ⟨246, true, (192841/1000000)⟩, ⟨56, true, (26571/200000)⟩, ⟨589, true, (306269/1000000)⟩, ⟨469, true, (330673/1000000)⟩, ⟨146, true, (85269/250000)⟩, ⟨235, true, (402599/1000000)⟩, ⟨78, true, (174789/500000)⟩, ⟨49, true, (47869/125000)⟩, ⟨48, true, (220941/500000)⟩, ⟨37, true, (45749/125000)⟩, ⟨124, true, (713793/1000000)⟩, ⟨58, true, (708643/1000000)⟩, ⟨35, true, (708643/1000000)⟩, ⟨167, true, (38769/250000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨237, true, (216599/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 30, 31, 32, 33, 35, 37, 38, 39, 40, 43, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 39, [72, 14, 59], ⟨45, true, (330411/1000000)⟩⟩, ⟨.polynomial 40, [73, 9, 57], ⟨14, true, (72511/200000)⟩⟩, ⟨.polynomial 47, [17, 6, 56], ⟨249, true, (111353/250000)⟩⟩, ⟨.polynomial 48, [71, 5, 55], ⟨258, true, (39951/100000)⟩⟩, ⟨.polynomial 50, [71, 10, 13], ⟨128, true, (335853/1000000)⟩⟩, ⟨.polynomial 51, [72, 71, 15], ⟨129, true, (83587/250000)⟩⟩, ⟨.polynomial 52, [67, 7, 37], ⟨359, true, (16393/50000)⟩⟩, ⟨.polynomial 55, [5, 54], ⟨15, true, (140097/1000000)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (140097/1000000)⟩, ⟨359, true, (16393/50000)⟩, ⟨129, true, (83587/250000)⟩, ⟨128, true, (335853/1000000)⟩, ⟨258, true, (39951/100000)⟩, ⟨249, true, (111353/250000)⟩, ⟨14, true, (72511/200000)⟩, ⟨45, true, (330411/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 74, 15, 83, 37, 30, 1], ⟨356, true, (205453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [58, 75, 16, 84, 35, 41, 10], ⟨367, true, (45179/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [59, 76, 17, 85, 38, 6, 29], ⟨568, true, (397083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [60, 77, 18, 86, 34, 13, 62], ⟨678, true, (32801/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 3, 30, 86, 37, 75, 70], ⟨468, true, (128687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 74, 27, 39, 38, 76, 71], ⟨478, true, (65101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [47, 4, 85, 88, 6, 76, 17], ⟨156, true, (205333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [48, 5, 86, 89, 28, 8, 46], ⟨569, true, (38727/250000)⟩⟩]
def state63 : List Endpoint := [⟨569, true, (38727/250000)⟩, ⟨156, true, (205333/1000000)⟩, ⟨478, true, (65101/500000)⟩, ⟨468, true, (128687/500000)⟩, ⟨678, true, (32801/200000)⟩, ⟨568, true, (397083/1000000)⟩, ⟨367, true, (45179/250000)⟩, ⟨356, true, (205453/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [62, 3, 86, 89, 15, 44], ⟨56, true, (16607/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [63, 4, 87, 90, 65, 82, 28], ⟨356, false, (619417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [63, 7, 88, 1, 95, 40, 87], ⟨236, true, (25237/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 71, 42, 33, 96, 41, 88], ⟨237, true, (217741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [62, 79, 88, 35, 20, 44, 33], ⟨79, true, (9851/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [63, 80, 89, 36, 87, 41, 5], ⟨679, true, (144697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 43, 89, 39, 91, 85, 38], ⟨368, true, (102327/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 33, 89, 90, 50, 20], ⟨246, true, (96459/500000)⟩⟩]
def state64 : List Endpoint := [⟨246, true, (96459/500000)⟩, ⟨368, true, (102327/1000000)⟩, ⟨679, true, (144697/1000000)⟩, ⟨79, true, (9851/50000)⟩, ⟨237, true, (217741/1000000)⟩, ⟨236, true, (25237/200000)⟩, ⟨356, false, (619417/1000000)⟩, ⟨56, true, (16607/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [62, 34, 90, 91, 65, 36], ⟨146, false, (110103/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [63, 35, 91, 92, 93, 28, 56], ⟨567, true, (108803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 16, 87, 55, 9], ⟨57, true, (144423/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 57, 82, 83, 54, 3], ⟨247, true, (153173/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 58, 83, 84, 91, 44, 5], ⟨378, true, (127/1250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [64, 80, 83, 15, 56, 24, 23], ⟨127, true, (78533/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [65, 81, 84, 16, 6, 36, 96], ⟨267, true, (57007/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 82, 85, 17, 52, 40, 41], ⟨167, true, (155171/1000000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (155171/1000000)⟩, ⟨267, true, (57007/500000)⟩, ⟨127, true, (78533/200000)⟩, ⟨378, true, (127/1250)⟩, ⟨247, true, (153173/1000000)⟩, ⟨57, true, (144423/1000000)⟩, ⟨567, true, (108803/1000000)⟩, ⟨146, false, (110103/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨167, true, (155171/1000000)⟩, ⟨267, true, (57007/500000)⟩, ⟨127, true, (78533/200000)⟩, ⟨378, true, (127/1250)⟩, ⟨247, true, (153173/1000000)⟩, ⟨57, true, (144423/1000000)⟩, ⟨567, true, (108803/1000000)⟩, ⟨146, false, (110103/200000)⟩, ⟨368, true, (102327/1000000)⟩, ⟨679, true, (144697/1000000)⟩, ⟨79, true, (9851/50000)⟩, ⟨237, true, (217741/1000000)⟩, ⟨236, true, (25237/200000)⟩, ⟨356, false, (619417/1000000)⟩, ⟨56, true, (16607/125000)⟩, ⟨156, true, (205333/1000000)⟩, ⟨468, true, (128687/500000)⟩, ⟨678, true, (32801/200000)⟩, ⟨367, true, (45179/250000)⟩, ⟨15, true, (140097/1000000)⟩, ⟨359, true, (16393/50000)⟩, ⟨129, true, (83587/250000)⟩, ⟨14, true, (72511/200000)⟩, ⟨279, true, (39851/200000)⟩, ⟨256, true, (136703/1000000)⟩, ⟨358, true, (104387/1000000)⟩, ⟨149, true, (2164/15625)⟩, ⟨589, true, (306269/1000000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 24, 25, 26, 30, 36, 37, 43, 44, 51, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 58, [66, 6], ⟨35, true, (708653/1000000)⟩⟩, ⟨.polynomial 59, [67, 7], ⟨58, true, (708653/1000000)⟩⟩, ⟨.polynomial 60, [3, 53], ⟨124, true, (89233/125000)⟩⟩, ⟨.polynomial 61, [73, 17, 27], ⟨25, true, (362559/1000000)⟩⟩, ⟨.polynomial 62, [73, 70, 22], ⟨37, true, (91679/250000)⟩⟩, ⟨.polynomial 63, [72, 10, 60], ⟨45, true, (330423/1000000)⟩⟩, ⟨.polynomial 65, [74, 71, 22], ⟨48, true, (221687/500000)⟩⟩, ⟨.polynomial 66, [74, 17, 57], ⟨49, true, (19151/50000)⟩⟩]
def state66 : List Endpoint := [⟨49, true, (19151/50000)⟩, ⟨48, true, (221687/500000)⟩, ⟨45, true, (330423/1000000)⟩, ⟨37, true, (91679/250000)⟩, ⟨25, true, (362559/1000000)⟩, ⟨124, true, (89233/125000)⟩, ⟨58, true, (708653/1000000)⟩, ⟨35, true, (708653/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 67, [74, 73, 25], ⟨78, true, (70001/200000)⟩⟩, ⟨.polynomial 68, [20, 72, 66], ⟨235, true, (403741/1000000)⟩⟩, ⟨.polynomial 69, [22, 72, 66], ⟨123, true, (62437/200000)⟩⟩, ⟨.polynomial 84, [15, 74, 66], ⟨245, true, (339173/1000000)⟩⟩, ⟨.polynomial 81, [16, 35, 62], ⟨249, true, (111357/250000)⟩⟩, ⟨.polynomial 70, [37, 75, 28], ⟨125, true, (108759/250000)⟩⟩, ⟨.polynomial 73, [66, 65, 14], ⟨146, true, (341171/1000000)⟩⟩, ⟨.polynomial 74, [66, 65, 24], ⟨469, true, (330697/1000000)⟩⟩]
def state67 : List Endpoint := [⟨469, true, (330697/1000000)⟩, ⟨146, true, (341171/1000000)⟩, ⟨125, true, (108759/250000)⟩, ⟨249, true, (111357/250000)⟩, ⟨245, true, (339173/1000000)⟩, ⟨123, true, (62437/200000)⟩, ⟨235, true, (403741/1000000)⟩, ⟨78, true, (70001/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 2, [10, 81, 84, 14, 58], ⟨56, true, (132859/1000000)⟩⟩, ⟨.polynomial 3, [14, 78, 4, 79, 51], ⟨246, true, (48233/250000)⟩⟩, ⟨.polynomial 4, [90, 43, 17, 82, 57], ⟨38, true, (53879/500000)⟩⟩, ⟨.polynomial 5, [8, 78, 83, 79, 59], ⟨138, true, (67309/500000)⟩⟩, ⟨.polynomial 85, [8, 46, 17, 73, 56], ⟨145, true, (14033/100000)⟩⟩, ⟨.polynomial 7, [18, 72, 3, 73, 28], ⟨247, true, (153187/1000000)⟩⟩, ⟨.polynomial 82, [21, 28, 5, 79, 35], ⟨57, true, (5777/40000)⟩⟩, ⟨.polynomial 9, [42, 50, 21, 72, 53], ⟨59, true, (2679/20000)⟩⟩]
def state68 : List Endpoint := [⟨59, true, (2679/20000)⟩, ⟨57, true, (5777/40000)⟩, ⟨247, true, (153187/1000000)⟩, ⟨145, true, (14033/100000)⟩, ⟨138, true, (67309/500000)⟩, ⟨38, true, (53879/500000)⟩, ⟨246, true, (48233/250000)⟩, ⟨56, true, (132859/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 83, [13, 50, 45, 84, 61], ⟨139, true, (67119/250000)⟩⟩, ⟨.polynomial 13, [22, 74, 46, 4, 60], ⟨149, true, (138539/1000000)⟩⟩, ⟨.polynomial 14, [7, 80, 24, 85, 68], ⟨358, true, (26097/250000)⟩⟩, ⟨.polynomial 17, [89, 19, 88, 49, 48, 95, 73], ⟨169, true, (29677/200000)⟩⟩, ⟨.polynomial 19, [84, 26, 36, 47, 8, 11, 72], ⟨168, true, (112511/1000000)⟩⟩, ⟨.polynomial 21, [51, 92, 81, 25, 96, 15, 67], ⟨17, true, (88299/500000)⟩⟩, ⟨.polynomial 76, [98, 51, 14, 101, 22, 92, 67], ⟨69, true, (56687/500000)⟩⟩, ⟨.polynomial 24, [4, 101, 29, 43, 12, 55, 75], ⟨268, true, (16319/125000)⟩⟩]
def state69 : List Endpoint := [⟨268, true, (16319/125000)⟩, ⟨69, true, (56687/500000)⟩, ⟨17, true, (88299/500000)⟩, ⟨168, true, (112511/1000000)⟩, ⟨169, true, (29677/200000)⟩, ⟨358, true, (26097/250000)⟩, ⟨149, true, (138539/1000000)⟩, ⟨139, true, (67119/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 25, [90, 93, 81, 44, 52, 94, 64], ⟨256, true, (68369/500000)⟩⟩, ⟨.polynomial 77, [82, 44, 8, 96, 53, 35, 66], ⟨279, true, (9973/50000)⟩⟩, ⟨.polynomial 31, [31, 62, 8, 97, 55, 89, 70], ⟨157, true, (160719/1000000)⟩⟩, ⟨.polynomial 78, [107, 83, 25, 26, 31, 38, 79], ⟨278, true, (214181/1000000)⟩⟩, ⟨.polynomial 79, [35, 83, 9, 46, 17, 64, 77], ⟨379, true, (114601/1000000)⟩⟩, ⟨.polynomial 36, [107, 20, 4], ⟨25, true, (362597/1000000)⟩⟩, ⟨.polynomial 80, [108, 7, 99], ⟨29, true, (149687/500000)⟩⟩, ⟨.polynomial 40, [106, 9, 91], ⟨14, true, (181299/500000)⟩⟩]
def state70 : List Endpoint := [⟨14, true, (181299/500000)⟩, ⟨29, true, (149687/500000)⟩, ⟨25, true, (362597/1000000)⟩, ⟨379, true, (114601/1000000)⟩, ⟨278, true, (214181/1000000)⟩, ⟨157, true, (160719/1000000)⟩, ⟨279, true, (9973/50000)⟩, ⟨256, true, (68369/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨14, true, (181299/500000)⟩, ⟨29, true, (149687/500000)⟩, ⟨25, true, (362597/1000000)⟩, ⟨379, true, (114601/1000000)⟩, ⟨278, true, (214181/1000000)⟩, ⟨157, true, (160719/1000000)⟩, ⟨279, true, (9973/50000)⟩, ⟨256, true, (68369/500000)⟩, ⟨268, true, (16319/125000)⟩, ⟨69, true, (56687/500000)⟩, ⟨168, true, (112511/1000000)⟩, ⟨169, true, (29677/200000)⟩, ⟨358, true, (26097/250000)⟩, ⟨149, true, (138539/1000000)⟩, ⟨59, true, (2679/20000)⟩, ⟨57, true, (5777/40000)⟩, ⟨247, true, (153187/1000000)⟩, ⟨138, true, (67309/500000)⟩, ⟨246, true, (48233/250000)⟩, ⟨56, true, (132859/1000000)⟩, ⟨469, true, (330697/1000000)⟩, ⟨146, true, (341171/1000000)⟩, ⟨235, true, (403741/1000000)⟩, ⟨78, true, (70001/200000)⟩, ⟨49, true, (19151/50000)⟩, ⟨48, true, (221687/500000)⟩, ⟨37, true, (91679/250000)⟩, ⟨124, true, (89233/125000)⟩, ⟨58, true, (708653/1000000)⟩, ⟨35, true, (708653/1000000)⟩, ⟨167, true, (155171/1000000)⟩, ⟨237, true, (217741/1000000)⟩, ⟨356, false, (619417/1000000)⟩, ⟨589, true, (306269/1000000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 24, 25, 30, 31, 32, 33, 35, 37, 38, 39, 40, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 47, [16, 6, 56], ⟨249, true, (445647/1000000)⟩⟩, ⟨.polynomial 48, [70, 5, 55], ⟨258, true, (400181/1000000)⟩⟩, ⟨.polynomial 50, [70, 10, 12], ⟨128, true, (336063/1000000)⟩⟩, ⟨.polynomial 51, [71, 70, 14], ⟨129, true, (66877/200000)⟩⟩, ⟨.polynomial 52, [67, 7, 38], ⟨359, true, (32787/100000)⟩⟩, ⟨.polynomial 55, [5, 54], ⟨15, true, (140113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 73, 15, 82, 35, 28, 1], ⟨356, true, (205581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [58, 74, 16, 83, 33, 38, 10], ⟨367, true, (181099/1000000)⟩⟩]
def state71 : List Endpoint := [⟨367, true, (181099/1000000)⟩, ⟨356, true, (205581/500000)⟩, ⟨15, true, (140113/1000000)⟩, ⟨359, true, (32787/100000)⟩, ⟨129, true, (66877/200000)⟩, ⟨128, true, (336063/1000000)⟩, ⟨258, true, (400181/1000000)⟩, ⟨249, true, (445647/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [59, 75, 17, 84, 36, 6, 41], ⟨568, true, (397233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [60, 76, 18, 85, 32, 13, 62], ⟨678, true, (164229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 3, 29, 85, 35, 75, 70], ⟨468, true, (12909/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 74, 26, 37, 36, 76, 71], ⟨478, true, (130361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [47, 4, 84, 87, 6, 76, 17], ⟨156, true, (51337/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [48, 5, 85, 88, 27, 8, 47], ⟨569, true, (77461/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 5, 85, 33, 92, 36, 84], ⟨236, true, (31577/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [62, 69, 38, 30, 93, 37, 85], ⟨237, true, (109177/500000)⟩⟩]
def state72 : List Endpoint := [⟨237, true, (109177/500000)⟩, ⟨236, true, (31577/250000)⟩, ⟨569, true, (77461/500000)⟩, ⟨156, true, (51337/250000)⟩, ⟨478, true, (130361/1000000)⟩, ⟨468, true, (12909/50000)⟩, ⟨678, true, (164229/1000000)⟩, ⟨568, true, (397233/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [60, 77, 85, 32, 17, 40, 30], ⟨79, true, (49261/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [61, 78, 86, 33, 84, 37, 3], ⟨679, true, (36177/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 39, 86, 36, 88, 83, 35], ⟨368, true, (102339/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 30, 86, 87, 46, 18], ⟨246, true, (192969/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 31, 87, 88, 63, 33], ⟨146, false, (137627/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [61, 32, 88, 89, 90, 26, 55], ⟨567, true, (13601/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [54, 0, 14, 85, 51, 41], ⟨57, true, (14443/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 53, 80, 81, 50, 3], ⟨247, true, (30639/200000)⟩⟩]
def state73 : List Endpoint := [⟨247, true, (30639/200000)⟩, ⟨57, true, (14443/100000)⟩, ⟨567, true, (13601/125000)⟩, ⟨146, false, (137627/250000)⟩, ⟨246, true, (192969/1000000)⟩, ⟨368, true, (102339/1000000)⟩, ⟨679, true, (36177/250000)⟩, ⟨79, true, (49261/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 54, 81, 82, 89, 41, 5], ⟨378, true, (12701/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [62, 78, 81, 13, 52, 22, 21], ⟨127, true, (196367/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [63, 79, 82, 14, 6, 34, 93], ⟨267, true, (28513/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [64, 80, 83, 15, 48, 37, 38], ⟨167, true, (155213/1000000)⟩⟩, ⟨.polynomial 58, [100, 6], ⟨35, true, (354329/500000)⟩⟩, ⟨.polynomial 59, [101, 7], ⟨58, true, (354329/500000)⟩⟩, ⟨.polynomial 60, [3, 87], ⟨124, true, (356951/500000)⟩⟩, ⟨.polynomial 62, [106, 103, 23], ⟨37, true, (367099/1000000)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (367099/1000000)⟩, ⟨124, true, (356951/500000)⟩, ⟨58, true, (354329/500000)⟩, ⟨35, true, (354329/500000)⟩, ⟨167, true, (155213/1000000)⟩, ⟨267, true, (28513/250000)⟩, ⟨127, true, (196367/500000)⟩, ⟨378, true, (12701/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨37, true, (367099/1000000)⟩, ⟨124, true, (356951/500000)⟩, ⟨58, true, (354329/500000)⟩, ⟨35, true, (354329/500000)⟩, ⟨167, true, (155213/1000000)⟩, ⟨127, true, (196367/500000)⟩, ⟨378, true, (12701/125000)⟩, ⟨247, true, (30639/200000)⟩, ⟨57, true, (14443/100000)⟩, ⟨567, true, (13601/125000)⟩, ⟨146, false, (137627/250000)⟩, ⟨368, true, (102339/1000000)⟩, ⟨679, true, (36177/250000)⟩, ⟨79, true, (49261/250000)⟩, ⟨237, true, (109177/500000)⟩, ⟨236, true, (31577/250000)⟩, ⟨156, true, (51337/250000)⟩, ⟨468, true, (12909/50000)⟩, ⟨678, true, (164229/1000000)⟩, ⟨15, true, (140113/1000000)⟩, ⟨359, true, (32787/100000)⟩, ⟨129, true, (66877/200000)⟩, ⟨14, true, (181299/500000)⟩, ⟨25, true, (362597/1000000)⟩, ⟨279, true, (9973/50000)⟩, ⟨256, true, (68369/500000)⟩, ⟨358, true, (26097/250000)⟩, ⟨149, true, (138539/1000000)⟩, ⟨356, false, (619417/1000000)⟩, ⟨589, true, (306269/1000000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨158, false, (812330713283/1000000000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872141/1000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨235, false, (140337/200000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 26, 27, 28, 32, 34, 38, 39, 44, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 63, [69, 8, 57], ⟨45, true, (33043/100000)⟩⟩, ⟨.polynomial 65, [71, 68, 18], ⟨48, true, (22209/50000)⟩⟩, ⟨.polynomial 66, [71, 15, 54], ⟨49, true, (95761/250000)⟩⟩, ⟨.polynomial 67, [71, 70, 21], ⟨78, true, (350229/1000000)⟩⟩, ⟨.polynomial 68, [18, 69, 63], ⟨235, true, (202177/500000)⟩⟩, ⟨.polynomial 69, [20, 69, 63], ⟨123, true, (78077/250000)⟩⟩, ⟨.polynomial 84, [13, 71, 63], ⟨245, true, (67839/200000)⟩⟩, ⟨.polynomial 81, [14, 31, 59], ⟨249, true, (89131/200000)⟩⟩]
def state75 : List Endpoint := [⟨249, true, (89131/200000)⟩, ⟨245, true, (67839/200000)⟩, ⟨123, true, (78077/250000)⟩, ⟨235, true, (202177/500000)⟩, ⟨78, true, (350229/1000000)⟩, ⟨49, true, (95761/250000)⟩, ⟨48, true, (22209/50000)⟩, ⟨45, true, (33043/100000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 70, [33, 72, 24], ⟨125, true, (217543/500000)⟩⟩, ⟨.polynomial 73, [63, 62, 13], ⟨146, true, (341213/1000000)⟩⟩, ⟨.polynomial 74, [63, 62, 22], ⟨469, true, (82677/250000)⟩⟩, ⟨.polynomial 2, [10, 78, 81, 13, 55], ⟨56, true, (6643/50000)⟩⟩, ⟨.polynomial 3, [13, 75, 4, 76, 48], ⟨246, true, (192977/1000000)⟩⟩, ⟨.polynomial 4, [87, 39, 16, 79, 54], ⟨38, true, (107759/1000000)⟩⟩, ⟨.polynomial 5, [8, 75, 80, 76, 56], ⟨138, true, (134637/1000000)⟩⟩, ⟨.polynomial 85, [8, 42, 16, 70, 53], ⟨145, true, (35089/250000)⟩⟩]
def state76 : List Endpoint := [⟨145, true, (35089/250000)⟩, ⟨138, true, (134637/1000000)⟩, ⟨38, true, (107759/1000000)⟩, ⟨246, true, (192977/1000000)⟩, ⟨56, true, (6643/50000)⟩, ⟨469, true, (82677/250000)⟩, ⟨146, true, (341213/1000000)⟩, ⟨125, true, (217543/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 7, [17, 69, 3, 70, 26], ⟨247, true, (153203/1000000)⟩⟩, ⟨.polynomial 82, [20, 26, 5, 76, 45], ⟨57, true, (9027/62500)⟩⟩, ⟨.polynomial 9, [37, 47, 20, 69, 50], ⟨59, true, (133957/1000000)⟩⟩, ⟨.polynomial 83, [13, 46, 40, 81, 58], ⟨139, true, (53707/200000)⟩⟩, ⟨.polynomial 13, [21, 71, 41, 4, 57], ⟨149, true, (138561/1000000)⟩⟩, ⟨.polynomial 14, [7, 77, 23, 82, 65], ⟨358, true, (104389/1000000)⟩⟩, ⟨.polynomial 17, [86, 19, 85, 44, 43, 92, 70], ⟨169, true, (371/2500)⟩⟩, ⟨.polynomial 19, [81, 25, 34, 42, 8, 11, 69], ⟨168, true, (56259/500000)⟩⟩]
def state77 : List Endpoint := [⟨168, true, (56259/500000)⟩, ⟨169, true, (371/2500)⟩, ⟨358, true, (104389/1000000)⟩, ⟨149, true, (138561/1000000)⟩, ⟨139, true, (53707/200000)⟩, ⟨59, true, (133957/1000000)⟩, ⟨57, true, (9027/62500)⟩, ⟨247, true, (153203/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 21, [46, 89, 78, 47, 93, 15, 64], ⟨17, true, (88309/500000)⟩⟩, ⟨.polynomial 76, [95, 46, 14, 98, 22, 89, 64], ⟨69, true, (56691/500000)⟩⟩, ⟨.polynomial 24, [4, 98, 28, 41, 12, 51, 72], ⟨268, true, (130657/1000000)⟩⟩, ⟨.polynomial 25, [87, 90, 78, 42, 47, 91, 61], ⟨256, true, (34189/250000)⟩⟩, ⟨.polynomial 77, [79, 42, 8, 93, 48, 33, 63], ⟨279, true, (99781/500000)⟩⟩, ⟨.polynomial 31, [30, 59, 8, 94, 50, 86, 67], ⟨157, true, (160731/1000000)⟩⟩, ⟨.polynomial 78, [104, 80, 25, 26, 53, 36, 76], ⟨278, true, (107269/500000)⟩⟩, ⟨.polynomial 79, [34, 80, 9, 44, 17, 61, 74], ⟨379, true, (22921/200000)⟩⟩]
def state78 : List Endpoint := [⟨379, true, (22921/200000)⟩, ⟨278, true, (107269/500000)⟩, ⟨157, true, (160731/1000000)⟩, ⟨279, true, (99781/500000)⟩, ⟨256, true, (34189/250000)⟩, ⟨268, true, (130657/1000000)⟩, ⟨69, true, (56691/500000)⟩, ⟨17, true, (88309/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨379, true, (22921/200000)⟩, ⟨278, true, (107269/500000)⟩, ⟨157, true, (160731/1000000)⟩, ⟨279, true, (99781/500000)⟩, ⟨256, true, (34189/250000)⟩, ⟨268, true, (130657/1000000)⟩, ⟨69, true, (56691/500000)⟩, ⟨17, true, (88309/500000)⟩, ⟨168, true, (56259/500000)⟩, ⟨169, true, (371/2500)⟩, ⟨358, true, (104389/1000000)⟩, ⟨59, true, (133957/1000000)⟩, ⟨57, true, (9027/62500)⟩, ⟨247, true, (153203/1000000)⟩, ⟨138, true, (134637/1000000)⟩, ⟨38, true, (107759/1000000)⟩, ⟨246, true, (192977/1000000)⟩, ⟨56, true, (6643/50000)⟩, ⟨146, true, (341213/1000000)⟩, ⟨235, true, (202177/500000)⟩, ⟨78, true, (350229/1000000)⟩, ⟨49, true, (95761/250000)⟩, ⟨48, true, (22209/50000)⟩, ⟨37, true, (367099/1000000)⟩, ⟨124, true, (356951/500000)⟩, ⟨58, true, (354329/500000)⟩, ⟨35, true, (354329/500000)⟩, ⟨237, true, (109177/500000)⟩, ⟨356, false, (619417/1000000)⟩, ⟨589, true, (306269/1000000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨37, false, (78579/125000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 20, 22, 27, 28, 29, 30, 32, 33, 34, 35, 46, 60, 61, 62, 63, 65, 68, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 36, [65, 17, 4], ⟨25, true, (45327/125000)⟩⟩, ⟨.polynomial 80, [66, 7, 57], ⟨29, true, (149691/500000)⟩⟩, ⟨.polynomial 40, [64, 9, 50], ⟨14, true, (181309/500000)⟩⟩, ⟨.polynomial 47, [16, 6, 49], ⟨249, true, (89153/200000)⟩⟩, ⟨.polynomial 48, [62, 5, 48], ⟨258, true, (200269/500000)⟩⟩, ⟨.polynomial 51, [62, 61, 14], ⟨129, true, (209/625)⟩⟩, ⟨.polynomial 52, [58, 6, 36], ⟨359, true, (163937/500000)⟩⟩, ⟨.polynomial 55, [4, 46], ⟨15, true, (140121/1000000)⟩⟩]
def state79 : List Endpoint := [⟨15, true, (140121/1000000)⟩, ⟨359, true, (163937/500000)⟩, ⟨129, true, (209/625)⟩, ⟨258, true, (200269/500000)⟩, ⟨249, true, (89153/200000)⟩, ⟨14, true, (181309/500000)⟩, ⟨29, true, (149691/500000)⟩, ⟨25, true, (45327/125000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [49, 64, 14, 73, 34, 27, 1], ⟨356, true, (205649/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [50, 65, 15, 74, 32, 36, 9], ⟨367, true, (90651/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [51, 66, 16, 75, 35, 5, 39], ⟨568, true, (6208/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [52, 67, 17, 76, 31, 12, 54], ⟨678, true, (164347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 3, 29, 76, 34, 66, 61], ⟨468, true, (129307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 65, 25, 36, 35, 67, 62], ⟨478, true, (130447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [45, 4, 75, 78, 6, 67, 16], ⟨156, true, (41071/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 4, 75, 32, 81, 34, 74], ⟨236, true, (126373/1000000)⟩⟩]
def state80 : List Endpoint := [⟨236, true, (126373/1000000)⟩, ⟨156, true, (41071/200000)⟩, ⟨478, true, (130447/1000000)⟩, ⟨468, true, (129307/500000)⟩, ⟨678, true, (164347/1000000)⟩, ⟨568, true, (6208/15625)⟩, ⟨367, true, (90651/500000)⟩, ⟨356, true, (205649/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [53, 60, 36, 28, 82, 35, 75], ⟨237, true, (109341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [52, 67, 75, 30, 15, 38, 28], ⟨79, true, (98527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 36, 75, 34, 77, 72, 32], ⟨368, true, (51173/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [52, 28, 75, 76, 43, 15], ⟨246, true, (38599/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [53, 29, 76, 77, 78, 22, 50], ⟨567, true, (10881/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [49, 0, 11, 73, 47, 38], ⟨57, true, (72217/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [54, 65, 68, 8, 2, 27, 78], ⟨267, true, (14259/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 66, 69, 9, 41, 31, 32], ⟨167, true, (4851/31250)⟩⟩]
def state81 : List Endpoint := [⟨167, true, (4851/31250)⟩, ⟨267, true, (14259/125000)⟩, ⟨57, true, (72217/500000)⟩, ⟨567, true, (10881/100000)⟩, ⟨246, true, (38599/200000)⟩, ⟨368, true, (51173/500000)⟩, ⟨79, true, (98527/500000)⟩, ⟨237, true, (109341/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨167, true, (4851/31250)⟩, ⟨267, true, (14259/125000)⟩, ⟨57, true, (72217/500000)⟩, ⟨567, true, (10881/100000)⟩, ⟨368, true, (51173/500000)⟩, ⟨79, true, (98527/500000)⟩, ⟨237, true, (109341/500000)⟩, ⟨236, true, (126373/1000000)⟩, ⟨156, true, (41071/200000)⟩, ⟨468, true, (129307/500000)⟩, ⟨678, true, (164347/1000000)⟩, ⟨367, true, (90651/500000)⟩, ⟨15, true, (140121/1000000)⟩, ⟨129, true, (209/625)⟩, ⟨14, true, (181309/500000)⟩, ⟨25, true, (45327/125000)⟩, ⟨256, true, (34189/250000)⟩, ⟨358, true, (104389/1000000)⟩, ⟨38, true, (107759/1000000)⟩, ⟨579, true, (120269/1000000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 14, 16, 18, 21, 23, 28, 34, 39, 54, 56, 59, 60, 61, 62, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 58, [43, 3], ⟨35, true, (35433/50000)⟩⟩, ⟨.polynomial 59, [44, 4], ⟨58, true, (35433/50000)⟩⟩, ⟨.polynomial 60, [3, 32], ⟨124, true, (356961/500000)⟩⟩, ⟨.polynomial 62, [49, 46, 14], ⟨37, true, (183651/500000)⟩⟩, ⟨.polynomial 63, [48, 6, 37], ⟨45, true, (165217/500000)⟩⟩, ⟨.polynomial 65, [50, 47, 14], ⟨48, true, (222307/500000)⟩⟩, ⟨.polynomial 66, [50, 11, 35], ⟨49, true, (191527/500000)⟩⟩, ⟨.polynomial 67, [50, 49, 17], ⟨78, true, (350347/1000000)⟩⟩]
def state82 : List Endpoint := [⟨78, true, (350347/1000000)⟩, ⟨49, true, (191527/500000)⟩, ⟨48, true, (222307/500000)⟩, ⟨45, true, (165217/500000)⟩, ⟨37, true, (183651/500000)⟩, ⟨124, true, (356961/500000)⟩, ⟨58, true, (35433/50000)⟩, ⟨35, true, (35433/50000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 68, [14, 48, 43], ⟨235, true, (202341/500000)⟩⟩, ⟨.polynomial 69, [16, 48, 43], ⟨123, true, (312373/1000000)⟩⟩, ⟨.polynomial 70, [26, 49, 18], ⟨125, true, (435111/1000000)⟩⟩, ⟨.polynomial 73, [42, 41, 11], ⟨146, true, (21327/62500)⟩⟩, ⟨.polynomial 2, [7, 54, 57, 10, 36], ⟨56, true, (132861/1000000)⟩⟩, ⟨.polynomial 5, [3, 49, 54, 50, 35], ⟨138, true, (134647/1000000)⟩⟩, ⟨.polynomial 17, [53, 7, 52, 28, 27, 59, 40], ⟨169, true, (74203/500000)⟩⟩, ⟨.polynomial 19, [49, 13, 19, 27, 1, 2, 40], ⟨168, true, (56261/500000)⟩⟩]
def state83 : List Endpoint := [⟨168, true, (56261/500000)⟩, ⟨169, true, (74203/500000)⟩, ⟨138, true, (134647/1000000)⟩, ⟨56, true, (132861/1000000)⟩, ⟨146, true, (21327/62500)⟩, ⟨125, true, (435111/1000000)⟩, ⟨123, true, (312373/1000000)⟩, ⟨235, true, (202341/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 21, [30, 56, 47, 31, 60, 5, 37], ⟨17, true, (176627/1000000)⟩⟩, ⟨.polynomial 24, [34, 64, 15, 24, 35, 33, 42], ⟨268, true, (130713/1000000)⟩⟩, ⟨.polynomial 79, [17, 45, 35, 23, 36, 37, 41], ⟨379, true, (57303/500000)⟩⟩, ⟨.polynomial 40, [63, 2, 50], ⟨14, true, (362627/1000000)⟩⟩, ⟨.polynomial 50, [59, 2, 4], ⟨128, true, (67247/200000)⟩⟩, ⟨.polynomial 51, [60, 59, 6], ⟨129, true, (167203/500000)⟩⟩, ⟨.polynomial 52, [57, 3, 41], ⟨359, true, (2623/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [48, 58, 25, 19, 17, 59, 55], ⟨478, true, (65247/500000)⟩⟩]
def state84 : List Endpoint := [⟨478, true, (65247/500000)⟩, ⟨359, true, (2623/8000)⟩, ⟨129, true, (167203/500000)⟩, ⟨128, true, (67247/200000)⟩, ⟨14, true, (362627/1000000)⟩, ⟨379, true, (57303/500000)⟩, ⟨268, true, (130713/1000000)⟩, ⟨17, true, (176627/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨478, true, (65247/500000)⟩, ⟨359, true, (2623/8000)⟩, ⟨129, true, (167203/500000)⟩, ⟨128, true, (67247/200000)⟩, ⟨14, true, (362627/1000000)⟩, ⟨146, true, (21327/62500)⟩, ⟨235, true, (202341/500000)⟩, ⟨78, true, (350347/1000000)⟩, ⟨48, true, (222307/500000)⟩, ⟨124, true, (356961/500000)⟩, ⟨58, true, (35433/50000)⟩, ⟨489, false, (303751597149/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 12, 15, 16, 18, 21, 22, 44, 51, 52, 53, 55, 59, 60, 62, 63, 65, 66, 72] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [11, 12, 14, 0, 9, 3, 2], ⟨127, true, (24549/62500)⟩⟩]
def state85 : List Endpoint := [⟨127, true, (24549/62500)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-222307/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-35433/50000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-362627/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-202341/500000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-356961/500000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-167203/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-2623/8000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-350347/1000000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-24549/62500),[])]
def factor18 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-21327/62500),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6]), (1,[1])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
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
  · have he := hb (⟨48, true, (222307/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((222307/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (35433/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((35433/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (362627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((362627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (202341/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((202341/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (356961/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((356961/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (167203/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((167203/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨359, true, (2623/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((2623/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨78, true, (350347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((350347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (24549/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((24549/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (21327/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((21327/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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

def terminalBox : Box := [((33523/250000),(244489/500000)), ((89991/500000),(29121/62500)), ((23261/40000),(217591/250000)), ((144371/250000),(425711/500000)), ((144371/250000),(217591/250000)), ((296901/500000),(425711/500000)), ((89991/500000),(80871/200000)), ((227049/1000000),(510301/1000000)), ((480589/1000000),(194391/250000)), ((121099/250000),(379289/500000)), ((389949/500000),1), ((33523/250000),(406579/1000000)), ((244431/1000000),(131403/250000)), ((162933/200000),1)]

def box0 : Box := [((66269/500000),(49709/100000)), ((21307/125000),(467459/1000000)), ((287569/500000),(872141/1000000)), ((576989/1000000),(859717/1000000)), ((112093/200000),(872141/1000000)), ((282419/500000),(859717/1000000)), ((21307/125000),(219413/500000)), ((112681/500000),(543661/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(766829/1000000)), ((387613/500000),1), ((66269/500000),(415103/1000000)), ((209197/1000000),(570811/1000000)), ((77583/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(66269/500000)⟩, ⟨1,3,true,(576989/1000000)⟩, ⟨1,11,false,(415103/1000000)⟩, ⟨2,10,true,(387613/500000)⟩, ⟨3,0,false,(49709/100000)⟩, ⟨4,11,true,(66269/500000)⟩, ⟨5,1,false,(467459/1000000)⟩, ⟨5,2,true,(287569/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((66269/500000),(49709/100000)), ((21307/125000),(467459/1000000)), ((287569/500000),(872109/1000000)), ((576989/1000000),(859717/1000000)), ((112093/200000),(872141/1000000)), ((73243/125000),(106599/125000)), ((21307/125000),(219413/500000)), ((112769/500000),(543661/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(765189/1000000)), ((387613/500000),1), ((66269/500000),(415103/1000000)), ((3756/15625),(272133/500000)), ((403351/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(73243/125000)⟩, ⟨7,12,true,(3756/15625)⟩, ⟨8,2,false,(872109/1000000)⟩, ⟨9,12,false,(272133/500000)⟩, ⟨10,5,false,(106599/125000)⟩, ⟨10,13,true,(403351/500000)⟩, ⟨11,9,false,(765189/1000000)⟩, ⟨12,7,true,(112769/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((66269/500000),(49709/100000)), ((21307/125000),(467459/1000000)), ((287569/500000),(872109/1000000)), ((576989/1000000),(106599/125000)), ((112093/200000),(872109/1000000)), ((73243/125000),(106599/125000)), ((85421/500000),(52027/125000)), ((112769/500000),(514443/1000000)), ((29881/62500),(389567/500000)), ((96577/200000),(765189/1000000)), ((387613/500000),1), ((66269/500000),(415103/1000000)), ((3756/15625),(272133/500000)), ((403351/500000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(85421/500000)⟩, ⟨14,6,false,(52027/125000)⟩, ⟨15,8,false,(389567/500000)⟩, ⟨16,9,true,(96577/200000)⟩, ⟨17,8,true,(29881/62500)⟩, ⟨18,7,false,(514443/1000000)⟩, ⟨19,3,false,(106599/125000)⟩, ⟨20,4,false,(872109/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((66269/500000),(49709/100000)), ((85421/500000),(467459/1000000)), ((576989/1000000),(870879/1000000)), ((576989/1000000),(852497/1000000)), ((576989/1000000),(870879/1000000)), ((73243/125000),(852497/1000000)), ((85421/500000),(52027/125000)), ((112769/500000),(514443/1000000)), ((29881/62500),(389567/500000)), ((96577/200000),(765189/1000000)), ((387613/500000),1), ((66269/500000),(415103/1000000)), ((3756/15625),(529043/1000000)), ((403351/500000),1)]
def cutGroup3 : List Cut := [⟨21,2,false,(870879/1000000)⟩, ⟨22,4,false,(870879/1000000)⟩, ⟨23,3,false,(852497/1000000)⟩, ⟨24,5,false,(852497/1000000)⟩, ⟨25,1,true,(85421/500000)⟩, ⟨26,4,true,(576989/1000000)⟩, ⟨27,12,false,(529043/1000000)⟩, ⟨28,2,true,(576989/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((2657/20000),(48987/100000)), ((85421/500000),(466197/1000000)), ((576989/1000000),(870879/1000000)), ((9018/15625),(852497/1000000)), ((576989/1000000),(870879/1000000)), ((73243/125000),(852497/1000000)), ((85421/500000),(52027/125000)), ((112769/500000),(514443/1000000)), ((29881/62500),(389567/500000)), ((96577/200000),(765189/1000000)), ((777831/1000000),1), ((2657/20000),(81507/200000)), ((3756/15625),(529043/1000000)), ((403351/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(2657/20000)⟩, ⟨1,3,true,(9018/15625)⟩, ⟨1,11,false,(407883/1000000)⟩, ⟨2,10,true,(777831/1000000)⟩, ⟨2,11,false,(81507/200000)⟩, ⟨3,0,false,(48987/100000)⟩, ⟨4,11,true,(2657/20000)⟩, ⟨5,1,false,(466197/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((2657/20000),(48987/100000)), ((85421/500000),(466197/1000000)), ((576989/1000000),(87077/100000)), ((9018/15625),(852497/1000000)), ((576989/1000000),(870879/1000000)), ((592897/1000000),(851667/1000000)), ((176843/1000000),(52027/125000)), ((4517/20000),(514443/1000000)), ((29881/62500),(389567/500000)), ((96577/200000),(379657/500000)), ((777831/1000000),1), ((2657/20000),(81507/200000)), ((243913/1000000),(529043/1000000)), ((162741/200000),1)]
def cutGroup5 : List Cut := [⟨6,5,true,(592897/1000000)⟩, ⟨7,12,true,(243913/1000000)⟩, ⟨8,2,false,(87077/100000)⟩, ⟨10,5,false,(851667/1000000)⟩, ⟨10,13,true,(162741/200000)⟩, ⟨11,9,false,(379657/500000)⟩, ⟨12,7,true,(4517/20000)⟩, ⟨13,6,true,(176843/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((13287/100000),(48987/100000)), ((85421/500000),(466197/1000000)), ((576989/1000000),(87077/100000)), ((9018/15625),(851667/1000000)), ((576989/1000000),(87077/100000)), ((592897/1000000),(851667/1000000)), ((176843/1000000),(50691/125000)), ((4517/20000),(127693/250000)), ((11993/25000),(777853/1000000)), ((483197/1000000),(379657/500000)), ((777831/1000000),1), ((2657/20000),(81507/200000)), ((243913/1000000),(529043/1000000)), ((162741/200000),1)]
def cutGroup6 : List Cut := [⟨14,6,false,(50691/125000)⟩, ⟨15,8,false,(777853/1000000)⟩, ⟨16,9,true,(483197/1000000)⟩, ⟨17,8,true,(11993/25000)⟩, ⟨18,7,false,(127693/250000)⟩, ⟨19,3,false,(851667/1000000)⟩, ⟨20,4,false,(87077/100000)⟩, ⟨29,0,true,(13287/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((13287/100000),(48987/100000)), ((176843/1000000),(466197/1000000)), ((576989/1000000),(435309/500000)), ((9018/15625),(170321/200000)), ((9018/15625),(435309/500000)), ((592897/1000000),(170321/200000)), ((176843/1000000),(50691/125000)), ((4517/20000),(127693/250000)), ((11993/25000),(777853/1000000)), ((483197/1000000),(379657/500000)), ((777831/1000000),1), ((13287/100000),(81507/200000)), ((243913/1000000),(527447/1000000)), ((162741/200000),1)]
def cutGroup7 : List Cut := [⟨30,11,true,(13287/100000)⟩, ⟨21,2,false,(435309/500000)⟩, ⟨22,4,false,(435309/500000)⟩, ⟨23,3,false,(170321/200000)⟩, ⟨24,5,false,(170321/200000)⟩, ⟨25,1,true,(176843/1000000)⟩, ⟨26,4,true,(9018/15625)⟩, ⟨27,12,false,(527447/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134049/1000000),(244489/500000)), ((176843/1000000),(466197/1000000)), ((9018/15625),(435309/500000)), ((144371/250000),(170321/200000)), ((9018/15625),(435309/500000)), ((592897/1000000),(170321/200000)), ((176843/1000000),(50691/125000)), ((4517/20000),(127693/250000)), ((11993/25000),(777853/1000000)), ((483197/1000000),(379657/500000)), ((389949/500000),1), ((134049/1000000),(406579/1000000)), ((243913/1000000),(527447/1000000)), ((162741/200000),1)]
def cutGroup8 : List Cut := [⟨28,2,true,(9018/15625)⟩, ⟨0,0,true,(134049/1000000)⟩, ⟨1,3,true,(144371/250000)⟩, ⟨1,11,false,(406991/1000000)⟩, ⟨2,10,true,(389949/500000)⟩, ⟨2,11,false,(406579/1000000)⟩, ⟨3,0,false,(244489/500000)⟩, ⟨4,11,true,(134049/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134049/1000000),(244489/500000)), ((176843/1000000),(29121/62500)), ((23261/40000),(435197/500000)), ((144371/250000),(170321/200000)), ((9018/15625),(435309/500000)), ((296901/500000),(851483/1000000)), ((176843/1000000),(50691/125000)), ((4517/20000),(127693/250000)), ((11993/25000),(777853/1000000)), ((483197/1000000),(379289/500000)), ((389949/500000),1), ((134049/1000000),(406579/1000000)), ((244431/1000000),(527447/1000000)), ((162933/200000),1)]
def cutGroup9 : List Cut := [⟨5,1,false,(29121/62500)⟩, ⟨5,2,true,(23261/40000)⟩, ⟨6,5,true,(296901/500000)⟩, ⟨7,12,true,(244431/1000000)⟩, ⟨8,2,false,(435197/500000)⟩, ⟨10,5,false,(851483/1000000)⟩, ⟨10,13,true,(162933/200000)⟩, ⟨11,9,false,(379289/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((134049/1000000),(244489/500000)), ((176843/1000000),(29121/62500)), ((23261/40000),(435197/500000)), ((144371/250000),(851483/1000000)), ((9018/15625),(435309/500000)), ((296901/500000),(851483/1000000)), ((89991/500000),(80871/200000)), ((227049/1000000),(510301/1000000)), ((480589/1000000),(194391/250000)), ((121099/250000),(379289/500000)), ((389949/500000),1), ((134049/1000000),(406579/1000000)), ((244431/1000000),(527447/1000000)), ((162933/200000),1)]
def cutGroup10 : List Cut := [⟨12,7,true,(227049/1000000)⟩, ⟨13,6,true,(89991/500000)⟩, ⟨14,6,false,(80871/200000)⟩, ⟨15,8,false,(194391/250000)⟩, ⟨16,9,true,(121099/250000)⟩, ⟨17,8,true,(480589/1000000)⟩, ⟨18,7,false,(510301/1000000)⟩, ⟨19,3,false,(851483/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((33523/250000),(244489/500000)), ((89991/500000),(29121/62500)), ((23261/40000),(217591/250000)), ((144371/250000),(425711/500000)), ((9018/15625),(217591/250000)), ((296901/500000),(425711/500000)), ((89991/500000),(80871/200000)), ((227049/1000000),(510301/1000000)), ((480589/1000000),(194391/250000)), ((121099/250000),(379289/500000)), ((389949/500000),1), ((33523/250000),(406579/1000000)), ((244431/1000000),(527447/1000000)), ((162933/200000),1)]
def cutGroup11 : List Cut := [⟨20,4,false,(435197/500000)⟩, ⟨29,0,true,(33523/250000)⟩, ⟨30,11,true,(33523/250000)⟩, ⟨21,2,false,(217591/250000)⟩, ⟨22,4,false,(217591/250000)⟩, ⟨23,3,false,(425711/500000)⟩, ⟨24,5,false,(425711/500000)⟩, ⟨25,1,true,(89991/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,4,true,(144371/250000)⟩, ⟨27,12,false,(131403/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  exact coordinate_bounds p hbox hs hstate85


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-115504720097/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((37624537611/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-35018053011/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((232287587/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-117199257681/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-44984977917/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1269026817/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((33331614483/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-175107873659/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((6921301811/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7690273511/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-65841153661/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((8407141957/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-40372063539/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-845889399/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (17688327507/31250000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨146, false, (624373/1000000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨138, false, (23709386977/40000000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨349, false, (176371061917/250000000000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨123, false, (146951605801/250000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨14, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨39, false, (12877117419/15625000000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨27, false, (63228504399/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74289/500000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨289, true, (115755422163/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (104004870651/250000000000)⟩, ⟨249, true, (37376297811/100000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (61239927/156250000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (13072260327/125000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (17688327507/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((17688327507/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (20157825861/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((20157825861/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (287347312863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((287347312863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (71733/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((71733/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (624373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((624373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (20801549153/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((20801549153/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (23709386977/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((23709386977/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (217591/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((217591/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (176371061917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((176371061917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (64593182409/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((64593182409/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (101284362077/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((101284362077/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (195699933421/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((195699933421/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (425711/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((425711/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (73808369379/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((73808369379/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (146951605801/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((146951605801/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (345191/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((345191/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (146951605801/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((146951605801/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (216477/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((216477/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (71733/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((71733/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (71733/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((71733/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2382250837/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2382250837/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12877117419/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12877117419/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (217591/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((217591/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (50277263101/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50277263101/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (61889531391/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((61889531391/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (63228504399/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((63228504399/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (10278964181/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((10278964181/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (74289/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-74289/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (289042201849/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-289042201849/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (72449925031/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-72449925031/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (32409/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-32409/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (115755422163/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-115755422163/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (104004870651/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-104004870651/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (37376297811/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-37376297811/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (0,3,4) true (61239927/156250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-61239927/156250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (13072260327/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-13072260327/125000000000))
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
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [[(1,[35, 128]), (-1,[358, 12]), (-1,[58, 123]), (-1,[38, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 5 8 9
def clause : Clause := [[(-1,[58, 129]), (-1,[589, 12]), (1,[89, 125]), (-1,[59, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(-1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (1,[79, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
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
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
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
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(1,[124, 169]), (-1,[126, 149]), (-1,[129, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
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
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [85, 73, 84, 75, 21], ⟨15, true, (54899/500000)⟩⟩, ⟨.polynomial 1, [83, 72, 81, 77, 19], ⟨56, true, (63073/500000)⟩⟩, ⟨.polynomial 2, [66, 58, 65, 61, 11], ⟨246, true, (24021/125000)⟩⟩, ⟨.polynomial 3, [97, 51, 88, 68, 18], ⟨38, true, (21203/200000)⟩⟩, ⟨.polynomial 4, [71, 56, 69, 57, 10], ⟨234, true, (67357/500000)⟩⟩, ⟨.polynomial 4, [72, 57, 70, 58, 21], ⟨138, true, (135843/1000000)⟩⟩, ⟨.polynomial 5, [92, 45, 85, 59, 25], ⟨347, true, (125957/1000000)⟩⟩, ⟨.polynomial 6, [71, 45, 4, 46, 11], ⟨247, true, (65997/500000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (65997/500000)⟩, ⟨347, true, (125957/1000000)⟩, ⟨138, true, (135843/1000000)⟩, ⟨234, true, (67357/500000)⟩, ⟨38, true, (21203/200000)⟩, ⟨246, true, (24021/125000)⟩, ⟨56, true, (63073/500000)⟩, ⟨15, true, (54899/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [100, 57, 93, 69, 23], ⟨57, true, (13107/100000)⟩⟩, ⟨.polynomial 8, [8, 38, 85, 43, 10], ⟨59, true, (59019/500000)⟩⟩, ⟨.polynomial 9, [72, 59, 71, 61, 25], ⟨157, true, (133913/1000000)⟩⟩, ⟨.polynomial 10, [73, 40, 71, 45, 12], ⟨259, true, (17613/100000)⟩⟩, ⟨.polynomial 11, [96, 46, 85, 63, 17], ⟨15, true, (23949/200000)⟩⟩, ⟨.polynomial 12, [80, 47, 71, 64, 23], ⟨139, true, (7221/31250)⟩⟩, ⟨.polynomial 13, [78, 48, 72, 58, 24], ⟨149, true, (130813/1000000)⟩⟩, ⟨.polynomial 14, [11, 57, 91, 67, 33], ⟨358, true, (103719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (103719/1000000)⟩, ⟨149, true, (130813/1000000)⟩, ⟨139, true, (7221/31250)⟩, ⟨15, true, (23949/200000)⟩, ⟨259, true, (17613/100000)⟩, ⟨157, true, (133913/1000000)⟩, ⟨59, true, (59019/500000)⟩, ⟨57, true, (13107/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [48, 110, 72, 101, 4, 99, 37], ⟨256, true, (27171/250000)⟩⟩, ⟨.polynomial 16, [85, 96, 66, 110, 78, 103, 37], ⟨237, true, (7243/50000)⟩⟩, ⟨.polynomial 17, [77, 95, 74, 99, 76, 98, 44], ⟨169, true, (4733/40000)⟩⟩, ⟨.polynomial 18, [69, 98, 52, 105, 68, 99, 39], ⟨367, true, (7281/62500)⟩⟩, ⟨.polynomial 19, [66, 96, 65, 7, 14, 18, 42], ⟨168, true, (53319/500000)⟩⟩, ⟨.polynomial 20, [102, 82, 60, 113, 100, 83, 34], ⟨17, true, (15341/100000)⟩⟩, ⟨.polynomial 21, [62, 83, 60, 84, 61, 5, 35], ⟨167, true, (25317/200000)⟩⟩, ⟨.polynomial 22, [7, 114, 99, 90, 19, 85, 45], ⟨128, true, (284221/1000000)⟩⟩]
def state2 : List Endpoint := [⟨128, true, (284221/1000000)⟩, ⟨167, true, (25317/200000)⟩, ⟨17, true, (15341/100000)⟩, ⟨168, true, (53319/500000)⟩, ⟨367, true, (7281/62500)⟩, ⟨169, true, (4733/40000)⟩, ⟨237, true, (7243/50000)⟩, ⟨256, true, (27171/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [109, 82, 71, 115, 14, 91, 34], ⟨39, true, (311629/1000000)⟩⟩, ⟨.polynomial 24, [101, 83, 54, 116, 15, 1, 35], ⟨89, true, (31239/100000)⟩⟩, ⟨.polynomial 25, [10, 116, 102, 92, 22, 9, 48], ⟨268, true, (24619/250000)⟩⟩, ⟨.polynomial 26, [78, 83, 61, 93, 74, 86, 32], ⟨256, true, (132739/1000000)⟩⟩, ⟨.polynomial 27, [75, 117, 18, 10, 3, 89, 50], ⟨279, true, (71189/500000)⟩⟩, ⟨.polynomial 28, [109, 84, 100, 92, 107, 85, 53], ⟨468, true, (166097/1000000)⟩⟩, ⟨.polynomial 29, [102, 85, 99, 86, 101, 1, 54], ⟨678, true, (24527/200000)⟩⟩, ⟨.polynomial 30, [120, 15, 100, 99, 119, 80, 53], ⟨278, true, (133857/1000000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (133857/1000000)⟩, ⟨678, true, (24527/200000)⟩, ⟨468, true, (166097/1000000)⟩, ⟨279, true, (71189/500000)⟩, ⟨256, true, (132739/1000000)⟩, ⟨268, true, (24619/250000)⟩, ⟨89, true, (31239/100000)⟩, ⟨39, true, (311629/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨278, true, (133857/1000000)⟩, ⟨678, true, (24527/200000)⟩, ⟨468, true, (166097/1000000)⟩, ⟨256, true, (132739/1000000)⟩, ⟨268, true, (24619/250000)⟩, ⟨89, true, (31239/100000)⟩, ⟨167, true, (25317/200000)⟩, ⟨17, true, (15341/100000)⟩, ⟨168, true, (53319/500000)⟩, ⟨367, true, (7281/62500)⟩, ⟨169, true, (4733/40000)⟩, ⟨237, true, (7243/50000)⟩, ⟨358, true, (103719/1000000)⟩, ⟨149, true, (130813/1000000)⟩, ⟨139, true, (7221/31250)⟩, ⟨259, true, (17613/100000)⟩, ⟨157, true, (133913/1000000)⟩, ⟨59, true, (59019/500000)⟩, ⟨57, true, (13107/100000)⟩, ⟨247, true, (65997/500000)⟩, ⟨347, true, (125957/1000000)⟩, ⟨138, true, (135843/1000000)⟩, ⟨234, true, (67357/500000)⟩, ⟨246, true, (24021/125000)⟩, ⟨56, true, (63073/500000)⟩, ⟨589, false, (17688327507/31250000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨349, false, (176371061917/250000000000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨123, false, (146951605801/250000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨14, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨27, false, (63228504399/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74289/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 81, 83, 84, 85, 86, 88, 89, 90, 91, 93, 96, 97, 99, 101, 102, 103, 104, 105, 106, 108, 111, 112, 113, 115, 117, 119, 122, 123, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [78, 13, 49, 87, 5, 59, 28], ⟨79, true, (2551/20000)⟩⟩, ⟨.polynomial 32, [23, 11, 69, 71, 78, 58, 36], ⟨369, true, (34691/200000)⟩⟩, ⟨.polynomial 33, [77, 51, 15, 2, 74, 58, 36], ⟨178, true, (27593/200000)⟩⟩, ⟨.polynomial 34, [71, 52, 24, 58, 70, 53, 31], ⟨379, true, (26203/250000)⟩⟩, ⟨.polynomial 35, [95, 90, 27], ⟨24, true, (47271/125000)⟩⟩, ⟨.polynomial 36, [96, 29, 8], ⟨25, true, (70377/200000)⟩⟩, ⟨.polynomial 37, [50, 24, 71], ⟨37, false, (323147/500000)⟩⟩, ⟨.polynomial 38, [95, 88, 16], ⟨37, true, (9453/31250)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (9453/31250)⟩, ⟨37, false, (323147/500000)⟩, ⟨25, true, (70377/200000)⟩, ⟨24, true, (47271/125000)⟩, ⟨379, true, (26203/250000)⟩, ⟨178, true, (27593/200000)⟩, ⟨369, true, (34691/200000)⟩, ⟨79, true, (2551/20000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [93, 26, 70], ⟨45, true, (31707/100000)⟩⟩, ⟨.polynomial 40, [94, 16, 68], ⟨14, true, (33941/100000)⟩⟩, ⟨.polynomial 41, [96, 90, 12], ⟨48, true, (352097/1000000)⟩⟩, ⟨.polynomial 42, [96, 10, 66], ⟨49, true, (6271/20000)⟩⟩, ⟨.polynomial 43, [95, 92, 20], ⟨18, true, (146319/500000)⟩⟩, ⟨.polynomial 44, [94, 93, 14], ⟨78, true, (61727/200000)⟩⟩, ⟨.polynomial 45, [25, 88, 79], ⟨235, true, (16543/50000)⟩⟩, ⟨.polynomial 46, [50, 34, 74], ⟨127, false, (156607/250000)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (156607/250000)⟩, ⟨235, true, (16543/50000)⟩, ⟨78, true, (61727/200000)⟩, ⟨18, true, (146319/500000)⟩, ⟨49, true, (6271/20000)⟩, ⟨48, true, (352097/1000000)⟩, ⟨14, true, (33941/100000)⟩, ⟨45, true, (31707/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [90, 16, 69], ⟨258, true, (319857/1000000)⟩⟩, ⟨.polynomial 48, [90, 88, 23], ⟨127, true, (62517/200000)⟩⟩, ⟨.polynomial 49, [91, 22, 26], ⟨128, true, (149057/500000)⟩⟩, ⟨.polynomial 50, [92, 89, 29], ⟨129, true, (12173/40000)⟩⟩, ⟨.polynomial 51, [40, 16, 75], ⟨349, true, (323769/1000000)⟩⟩, ⟨.polynomial 52, [86, 17, 73], ⟨359, true, (72703/250000)⟩⟩, ⟨.polynomial 53, [81, 80, 28], ⟨146, true, (62517/200000)⟩⟩, ⟨.polynomial 54, [9, 70], ⟨278, true, (39007/250000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (39007/250000)⟩, ⟨146, true, (62517/200000)⟩, ⟨359, true, (72703/250000)⟩, ⟨349, true, (323769/1000000)⟩, ⟨129, true, (12173/40000)⟩, ⟨128, true, (149057/500000)⟩, ⟨127, true, (62517/200000)⟩, ⟨258, true, (319857/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [14, 67], ⟨15, true, (8567/62500)⟩⟩, ⟨.polynomial 56, [10, 61], ⟨234, true, (13989/100000)⟩⟩, ⟨.polynomial 57, [6, 10], ⟨179, true, (117973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [74, 98, 108, 118, 109, 7, 0], ⟨169, true, (27289/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 98, 107, 119, 117, 13, 6], ⟨356, true, (374067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [75, 99, 108, 120, 21, 40, 25], ⟨367, true, (74733/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [76, 100, 109, 121, 114, 13, 81], ⟨568, true, (2917/8000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [77, 101, 110, 122, 17, 7, 80], ⟨678, true, (72671/500000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (72671/500000)⟩, ⟨568, true, (2917/8000)⟩, ⟨367, true, (74733/500000)⟩, ⟨356, true, (374067/1000000)⟩, ⟨169, true, (27289/200000)⟩, ⟨179, true, (117973/1000000)⟩, ⟨234, true, (13989/100000)⟩, ⟨15, true, (8567/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 3, 56, 120, 21, 99, 93], ⟨468, true, (40871/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 98, 51, 25, 22, 100, 94], ⟨478, true, (30171/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [27, 4, 115, 122, 9, 100, 50], ⟨156, true, (99279/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [77, 94, 42, 120, 30, 110], ⟨247, true, (139003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [77, 3, 116, 122, 27, 120], ⟨56, true, (65541/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 6, 117, 0, 130, 22, 113], ⟨236, true, (59273/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [78, 91, 24, 56, 131, 23, 114], ⟨237, true, (8889/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [77, 104, 113, 0, 132, 83], ⟨37, false, (623347/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, false, (623347/1000000)⟩, ⟨237, true, (8889/50000)⟩, ⟨236, true, (59273/500000)⟩, ⟨56, true, (65541/500000)⟩, ⟨247, true, (139003/1000000)⟩, ⟨156, true, (99279/500000)⟩, ⟨478, true, (30171/250000)⟩, ⟨468, true, (40871/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, false, (623347/1000000)⟩, ⟨237, true, (8889/50000)⟩, ⟨236, true, (59273/500000)⟩, ⟨56, true, (65541/500000)⟩, ⟨247, true, (139003/1000000)⟩, ⟨156, true, (99279/500000)⟩, ⟨478, true, (30171/250000)⟩, ⟨468, true, (40871/200000)⟩, ⟨678, true, (72671/500000)⟩, ⟨356, true, (374067/1000000)⟩, ⟨169, true, (27289/200000)⟩, ⟨234, true, (13989/100000)⟩, ⟨15, true, (8567/62500)⟩, ⟨146, true, (62517/200000)⟩, ⟨359, true, (72703/250000)⟩, ⟨349, true, (323769/1000000)⟩, ⟨129, true, (12173/40000)⟩, ⟨128, true, (149057/500000)⟩, ⟨127, true, (62517/200000)⟩, ⟨18, true, (146319/500000)⟩, ⟨49, true, (6271/20000)⟩, ⟨14, true, (33941/100000)⟩, ⟨25, true, (70377/200000)⟩, ⟨24, true, (47271/125000)⟩, ⟨379, true, (26203/250000)⟩, ⟨178, true, (27593/200000)⟩, ⟨369, true, (34691/200000)⟩, ⟨256, true, (132739/1000000)⟩, ⟨168, true, (53319/500000)⟩, ⟨358, true, (103719/1000000)⟩, ⟨149, true, (130813/1000000)⟩, ⟨139, true, (7221/31250)⟩, ⟨259, true, (17613/100000)⟩, ⟨157, true, (133913/1000000)⟩, ⟨59, true, (59019/500000)⟩, ⟨347, true, (125957/1000000)⟩, ⟨138, true, (135843/1000000)⟩, ⟨246, true, (24021/125000)⟩, ⟨589, false, (17688327507/31250000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨349, false, (176371061917/250000000000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨123, false, (146951605801/250000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74289/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 27, 28, 30, 34, 35, 36, 37, 38, 43, 48, 52, 53, 54, 55, 56, 57, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 120, 121, 122, 125, 126, 128, 129, 130, 131, 132, 133] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [51, 73, 80, 1, 22, 89], ⟨57, true, (140889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [52, 74, 81, 2, 17, 32, 64], ⟨179, true, (70033/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 74, 81, 4, 34, 16, 65], ⟨569, true, (137449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [52, 73, 83, 7, 93, 23, 37], ⟨79, true, (174183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [53, 74, 84, 8, 82, 69, 1], ⟨679, true, (132759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 18, 84, 42, 87, 80, 41], ⟨368, true, (102669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 73, 24, 10, 38, 74, 69], ⟨579, true, (319/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [52, 17, 85, 86, 18, 83, 22], ⟨346, true, (126059/500000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (126059/500000)⟩, ⟨579, true, (319/3125)⟩, ⟨368, true, (102669/1000000)⟩, ⟨679, true, (132759/1000000)⟩, ⟨79, true, (174183/1000000)⟩, ⟨569, true, (137449/1000000)⟩, ⟨179, true, (70033/500000)⟩, ⟨57, true, (140889/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [53, 18, 86, 87, 56, 38], ⟨146, false, (104283/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [54, 19, 87, 88, 89, 42, 2], ⟨567, true, (101997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [54, 74, 34, 45, 12, 47, 88], ⟨267, true, (1111/10000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 75, 35, 46, 83, 24, 21], ⟨167, true, (133379/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 0, 78, 79, 87, 48, 6], ⟨378, true, (51183/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [54, 38, 19, 80, 81, 76, 74], ⟨579, true, (58557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [54, 74, 78, 20, 35, 33, 99], ⟨17, true, (165181/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [55, 75, 79, 21, 96, 32, 31], ⟨127, true, (181741/500000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (181741/500000)⟩, ⟨17, true, (165181/1000000)⟩, ⟨579, true, (58557/500000)⟩, ⟨378, true, (51183/500000)⟩, ⟨167, true, (133379/1000000)⟩, ⟨267, true, (1111/10000)⟩, ⟨567, true, (101997/1000000)⟩, ⟨146, false, (104283/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 76, 80, 22, 29, 44, 26], ⟨167, true, (9139/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [55, 77, 3, 79, 26, 11, 43], ⟨367, true, (15889/100000)⟩⟩, ⟨.polynomial 58, [99, 63], ⟨249, true, (83221/200000)⟩⟩, ⟨.polynomial 59, [103, 9], ⟨35, true, (701847/1000000)⟩⟩, ⟨.polynomial 60, [104, 10], ⟨58, true, (701847/1000000)⟩⟩, ⟨.polynomial 61, [10, 87], ⟨124, true, (14219/20000)⟩⟩, ⟨.polynomial 62, [113, 25, 49], ⟨25, true, (356821/1000000)⟩⟩, ⟨.polynomial 63, [111, 110, 15], ⟨34, true, (219059/500000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (219059/500000)⟩, ⟨25, true, (356821/1000000)⟩, ⟨124, true, (14219/20000)⟩, ⟨58, true, (701847/1000000)⟩, ⟨35, true, (701847/1000000)⟩, ⟨249, true, (83221/200000)⟩, ⟨367, true, (15889/100000)⟩, ⟨167, true, (9139/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨34, true, (219059/500000)⟩, ⟨25, true, (356821/1000000)⟩, ⟨124, true, (14219/20000)⟩, ⟨58, true, (701847/1000000)⟩, ⟨35, true, (701847/1000000)⟩, ⟨249, true, (83221/200000)⟩, ⟨367, true, (15889/100000)⟩, ⟨167, true, (9139/62500)⟩, ⟨127, true, (181741/500000)⟩, ⟨17, true, (165181/1000000)⟩, ⟨579, true, (58557/500000)⟩, ⟨378, true, (51183/500000)⟩, ⟨146, false, (104283/200000)⟩, ⟨368, true, (102669/1000000)⟩, ⟨679, true, (132759/1000000)⟩, ⟨79, true, (174183/1000000)⟩, ⟨179, true, (70033/500000)⟩, ⟨57, true, (140889/1000000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨237, true, (8889/50000)⟩, ⟨236, true, (59273/500000)⟩, ⟨156, true, (99279/500000)⟩, ⟨478, true, (30171/250000)⟩, ⟨468, true, (40871/200000)⟩, ⟨678, true, (72671/500000)⟩, ⟨169, true, (27289/200000)⟩, ⟨15, true, (8567/62500)⟩, ⟨18, true, (146319/500000)⟩, ⟨24, true, (47271/125000)⟩, ⟨379, true, (26203/250000)⟩, ⟨256, true, (132739/1000000)⟩, ⟨358, true, (103719/1000000)⟩, ⟨149, true, (130813/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74289/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 34, 36, 43, 47, 48, 51, 53, 54, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 115, 116, 117] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [76, 73, 6], ⟨37, true, (34489/100000)⟩⟩, ⟨.polynomial 65, [75, 18, 61], ⟨45, true, (326889/1000000)⟩⟩, ⟨.polynomial 66, [76, 11, 59], ⟨14, true, (351181/1000000)⟩⟩, ⟨.polynomial 67, [78, 75, 26], ⟨48, true, (78071/200000)⟩⟩, ⟨.polynomial 68, [78, 19, 59], ⟨49, true, (360183/1000000)⟩⟩, ⟨.polynomial 69, [78, 77, 29], ⟨78, true, (165671/500000)⟩⟩, ⟨.polynomial 70, [25, 76, 69], ⟨235, true, (18189/50000)⟩⟩, ⟨.polynomial 71, [27, 76, 69], ⟨123, true, (152273/500000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (152273/500000)⟩, ⟨235, true, (18189/50000)⟩, ⟨78, true, (165671/500000)⟩, ⟨49, true, (360183/1000000)⟩, ⟨48, true, (78071/200000)⟩, ⟨14, true, (351181/1000000)⟩, ⟨45, true, (326889/1000000)⟩, ⟨37, true, (34489/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [38, 77, 29], ⟨125, true, (424297/1000000)⟩⟩, ⟨.polynomial 73, [78, 77, 34], ⟨129, true, (64489/200000)⟩⟩, ⟨.polynomial 74, [73, 39, 20], ⟨359, true, (157463/500000)⟩⟩, ⟨.polynomial 75, [68, 67, 18], ⟨146, true, (5191/15625)⟩⟩, ⟨.polynomial 76, [68, 67, 26], ⟨469, true, (318759/1000000)⟩⟩, ⟨.polynomial 77, [66, 23, 65], ⟨589, true, (151557/500000)⟩⟩, ⟨.polynomial 1, [12, 86, 89, 17, 60], ⟨56, true, (33343/250000)⟩⟩, ⟨.polynomial 2, [17, 83, 20, 84, 53], ⟨246, true, (101419/500000)⟩⟩]
def state13 : List Endpoint := [⟨246, true, (101419/500000)⟩, ⟨56, true, (33343/250000)⟩, ⟨589, true, (151557/500000)⟩, ⟨469, true, (318759/1000000)⟩, ⟨146, true, (5191/15625)⟩, ⟨359, true, (157463/500000)⟩, ⟨129, true, (64489/200000)⟩, ⟨125, true, (424297/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [95, 47, 20, 87, 59], ⟨38, true, (27129/250000)⟩⟩, ⟨.polynomial 4, [9, 82, 88, 83, 61], ⟨138, true, (27977/200000)⟩⟩, ⟨.polynomial 6, [20, 74, 2, 75, 30], ⟨247, true, (162983/1000000)⟩⟩, ⟨.polynomial 7, [20, 82, 23, 89, 62], ⟨57, true, (142611/1000000)⟩⟩, ⟨.polynomial 8, [46, 6, 23, 74, 53], ⟨59, true, (132479/1000000)⟩⟩, ⟨.polynomial 78, [13, 53, 11, 87, 62], ⟨139, true, (66573/250000)⟩⟩, ⟨.polynomial 13, [24, 76, 12, 83, 61], ⟨149, true, (5629/40000)⟩⟩, ⟨.polynomial 14, [6, 82, 26, 88, 69], ⟨358, true, (105061/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (105061/1000000)⟩, ⟨149, true, (5629/40000)⟩, ⟨139, true, (66573/250000)⟩, ⟨59, true, (132479/1000000)⟩, ⟨57, true, (142611/1000000)⟩, ⟨247, true, (162983/1000000)⟩, ⟨138, true, (27977/200000)⟩, ⟨38, true, (27129/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [17, 98, 87, 52, 94, 24, 71], ⟨237, true, (89977/500000)⟩⟩, ⟨.polynomial 17, [94, 20, 93, 22, 15, 100, 76], ⟨169, true, (36537/250000)⟩⟩, ⟨.polynomial 19, [88, 29, 39, 52, 8, 11, 74], ⟨168, true, (56299/500000)⟩⟩, ⟨.polynomial 20, [24, 97, 84, 28, 101, 18, 69], ⟨17, true, (178339/1000000)⟩⟩, ⟨.polynomial 79, [103, 18, 15, 106, 23, 97, 69], ⟨69, true, (5469/50000)⟩⟩, ⟨.polynomial 25, [5, 106, 32, 49, 12, 59, 77], ⟨268, true, (123369/1000000)⟩⟩, ⟨.polynomial 26, [94, 98, 84, 50, 19, 99, 66], ⟨256, true, (141327/1000000)⟩⟩, ⟨.polynomial 80, [85, 6, 9, 101, 20, 39, 68], ⟨279, true, (179201/1000000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (179201/1000000)⟩, ⟨256, true, (141327/1000000)⟩, ⟨268, true, (123369/1000000)⟩, ⟨69, true, (5469/50000)⟩, ⟨17, true, (178339/1000000)⟩, ⟨168, true, (56299/500000)⟩, ⟨169, true, (36537/250000)⟩, ⟨237, true, (89977/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [34, 42, 9, 102, 22, 92, 72], ⟨157, true, (161391/1000000)⟩⟩, ⟨.polynomial 82, [112, 86, 26, 27, 34, 44, 81], ⟨278, true, (23799/125000)⟩⟩, ⟨.polynomial 33, [36, 86, 11, 0, 24, 56, 74], ⟨178, true, (84201/500000)⟩⟩, ⟨.polynomial 83, [61, 87, 62, 45, 38, 51, 68], ⟨79, true, (180233/1000000)⟩⟩, ⟨.polynomial 34, [102, 88, 18, 91, 101, 52, 71], ⟨379, true, (55719/500000)⟩⟩, ⟨.polynomial 84, [114, 8, 105], ⟨29, true, (14769/50000)⟩⟩, ⟨.polynomial 39, [112, 18, 98], ⟨45, true, (328611/1000000)⟩⟩, ⟨.polynomial 40, [113, 11, 96], ⟨14, true, (364339/1000000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (364339/1000000)⟩, ⟨45, true, (328611/1000000)⟩, ⟨29, true, (14769/50000)⟩, ⟨379, true, (55719/500000)⟩, ⟨79, true, (180233/1000000)⟩, ⟨178, true, (84201/500000)⟩, ⟨278, true, (23799/125000)⟩, ⟨157, true, (161391/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨14, true, (364339/1000000)⟩, ⟨45, true, (328611/1000000)⟩, ⟨29, true, (14769/50000)⟩, ⟨379, true, (55719/500000)⟩, ⟨79, true, (180233/1000000)⟩, ⟨178, true, (84201/500000)⟩, ⟨278, true, (23799/125000)⟩, ⟨157, true, (161391/1000000)⟩, ⟨279, true, (179201/1000000)⟩, ⟨256, true, (141327/1000000)⟩, ⟨268, true, (123369/1000000)⟩, ⟨69, true, (5469/50000)⟩, ⟨168, true, (56299/500000)⟩, ⟨169, true, (36537/250000)⟩, ⟨237, true, (89977/500000)⟩, ⟨358, true, (105061/1000000)⟩, ⟨149, true, (5629/40000)⟩, ⟨59, true, (132479/1000000)⟩, ⟨57, true, (142611/1000000)⟩, ⟨247, true, (162983/1000000)⟩, ⟨138, true, (27977/200000)⟩, ⟨246, true, (101419/500000)⟩, ⟨56, true, (33343/250000)⟩, ⟨589, true, (151557/500000)⟩, ⟨469, true, (318759/1000000)⟩, ⟨146, true, (5191/15625)⟩, ⟨78, true, (165671/500000)⟩, ⟨48, true, (78071/200000)⟩, ⟨37, true, (34489/100000)⟩, ⟨124, true, (14219/20000)⟩, ⟨58, true, (701847/1000000)⟩, ⟨35, true, (701847/1000000)⟩, ⟨167, true, (9139/62500)⟩, ⟨127, true, (181741/500000)⟩, ⟨579, true, (58557/500000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74289/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 34, 36, 39, 42, 43, 44, 47, 48, 50, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [77, 4, 58], ⟨49, true, (366233/1000000)⟩⟩, ⟨.polynomial 45, [15, 74, 67], ⟨235, true, (182977/500000)⟩⟩, ⟨.polynomial 85, [21, 10, 60], ⟨249, true, (27199/62500)⟩⟩, ⟨.polynomial 47, [76, 9, 59], ⟨258, true, (47049/125000)⟩⟩, ⟨.polynomial 49, [76, 14, 16], ⟨128, true, (328967/1000000)⟩⟩, ⟨.polynomial 50, [77, 76, 18], ⟨129, true, (83037/250000)⟩⟩, ⟨.polynomial 52, [72, 9, 40], ⟨359, true, (20097/62500)⟩⟩, ⟨.polynomial 55, [7, 57], ⟨15, true, (7357/50000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (7357/50000)⟩, ⟨359, true, (20097/62500)⟩, ⟨129, true, (83037/250000)⟩, ⟨128, true, (328967/1000000)⟩, ⟨258, true, (47049/125000)⟩, ⟨249, true, (27199/62500)⟩, ⟨235, true, (182977/500000)⟩, ⟨49, true, (366233/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 86, [41, 49], ⟨279, true, (179877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 80, 20, 89, 40, 7, 2], ⟨356, true, (402793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 81, 21, 90, 38, 24, 13], ⟨367, true, (21303/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [64, 82, 22, 91, 41, 7, 34], ⟨568, true, (197099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [65, 83, 23, 92, 38, 18, 67], ⟨678, true, (39821/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 3, 35, 92, 40, 81, 75], ⟨468, true, (230611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 80, 32, 42, 41, 82, 76], ⟨478, true, (31193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [50, 4, 91, 94, 7, 82, 22], ⟨156, true, (5339/25000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (5339/25000)⟩, ⟨478, true, (31193/250000)⟩, ⟨468, true, (230611/1000000)⟩, ⟨678, true, (39821/250000)⟩, ⟨568, true, (197099/500000)⟩, ⟨367, true, (21303/125000)⟩, ⟨356, true, (402793/1000000)⟩, ⟨279, true, (179877/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [51, 5, 92, 95, 33, 9, 50], ⟨569, true, (30363/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [66, 3, 92, 95, 18, 47], ⟨56, true, (33399/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [67, 4, 93, 96, 69, 88, 33], ⟨356, false, (38391/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 7, 94, 1, 101, 17, 93], ⟨236, true, (24463/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 76, 46, 38, 102, 18, 94], ⟨237, true, (98723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [66, 84, 94, 40, 23, 20, 38], ⟨79, true, (194953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 85, 95, 41, 93, 46, 5], ⟨679, true, (144791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 48, 95, 44, 97, 91, 43], ⟨368, true, (104169/1000000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (104169/1000000)⟩, ⟨679, true, (144791/1000000)⟩, ⟨79, true, (194953/1000000)⟩, ⟨237, true, (98723/500000)⟩, ⟨236, true, (24463/200000)⟩, ⟨356, false, (38391/62500)⟩, ⟨56, true, (33399/250000)⟩, ⟨569, true, (30363/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [65, 37, 95, 96, 53, 21], ⟨246, true, (3223/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [66, 38, 96, 97, 69, 41], ⟨146, false, (519631/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [67, 39, 97, 98, 99, 33, 60], ⟨567, true, (6853/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 16, 93, 58, 9], ⟨57, true, (14551/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 60, 87, 88, 57, 3], ⟨247, true, (82079/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 61, 88, 89, 72, 23, 100], ⟨279, false, (42651/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 62, 89, 90, 98, 50, 6], ⟨378, true, (10339/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [69, 36, 16, 91, 92, 88, 54], ⟨579, true, (1503/12500)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (1503/12500)⟩, ⟨378, true, (10339/100000)⟩, ⟨279, false, (42651/100000)⟩, ⟨247, true, (82079/500000)⟩, ⟨57, true, (14551/100000)⟩, ⟨567, true, (6853/62500)⟩, ⟨146, false, (519631/1000000)⟩, ⟨246, true, (3223/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨579, true, (1503/12500)⟩, ⟨378, true, (10339/100000)⟩, ⟨279, false, (42651/100000)⟩, ⟨247, true, (82079/500000)⟩, ⟨57, true, (14551/100000)⟩, ⟨567, true, (6853/62500)⟩, ⟨146, false, (519631/1000000)⟩, ⟨246, true, (3223/15625)⟩, ⟨368, true, (104169/1000000)⟩, ⟨679, true, (144791/1000000)⟩, ⟨79, true, (194953/1000000)⟩, ⟨237, true, (98723/500000)⟩, ⟨236, true, (24463/200000)⟩, ⟨356, false, (38391/62500)⟩, ⟨56, true, (33399/250000)⟩, ⟨156, true, (5339/25000)⟩, ⟨478, true, (31193/250000)⟩, ⟨468, true, (230611/1000000)⟩, ⟨678, true, (39821/250000)⟩, ⟨367, true, (21303/125000)⟩, ⟨279, true, (179877/1000000)⟩, ⟨15, true, (7357/50000)⟩, ⟨129, true, (83037/250000)⟩, ⟨128, true, (328967/1000000)⟩, ⟨14, true, (364339/1000000)⟩, ⟨379, true, (55719/500000)⟩, ⟨256, true, (141327/1000000)⟩, ⟨268, true, (123369/1000000)⟩, ⟨168, true, (56299/500000)⟩, ⟨169, true, (36537/250000)⟩, ⟨358, true, (105061/1000000)⟩, ⟨149, true, (5629/40000)⟩, ⟨146, true, (5191/15625)⟩, ⟨124, true, (14219/20000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74289/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 26, 27, 32, 35, 41, 42, 44, 45, 47, 48, 57, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [36, 54, 57, 16, 33, 23, 22], ⟨127, true, (24467/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [37, 55, 58, 17, 8, 28, 71], ⟨267, true, (29061/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [38, 56, 59, 18, 34, 30, 31], ⟨167, true, (155423/1000000)⟩⟩, ⟨.polynomial 59, [78, 8], ⟨35, true, (354749/500000)⟩⟩, ⟨.polynomial 60, [79, 9], ⟨58, true, (354749/500000)⟩⟩, ⟨.polynomial 61, [3, 63], ⟨124, true, (358047/500000)⟩⟩, ⟨.polynomial 62, [85, 20, 32], ⟨25, true, (367923/1000000)⟩⟩, ⟨.polynomial 64, [85, 82, 26], ⟨37, true, (44553/125000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (44553/125000)⟩, ⟨25, true, (367923/1000000)⟩, ⟨124, true, (358047/500000)⟩, ⟨58, true, (354749/500000)⟩, ⟨35, true, (354749/500000)⟩, ⟨167, true, (155423/1000000)⟩, ⟨267, true, (29061/250000)⟩, ⟨127, true, (24467/62500)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [84, 12, 70], ⟨45, true, (33151/100000)⟩⟩, ⟨.polynomial 67, [86, 83, 26], ⟨48, true, (416611/1000000)⟩⟩, ⟨.polynomial 68, [86, 20, 67], ⟨49, true, (380953/1000000)⟩⟩, ⟨.polynomial 69, [86, 85, 29], ⟨78, true, (86321/250000)⟩⟩, ⟨.polynomial 70, [23, 84, 77], ⟨235, true, (191723/500000)⟩⟩, ⟨.polynomial 71, [25, 84, 77], ⟨123, true, (61663/200000)⟩⟩, ⟨.polynomial 87, [17, 34, 71], ⟨249, true, (87407/200000)⟩⟩, ⟨.polynomial 72, [41, 86, 30], ⟨125, true, (447887/1000000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (447887/1000000)⟩, ⟨249, true, (87407/200000)⟩, ⟨123, true, (61663/200000)⟩, ⟨235, true, (191723/500000)⟩, ⟨78, true, (86321/250000)⟩, ⟨49, true, (380953/1000000)⟩, ⟨48, true, (416611/1000000)⟩, ⟨45, true, (33151/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [81, 41, 16], ⟨359, true, (162339/500000)⟩⟩, ⟨.polynomial 75, [76, 75, 14], ⟨146, true, (341423/1000000)⟩⟩, ⟨.polynomial 76, [76, 75, 27], ⟨469, true, (330791/1000000)⟩⟩, ⟨.polynomial 77, [74, 19, 73], ⟨589, true, (957/3125)⟩⟩, ⟨.polynomial 1, [11, 94, 97, 15, 68], ⟨56, true, (33741/250000)⟩⟩, ⟨.polynomial 2, [15, 91, 6, 92, 61], ⟨246, true, (207531/1000000)⟩⟩, ⟨.polynomial 3, [103, 52, 18, 95, 67], ⟨38, true, (109727/1000000)⟩⟩, ⟨.polynomial 4, [9, 90, 96, 91, 69], ⟨138, true, (140481/1000000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (140481/1000000)⟩, ⟨38, true, (109727/1000000)⟩, ⟨246, true, (207531/1000000)⟩, ⟨56, true, (33741/250000)⟩, ⟨589, true, (957/3125)⟩, ⟨469, true, (330791/1000000)⟩, ⟨146, true, (341423/1000000)⟩, ⟨359, true, (162339/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [18, 82, 2, 83, 30], ⟨247, true, (20663/125000)⟩⟩, ⟨.polynomial 88, [21, 30, 4, 90, 38], ⟨57, true, (147083/1000000)⟩⟩, ⟨.polynomial 89, [0, 56, 21, 91, 76], ⟨578, true, (18713/200000)⟩⟩, ⟨.polynomial 8, [48, 7, 22, 83, 62], ⟨59, true, (137717/1000000)⟩⟩, ⟨.polynomial 78, [14, 59, 50, 96, 71], ⟨139, true, (138533/500000)⟩⟩, ⟨.polynomial 13, [23, 85, 51, 92, 70], ⟨149, true, (28619/200000)⟩⟩, ⟨.polynomial 14, [7, 91, 25, 97, 78], ⟨358, true, (10621/100000)⟩⟩, ⟨.polynomial 17, [102, 20, 101, 55, 53, 108, 84], ⟨169, true, (38079/250000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (38079/250000)⟩, ⟨358, true, (10621/100000)⟩, ⟨149, true, (28619/200000)⟩, ⟨139, true, (138533/500000)⟩, ⟨59, true, (137717/1000000)⟩, ⟨578, true, (18713/200000)⟩, ⟨57, true, (147083/1000000)⟩, ⟨247, true, (20663/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [96, 27, 40, 53, 8, 11, 82], ⟨168, true, (23041/200000)⟩⟩, ⟨.polynomial 20, [57, 105, 92, 26, 109, 17, 77], ⟨17, true, (46469/250000)⟩⟩, ⟨.polynomial 79, [111, 56, 15, 114, 23, 105, 77], ⟨69, true, (114023/1000000)⟩⟩, ⟨.polynomial 25, [4, 114, 30, 47, 12, 61, 85], ⟨268, true, (128873/1000000)⟩⟩, ⟨.polynomial 26, [102, 106, 92, 48, 19, 107, 74], ⟨256, true, (8951/62500)⟩⟩, ⟨.polynomial 80, [93, 48, 8, 109, 20, 36, 76], ⟨279, true, (3074/15625)⟩⟩, ⟨.polynomial 90, [94, 13, 8, 110, 98, 37, 40], ⟨145, true, (76303/500000)⟩⟩, ⟨.polynomial 81, [33, 39, 9, 111, 61, 101, 81], ⟨157, true, (83227/500000)⟩⟩]
def state25 : List Endpoint := [⟨157, true, (83227/500000)⟩, ⟨145, true, (76303/500000)⟩, ⟨279, true, (3074/15625)⟩, ⟨256, true, (8951/62500)⟩, ⟨268, true, (128873/1000000)⟩, ⟨69, true, (114023/1000000)⟩, ⟨17, true, (46469/250000)⟩, ⟨168, true, (23041/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨157, true, (83227/500000)⟩, ⟨145, true, (76303/500000)⟩, ⟨279, true, (3074/15625)⟩, ⟨256, true, (8951/62500)⟩, ⟨268, true, (128873/1000000)⟩, ⟨69, true, (114023/1000000)⟩, ⟨17, true, (46469/250000)⟩, ⟨168, true, (23041/200000)⟩, ⟨169, true, (38079/250000)⟩, ⟨358, true, (10621/100000)⟩, ⟨149, true, (28619/200000)⟩, ⟨59, true, (137717/1000000)⟩, ⟨578, true, (18713/200000)⟩, ⟨57, true, (147083/1000000)⟩, ⟨247, true, (20663/125000)⟩, ⟨138, true, (140481/1000000)⟩, ⟨38, true, (109727/1000000)⟩, ⟨246, true, (207531/1000000)⟩, ⟨56, true, (33741/250000)⟩, ⟨469, true, (330791/1000000)⟩, ⟨146, true, (341423/1000000)⟩, ⟨235, true, (191723/500000)⟩, ⟨78, true, (86321/250000)⟩, ⟨49, true, (380953/1000000)⟩, ⟨48, true, (416611/1000000)⟩, ⟨37, true, (44553/125000)⟩, ⟨25, true, (367923/1000000)⟩, ⟨124, true, (358047/500000)⟩, ⟨58, true, (354749/500000)⟩, ⟨35, true, (354749/500000)⟩, ⟨167, true, (155423/1000000)⟩, ⟨579, true, (1503/12500)⟩, ⟨378, true, (10339/100000)⟩, ⟨79, true, (194953/1000000)⟩, ⟨237, true, (98723/500000)⟩, ⟨478, true, (31193/250000)⟩, ⟨129, true, (83037/250000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 40, 41, 50, 51, 56, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 82, [82, 12, 21, 22, 26, 32, 53], ⟨278, true, (10291/50000)⟩⟩, ⟨.polynomial 33, [28, 58, 11, 0, 37, 36, 46], ⟨178, true, (4391/25000)⟩⟩, ⟨.polynomial 91, [31, 59, 11, 35, 18, 33, 52], ⟨379, true, (2307/20000)⟩⟩, ⟨.polynomial 84, [83, 8, 74], ⟨29, true, (300023/1000000)⟩⟩, ⟨.polynomial 39, [81, 17, 68], ⟨45, true, (333083/1000000)⟩⟩, ⟨.polynomial 40, [82, 11, 66], ⟨14, true, (92969/250000)⟩⟩, ⟨.polynomial 85, [20, 8, 65], ⟨249, true, (1422/3125)⟩⟩, ⟨.polynomial 47, [80, 6, 19], ⟨258, true, (78477/200000)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (78477/200000)⟩, ⟨249, true, (1422/3125)⟩, ⟨14, true, (92969/250000)⟩, ⟨45, true, (333083/1000000)⟩, ⟨29, true, (300023/1000000)⟩, ⟨379, true, (2307/20000)⟩, ⟨178, true, (4391/25000)⟩, ⟨278, true, (10291/50000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [80, 12, 15], ⟨128, true, (168539/500000)⟩⟩, ⟨.polynomial 50, [81, 80, 17], ⟨129, true, (84579/250000)⟩⟩, ⟨.polynomial 52, [76, 7, 41], ⟨359, true, (32859/100000)⟩⟩, ⟨.polynomial 92, [23, 42, 68], ⟨589, true, (61361/200000)⟩⟩, ⟨.polynomial 55, [6, 64], ⟨15, true, (18773/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 84, 18, 93, 42, 34, 2], ⟨356, true, (41277/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [69, 85, 19, 94, 39, 48, 11], ⟨367, true, (89769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [70, 86, 20, 95, 43, 7, 3], ⟨568, true, (402153/1000000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (402153/1000000)⟩, ⟨367, true, (89769/500000)⟩, ⟨356, true, (41277/100000)⟩, ⟨15, true, (18773/125000)⟩, ⟨589, true, (61361/200000)⟩, ⟨359, true, (32859/100000)⟩, ⟨129, true, (84579/250000)⟩, ⟨128, true, (168539/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [71, 87, 21, 96, 38, 15, 73], ⟨678, true, (166369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 3, 35, 96, 41, 85, 80], ⟨468, true, (30809/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 84, 31, 43, 42, 86, 81], ⟨478, true, (63789/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [72, 85, 32, 44, 47, 28], ⟨578, true, (93759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [57, 5, 96, 99, 7, 87, 20], ⟨156, true, (216451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [58, 6, 97, 100, 32, 10, 52], ⟨569, true, (78179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [73, 4, 97, 100, 17, 50], ⟨56, true, (135167/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [74, 5, 98, 101, 76, 93, 32], ⟨356, false, (614107/1000000)⟩⟩]
def state28 : List Endpoint := [⟨356, false, (614107/1000000)⟩, ⟨56, true, (135167/1000000)⟩, ⟨569, true, (78179/500000)⟩, ⟨156, true, (216451/1000000)⟩, ⟨578, true, (93759/1000000)⟩, ⟨478, true, (63789/500000)⟩, ⟨468, true, (30809/125000)⟩, ⟨678, true, (166369/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 8, 99, 1, 106, 45, 98], ⟨236, true, (62097/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 5, 47, 38, 107, 46, 99], ⟨237, true, (13051/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [73, 90, 99, 40, 22, 49, 37], ⟨79, true, (20159/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [74, 91, 100, 41, 98, 46, 5], ⟨679, true, (14819/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 48, 100, 45, 102, 96, 43], ⟨368, true, (104573/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [72, 37, 100, 101, 56, 22], ⟨246, true, (210771/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [73, 38, 101, 102, 76, 40], ⟨146, false, (129801/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [74, 39, 102, 103, 104, 31, 62], ⟨567, true, (55561/500000)⟩⟩]
def state29 : List Endpoint := [⟨567, true, (55561/500000)⟩, ⟨146, false, (129801/250000)⟩, ⟨246, true, (210771/1000000)⟩, ⟨368, true, (104573/1000000)⟩, ⟨679, true, (14819/100000)⟩, ⟨79, true, (20159/100000)⟩, ⟨237, true, (13051/62500)⟩, ⟨236, true, (62097/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨567, true, (55561/500000)⟩, ⟨146, false, (129801/250000)⟩, ⟨246, true, (210771/1000000)⟩, ⟨368, true, (104573/1000000)⟩, ⟨679, true, (14819/100000)⟩, ⟨79, true, (20159/100000)⟩, ⟨237, true, (13051/62500)⟩, ⟨236, true, (62097/500000)⟩, ⟨356, false, (614107/1000000)⟩, ⟨56, true, (135167/1000000)⟩, ⟨156, true, (216451/1000000)⟩, ⟨578, true, (93759/1000000)⟩, ⟨478, true, (63789/500000)⟩, ⟨468, true, (30809/125000)⟩, ⟨678, true, (166369/1000000)⟩, ⟨367, true, (89769/500000)⟩, ⟨15, true, (18773/125000)⟩, ⟨589, true, (61361/200000)⟩, ⟨129, true, (84579/250000)⟩, ⟨128, true, (168539/500000)⟩, ⟨14, true, (92969/250000)⟩, ⟨379, true, (2307/20000)⟩, ⟨178, true, (4391/25000)⟩, ⟨145, true, (76303/500000)⟩, ⟨279, true, (3074/15625)⟩, ⟨256, true, (8951/62500)⟩, ⟨268, true, (128873/1000000)⟩, ⟨168, true, (23041/200000)⟩, ⟨169, true, (38079/250000)⟩, ⟨358, true, (10621/100000)⟩, ⟨149, true, (28619/200000)⟩, ⟨138, true, (140481/1000000)⟩, ⟨38, true, (109727/1000000)⟩, ⟨146, true, (341423/1000000)⟩, ⟨124, true, (358047/500000)⟩, ⟨35, true, (354749/500000)⟩, ⟨167, true, (155423/1000000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 26, 29, 30, 33, 34, 35, 36, 39, 40, 41, 42, 47, 48, 52, 59, 61, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 15, 66, 35, 9], ⟨57, true, (37213/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 37, 61, 62, 35, 3], ⟨247, true, (8301/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 38, 62, 63, 47, 20, 73], ⟨279, false, (53139/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 39, 63, 64, 71, 34, 6], ⟨378, true, (103577/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [44, 26, 16, 65, 66, 62, 21], ⟨579, true, (120719/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [44, 62, 64, 17, 39, 24, 23], ⟨127, true, (398687/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [45, 63, 65, 18, 8, 32, 77], ⟨267, true, (117863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [46, 64, 66, 19, 40, 34, 35], ⟨167, true, (160051/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (160051/1000000)⟩, ⟨267, true, (117863/1000000)⟩, ⟨127, true, (398687/1000000)⟩, ⟨579, true, (120719/1000000)⟩, ⟨378, true, (103577/1000000)⟩, ⟨279, false, (53139/125000)⟩, ⟨247, true, (8301/50000)⟩, ⟨57, true, (37213/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [84, 8], ⟨35, true, (177743/250000)⟩⟩, ⟨.polynomial 60, [85, 9], ⟨58, true, (177743/250000)⟩⟩, ⟨.polynomial 61, [3, 70], ⟨124, true, (717713/1000000)⟩⟩, ⟨.polynomial 62, [90, 20, 36], ⟨25, true, (371383/1000000)⟩⟩, ⟨.polynomial 65, [89, 11, 76], ⟨45, true, (83713/250000)⟩⟩, ⟨.polynomial 67, [91, 88, 26], ⟨48, true, (54059/125000)⟩⟩, ⟨.polynomial 68, [91, 19, 73], ⟨49, true, (38759/100000)⟩⟩, ⟨.polynomial 69, [91, 90, 29], ⟨78, true, (352369/1000000)⟩⟩]
def state31 : List Endpoint := [⟨78, true, (352369/1000000)⟩, ⟨49, true, (38759/100000)⟩, ⟨48, true, (54059/125000)⟩, ⟨45, true, (83713/250000)⟩, ⟨25, true, (371383/1000000)⟩, ⟨124, true, (717713/1000000)⟩, ⟨58, true, (177743/250000)⟩, ⟨35, true, (177743/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [22, 89, 82], ⟨235, true, (6169/15625)⟩⟩, ⟨.polynomial 71, [24, 89, 82], ⟨123, true, (155097/500000)⟩⟩, ⟨.polynomial 87, [16, 42, 77], ⟨249, true, (113939/250000)⟩⟩, ⟨.polynomial 72, [44, 91, 29], ⟨125, true, (452667/1000000)⟩⟩, ⟨.polynomial 74, [86, 41, 15], ⟨359, true, (329069/1000000)⟩⟩, ⟨.polynomial 75, [82, 81, 13], ⟨146, true, (346051/1000000)⟩⟩, ⟨.polynomial 76, [82, 81, 26], ⟨469, true, (33419/100000)⟩⟩, ⟨.polynomial 77, [34, 18, 80], ⟨589, true, (153739/500000)⟩⟩]
def state32 : List Endpoint := [⟨589, true, (153739/500000)⟩, ⟨469, true, (33419/100000)⟩, ⟨146, true, (346051/1000000)⟩, ⟨359, true, (329069/1000000)⟩, ⟨125, true, (452667/1000000)⟩, ⟨249, true, (113939/250000)⟩, ⟨123, true, (155097/500000)⟩, ⟨235, true, (6169/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 93, [15, 99, 56, 33, 74], ⟨36, true, (93487/1000000)⟩⟩, ⟨.polynomial 1, [12, 100, 103, 15, 76], ⟨56, true, (33897/250000)⟩⟩, ⟨.polynomial 2, [15, 97, 7, 98, 69], ⟨246, true, (26399/125000)⟩⟩, ⟨.polynomial 3, [108, 56, 18, 101, 75], ⟨38, true, (344/3125)⟩⟩, ⟨.polynomial 4, [10, 96, 102, 97, 77], ⟨138, true, (70389/500000)⟩⟩, ⟨.polynomial 6, [18, 89, 2, 90, 30], ⟨247, true, (33277/200000)⟩⟩, ⟨.polynomial 88, [21, 30, 4, 96, 38], ⟨57, true, (74591/500000)⟩⟩, ⟨.polynomial 89, [0, 60, 21, 97, 84], ⟨578, true, (94173/1000000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (94173/1000000)⟩, ⟨57, true, (74591/500000)⟩, ⟨247, true, (33277/200000)⟩, ⟨138, true, (70389/500000)⟩, ⟨38, true, (344/3125)⟩, ⟨246, true, (26399/125000)⟩, ⟨56, true, (33897/250000)⟩, ⟨36, true, (93487/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 8, [48, 8, 22, 90, 70], ⟨59, true, (69637/500000)⟩⟩, ⟨.polynomial 78, [15, 63, 51, 102, 79], ⟨139, true, (282439/1000000)⟩⟩, ⟨.polynomial 13, [23, 92, 52, 57, 78], ⟨149, true, (73047/500000)⟩⟩, ⟨.polynomial 14, [7, 98, 25, 103, 86], ⟨358, true, (106447/1000000)⟩⟩, ⟨.polynomial 17, [108, 21, 107, 56, 54, 114, 92], ⟨169, true, (19399/125000)⟩⟩, ⟨.polynomial 19, [102, 27, 40, 53, 8, 11, 90], ⟨168, true, (115943/1000000)⟩⟩, ⟨.polynomial 20, [58, 111, 99, 26, 115, 18, 85], ⟨17, true, (188361/1000000)⟩⟩, ⟨.polynomial 79, [117, 57, 16, 119, 24, 111, 85], ⟨69, true, (115793/1000000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (115793/1000000)⟩, ⟨17, true, (188361/1000000)⟩, ⟨168, true, (115943/1000000)⟩, ⟨169, true, (19399/125000)⟩, ⟨358, true, (106447/1000000)⟩, ⟨149, true, (73047/500000)⟩, ⟨139, true, (282439/1000000)⟩, ⟨59, true, (69637/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨69, true, (115793/1000000)⟩, ⟨17, true, (188361/1000000)⟩, ⟨168, true, (115943/1000000)⟩, ⟨169, true, (19399/125000)⟩, ⟨358, true, (106447/1000000)⟩, ⟨149, true, (73047/500000)⟩, ⟨139, true, (282439/1000000)⟩, ⟨59, true, (69637/500000)⟩, ⟨578, true, (94173/1000000)⟩, ⟨57, true, (74591/500000)⟩, ⟨247, true, (33277/200000)⟩, ⟨138, true, (70389/500000)⟩, ⟨38, true, (344/3125)⟩, ⟨246, true, (26399/125000)⟩, ⟨56, true, (33897/250000)⟩, ⟨36, true, (93487/1000000)⟩, ⟨469, true, (33419/100000)⟩, ⟨146, true, (346051/1000000)⟩, ⟨359, true, (329069/1000000)⟩, ⟨235, true, (6169/15625)⟩, ⟨78, true, (352369/1000000)⟩, ⟨49, true, (38759/100000)⟩, ⟨48, true, (54059/125000)⟩, ⟨25, true, (371383/1000000)⟩, ⟨124, true, (717713/1000000)⟩, ⟨58, true, (177743/250000)⟩, ⟨35, true, (177743/250000)⟩, ⟨167, true, (160051/1000000)⟩, ⟨127, true, (398687/1000000)⟩, ⟨579, true, (120719/1000000)⟩, ⟨378, true, (103577/1000000)⟩, ⟨279, false, (53139/125000)⟩, ⟨79, true, (20159/100000)⟩, ⟨237, true, (13051/62500)⟩, ⟨236, true, (62097/500000)⟩, ⟨478, true, (63789/500000)⟩, ⟨367, true, (89769/500000)⟩, ⟨129, true, (84579/250000)⟩, ⟨256, true, (8951/62500)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 45, 46, 47, 52, 55, 58, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [4, 81, 25, 34, 12, 38, 55], ⟨268, true, (130937/1000000)⟩⟩, ⟨.polynomial 26, [70, 74, 61, 35, 19, 75, 44], ⟨256, true, (36023/250000)⟩⟩, ⟨.polynomial 80, [62, 35, 8, 77, 20, 30, 46], ⟨279, true, (203227/1000000)⟩⟩, ⟨.polynomial 90, [63, 13, 8, 78, 67, 31, 34], ⟨145, true, (77789/500000)⟩⟩, ⟨.polynomial 81, [28, 33, 9, 79, 41, 70, 51], ⟨157, true, (168231/1000000)⟩⟩, ⟨.polynomial 82, [88, 13, 24, 25, 28, 35, 60], ⟨278, true, (2141/10000)⟩⟩, ⟨.polynomial 33, [30, 65, 11, 0, 43, 41, 53], ⟨178, true, (90181/500000)⟩⟩, ⟨.polynomial 91, [33, 66, 11, 39, 19, 36, 59], ⟨379, true, (116487/1000000)⟩⟩]
def state35 : List Endpoint := [⟨379, true, (116487/1000000)⟩, ⟨178, true, (90181/500000)⟩, ⟨278, true, (2141/10000)⟩, ⟨157, true, (168231/1000000)⟩, ⟨145, true, (77789/500000)⟩, ⟨279, true, (203227/1000000)⟩, ⟨256, true, (36023/250000)⟩, ⟨268, true, (130937/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 84, [89, 8, 81], ⟨29, true, (301793/1000000)⟩⟩, ⟨.polynomial 38, [24, 87, 45], ⟨37, true, (14641/40000)⟩⟩, ⟨.polynomial 39, [89, 19, 76], ⟨45, true, (167591/500000)⟩⟩, ⟨.polynomial 40, [90, 12, 74], ⟨14, true, (374361/1000000)⟩⟩, ⟨.polynomial 85, [22, 9, 73], ⟨249, true, (115653/250000)⟩⟩, ⟨.polynomial 47, [88, 7, 21], ⟨258, true, (401273/1000000)⟩⟩, ⟨.polynomial 49, [88, 13, 16], ⟨128, true, (8497/25000)⟩⟩, ⟨.polynomial 50, [89, 88, 18], ⟨129, true, (42649/125000)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (42649/125000)⟩, ⟨128, true, (8497/25000)⟩, ⟨258, true, (401273/1000000)⟩, ⟨249, true, (115653/250000)⟩, ⟨14, true, (374361/1000000)⟩, ⟨45, true, (167591/500000)⟩, ⟨37, true, (14641/40000)⟩, ⟨29, true, (301793/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 52, [84, 8, 45], ⟨359, true, (165103/500000)⟩⟩, ⟨.polynomial 92, [25, 46, 76], ⟨589, true, (76973/250000)⟩⟩, ⟨.polynomial 55, [6, 72], ⟨15, true, (151187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 92, 19, 100, 45, 38, 2], ⟨356, true, (416837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 93, 20, 101, 10, 53, 12], ⟨367, true, (184951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [78, 94, 21, 102, 46, 7, 3], ⟨568, true, (405443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [79, 95, 22, 103, 42, 16, 81], ⟨678, true, (4251/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 3, 37, 38, 45, 93, 88], ⟨468, true, (12779/50000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (12779/50000)⟩, ⟨678, true, (4251/25000)⟩, ⟨568, true, (405443/1000000)⟩, ⟨367, true, (184951/1000000)⟩, ⟨356, true, (416837/1000000)⟩, ⟨15, true, (151187/1000000)⟩, ⟨589, true, (76973/250000)⟩, ⟨359, true, (165103/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 92, 33, 14, 46, 94, 89], ⟨478, true, (129273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [80, 93, 34, 15, 50, 29], ⟨578, true, (94213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [65, 5, 104, 41, 7, 95, 21], ⟨156, true, (217433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [66, 6, 105, 42, 34, 10, 56], ⟨569, true, (78739/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [81, 4, 105, 108, 17, 53], ⟨56, true, (135631/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [82, 5, 106, 109, 84, 101, 33], ⟨356, false, (153519/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [82, 8, 107, 1, 113, 49, 106], ⟨236, true, (25083/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [83, 5, 51, 40, 114, 50, 107], ⟨237, true, (215819/1000000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (215819/1000000)⟩, ⟨236, true, (25083/200000)⟩, ⟨356, false, (153519/250000)⟩, ⟨56, true, (135631/1000000)⟩, ⟨569, true, (78739/500000)⟩, ⟨156, true, (217433/1000000)⟩, ⟨578, true, (94213/1000000)⟩, ⟨478, true, (129273/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [81, 98, 107, 42, 23, 53, 39], ⟨79, true, (203981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [82, 99, 108, 43, 106, 49, 5], ⟨679, true, (37289/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 51, 108, 47, 110, 104, 45], ⟨368, true, (104851/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [80, 38, 108, 109, 59, 22], ⟨246, true, (106213/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [81, 39, 109, 110, 84, 41], ⟨146, false, (64833/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [82, 40, 110, 111, 112, 32, 66], ⟨567, true, (13941/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 17, 106, 64, 9], ⟨57, true, (149667/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 66, 101, 102, 63, 3], ⟨247, true, (8339/50000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (8339/50000)⟩, ⟨57, true, (149667/1000000)⟩, ⟨567, true, (13941/125000)⟩, ⟨146, false, (64833/125000)⟩, ⟨246, true, (106213/500000)⟩, ⟨368, true, (104851/1000000)⟩, ⟨679, true, (37289/250000)⟩, ⟨79, true, (203981/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨247, true, (8339/50000)⟩, ⟨57, true, (149667/1000000)⟩, ⟨567, true, (13941/125000)⟩, ⟨146, false, (64833/125000)⟩, ⟨246, true, (106213/500000)⟩, ⟨368, true, (104851/1000000)⟩, ⟨679, true, (37289/250000)⟩, ⟨79, true, (203981/1000000)⟩, ⟨237, true, (215819/1000000)⟩, ⟨236, true, (25083/200000)⟩, ⟨356, false, (153519/250000)⟩, ⟨56, true, (135631/1000000)⟩, ⟨156, true, (217433/1000000)⟩, ⟨578, true, (94213/1000000)⟩, ⟨478, true, (129273/1000000)⟩, ⟨468, true, (12779/50000)⟩, ⟨678, true, (4251/25000)⟩, ⟨367, true, (184951/1000000)⟩, ⟨15, true, (151187/1000000)⟩, ⟨589, true, (76973/250000)⟩, ⟨129, true, (42649/125000)⟩, ⟨128, true, (8497/25000)⟩, ⟨14, true, (374361/1000000)⟩, ⟨379, true, (116487/1000000)⟩, ⟨178, true, (90181/500000)⟩, ⟨145, true, (77789/500000)⟩, ⟨279, true, (203227/1000000)⟩, ⟨256, true, (36023/250000)⟩, ⟨268, true, (130937/1000000)⟩, ⟨168, true, (115943/1000000)⟩, ⟨169, true, (19399/125000)⟩, ⟨358, true, (106447/1000000)⟩, ⟨149, true, (73047/500000)⟩, ⟨138, true, (70389/500000)⟩, ⟨38, true, (344/3125)⟩, ⟨146, true, (346051/1000000)⟩, ⟨124, true, (717713/1000000)⟩, ⟨167, true, (160051/1000000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 28, 32, 33, 36, 37, 38, 39, 42, 43, 44, 45, 51, 52, 57, 64, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 37, 61, 62, 46, 20, 72], ⟨279, false, (13257/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 38, 62, 63, 70, 34, 6], ⟨378, true, (103691/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [43, 26, 16, 64, 65, 61, 21], ⟨579, true, (6043/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [43, 61, 63, 17, 39, 24, 23], ⟨127, true, (401317/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [44, 62, 64, 18, 8, 32, 76], ⟨267, true, (23693/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [45, 63, 65, 19, 40, 34, 35], ⟨167, true, (20251/125000)⟩⟩, ⟨.polynomial 59, [83, 8], ⟨35, true, (355689/500000)⟩⟩, ⟨.polynomial 60, [84, 9], ⟨58, true, (355689/500000)⟩⟩]
def state40 : List Endpoint := [⟨58, true, (355689/500000)⟩, ⟨35, true, (355689/500000)⟩, ⟨167, true, (20251/125000)⟩, ⟨267, true, (23693/200000)⟩, ⟨127, true, (401317/1000000)⟩, ⟨579, true, (6043/50000)⟩, ⟨378, true, (103691/1000000)⟩, ⟨279, false, (13257/31250)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 61, [3, 69], ⟨124, true, (143663/200000)⟩⟩, ⟨.polynomial 62, [89, 20, 36], ⟨25, true, (372723/1000000)⟩⟩, ⟨.polynomial 65, [88, 11, 75], ⟨45, true, (335667/1000000)⟩⟩, ⟨.polynomial 67, [90, 87, 26], ⟨48, true, (22079/50000)⟩⟩, ⟨.polynomial 68, [90, 19, 72], ⟨49, true, (389981/1000000)⟩⟩, ⟨.polynomial 69, [90, 89, 29], ⟨78, true, (8901/25000)⟩⟩, ⟨.polynomial 70, [22, 88, 81], ⟨235, true, (401819/1000000)⟩⟩, ⟨.polynomial 71, [24, 88, 81], ⟨123, true, (62283/200000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (62283/200000)⟩, ⟨235, true, (401819/1000000)⟩, ⟨78, true, (8901/25000)⟩, ⟨49, true, (389981/1000000)⟩, ⟨48, true, (22079/50000)⟩, ⟨45, true, (335667/1000000)⟩, ⟨25, true, (372723/1000000)⟩, ⟨124, true, (143663/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 87, [16, 42, 76], ⟨249, true, (463007/1000000)⟩⟩, ⟨.polynomial 72, [44, 90, 29], ⟨125, true, (18181/40000)⟩⟩, ⟨.polynomial 74, [85, 41, 15], ⟨359, true, (330347/1000000)⟩⟩, ⟨.polynomial 75, [81, 80, 13], ⟨146, true, (43501/125000)⟩⟩, ⟨.polynomial 76, [81, 80, 26], ⟨469, true, (83789/250000)⟩⟩, ⟨.polynomial 77, [34, 18, 79], ⟨589, true, (308073/1000000)⟩⟩, ⟨.polynomial 93, [15, 98, 56, 33, 73], ⟨36, true, (18729/200000)⟩⟩, ⟨.polynomial 1, [12, 99, 102, 15, 75], ⟨56, true, (67873/500000)⟩⟩]
def state42 : List Endpoint := [⟨56, true, (67873/500000)⟩, ⟨36, true, (18729/200000)⟩, ⟨589, true, (308073/1000000)⟩, ⟨469, true, (83789/250000)⟩, ⟨146, true, (43501/125000)⟩, ⟨359, true, (330347/1000000)⟩, ⟨125, true, (18181/40000)⟩, ⟨249, true, (463007/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 2, [15, 96, 7, 97, 68], ⟨246, true, (42521/200000)⟩⟩, ⟨.polynomial 3, [107, 56, 18, 100, 74], ⟨38, true, (110167/1000000)⟩⟩, ⟨.polynomial 4, [10, 95, 101, 96, 76], ⟨138, true, (35243/250000)⟩⟩, ⟨.polynomial 6, [18, 88, 2, 89, 30], ⟨247, true, (4173/25000)⟩⟩, ⟨.polynomial 88, [21, 30, 4, 95, 38], ⟨57, true, (74879/500000)⟩⟩, ⟨.polynomial 89, [0, 60, 21, 96, 83], ⟨578, true, (94327/1000000)⟩⟩, ⟨.polynomial 8, [48, 8, 22, 89, 69], ⟨59, true, (27963/200000)⟩⟩, ⟨.polynomial 78, [15, 63, 51, 101, 78], ⟨139, true, (285699/1000000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (285699/1000000)⟩, ⟨59, true, (27963/200000)⟩, ⟨578, true, (94327/1000000)⟩, ⟨57, true, (74879/500000)⟩, ⟨247, true, (4173/25000)⟩, ⟨138, true, (35243/250000)⟩, ⟨38, true, (110167/1000000)⟩, ⟨246, true, (42521/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨139, true, (285699/1000000)⟩, ⟨59, true, (27963/200000)⟩, ⟨578, true, (94327/1000000)⟩, ⟨57, true, (74879/500000)⟩, ⟨247, true, (4173/25000)⟩, ⟨138, true, (35243/250000)⟩, ⟨38, true, (110167/1000000)⟩, ⟨246, true, (42521/200000)⟩, ⟨56, true, (67873/500000)⟩, ⟨36, true, (18729/200000)⟩, ⟨469, true, (83789/250000)⟩, ⟨146, true, (43501/125000)⟩, ⟨359, true, (330347/1000000)⟩, ⟨125, true, (18181/40000)⟩, ⟨235, true, (401819/1000000)⟩, ⟨78, true, (8901/25000)⟩, ⟨49, true, (389981/1000000)⟩, ⟨48, true, (22079/50000)⟩, ⟨25, true, (372723/1000000)⟩, ⟨124, true, (143663/200000)⟩, ⟨58, true, (355689/500000)⟩, ⟨35, true, (355689/500000)⟩, ⟨167, true, (20251/125000)⟩, ⟨127, true, (401317/1000000)⟩, ⟨579, true, (6043/50000)⟩, ⟨378, true, (103691/1000000)⟩, ⟨279, false, (13257/31250)⟩, ⟨368, true, (104851/1000000)⟩, ⟨79, true, (203981/1000000)⟩, ⟨237, true, (215819/1000000)⟩, ⟨236, true, (25083/200000)⟩, ⟨478, true, (129273/1000000)⟩, ⟨367, true, (184951/1000000)⟩, ⟨15, true, (151187/1000000)⟩, ⟨129, true, (42649/125000)⟩, ⟨14, true, (374361/1000000)⟩, ⟨145, true, (77789/500000)⟩, ⟨256, true, (36023/250000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 37, 39, 40, 41, 46, 49, 50, 52, 54, 57, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 13, [19, 59, 34, 36, 45], ⟨149, true, (36989/250000)⟩⟩, ⟨.polynomial 14, [7, 65, 21, 70, 53], ⟨358, true, (106511/1000000)⟩⟩, ⟨.polynomial 17, [75, 18, 74, 37, 36, 81, 59], ⟨169, true, (2442/15625)⟩⟩, ⟨.polynomial 19, [69, 23, 30, 36, 8, 11, 57], ⟨168, true, (116211/1000000)⟩⟩, ⟨.polynomial 20, [39, 78, 66, 22, 82, 17, 52], ⟨17, true, (23657/125000)⟩⟩, ⟨.polynomial 79, [84, 39, 15, 86, 21, 78, 52], ⟨69, true, (58237/500000)⟩⟩, ⟨.polynomial 25, [4, 86, 26, 36, 12, 43, 60], ⟨268, true, (1057/8000)⟩⟩, ⟨.polynomial 26, [75, 79, 66, 37, 19, 80, 49], ⟨256, true, (144441/1000000)⟩⟩]
def state44 : List Endpoint := [⟨256, true, (144441/1000000)⟩, ⟨268, true, (1057/8000)⟩, ⟨69, true, (58237/500000)⟩, ⟨17, true, (23657/125000)⟩, ⟨168, true, (116211/1000000)⟩, ⟨169, true, (2442/15625)⟩, ⟨358, true, (106511/1000000)⟩, ⟨149, true, (36989/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 80, [67, 37, 8, 82, 20, 31, 51], ⟨279, true, (51477/250000)⟩⟩, ⟨.polynomial 90, [68, 13, 8, 83, 72, 32, 35], ⟨145, true, (78503/500000)⟩⟩, ⟨.polynomial 81, [29, 34, 9, 84, 44, 75, 56], ⟨157, true, (21127/125000)⟩⟩, ⟨.polynomial 82, [93, 13, 25, 26, 29, 36, 65], ⟨278, true, (43771/200000)⟩⟩, ⟨.polynomial 33, [31, 70, 11, 0, 46, 43, 58], ⟨178, true, (183049/1000000)⟩⟩, ⟨.polynomial 91, [34, 71, 11, 41, 19, 37, 64], ⟨379, true, (11687/100000)⟩⟩, ⟨.polynomial 84, [94, 8, 86], ⟨29, true, (151237/500000)⟩⟩, ⟨.polynomial 38, [24, 92, 47], ⟨37, true, (92899/250000)⟩⟩]
def state45 : List Endpoint := [⟨37, true, (92899/250000)⟩, ⟨29, true, (151237/500000)⟩, ⟨379, true, (11687/100000)⟩, ⟨178, true, (183049/1000000)⟩, ⟨278, true, (43771/200000)⟩, ⟨157, true, (21127/125000)⟩, ⟨145, true, (78503/500000)⟩, ⟨279, true, (51477/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 39, [94, 19, 81], ⟨45, true, (167879/500000)⟩⟩, ⟨.polynomial 40, [95, 12, 79], ⟨14, true, (46907/125000)⟩⟩, ⟨.polynomial 85, [22, 9, 78], ⟨249, true, (116457/250000)⟩⟩, ⟨.polynomial 47, [93, 7, 21], ⟨258, true, (203091/500000)⟩⟩, ⟨.polynomial 49, [93, 13, 16], ⟨128, true, (42667/125000)⟩⟩, ⟨.polynomial 50, [94, 93, 18], ⟨129, true, (21393/62500)⟩⟩, ⟨.polynomial 52, [89, 8, 46], ⟨359, true, (33073/100000)⟩⟩, ⟨.polynomial 92, [25, 47, 81], ⟨589, true, (308187/1000000)⟩⟩]
def state46 : List Endpoint := [⟨589, true, (308187/1000000)⟩, ⟨359, true, (33073/100000)⟩, ⟨129, true, (21393/62500)⟩, ⟨128, true, (42667/125000)⟩, ⟨258, true, (203091/500000)⟩, ⟨249, true, (116457/250000)⟩, ⟨14, true, (46907/125000)⟩, ⟨45, true, (167879/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 55, [6, 77], ⟨15, true, (151549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 97, 19, 105, 46, 39, 2], ⟨356, true, (52369/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 98, 20, 106, 10, 55, 12], ⟨367, true, (187993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [83, 99, 21, 107, 47, 7, 3], ⟨568, true, (406973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [84, 100, 22, 108, 43, 16, 86], ⟨678, true, (86007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [83, 3, 37, 38, 46, 98, 93], ⟨468, true, (260789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [84, 97, 33, 14, 47, 99, 94], ⟨478, true, (65123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [85, 98, 34, 15, 51, 29], ⟨578, true, (47169/500000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (47169/500000)⟩, ⟨478, true, (65123/500000)⟩, ⟨468, true, (260789/1000000)⟩, ⟨678, true, (86007/500000)⟩, ⟨568, true, (406973/1000000)⟩, ⟨367, true, (187993/1000000)⟩, ⟨356, true, (52369/125000)⟩, ⟨15, true, (151549/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [70, 5, 109, 41, 7, 100, 21], ⟨156, true, (217809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [71, 6, 110, 42, 34, 10, 57], ⟨569, true, (2467/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [86, 4, 110, 113, 17, 54], ⟨56, true, (67879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [87, 5, 111, 114, 89, 106, 33], ⟨356, false, (153517/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [87, 8, 112, 1, 118, 50, 111], ⟨236, true, (126167/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [88, 5, 52, 40, 119, 51, 112], ⟨237, true, (109989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [86, 103, 112, 42, 23, 54, 39], ⟨79, true, (40967/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [87, 104, 113, 43, 111, 49, 5], ⟨679, true, (149483/1000000)⟩⟩]
def state48 : List Endpoint := [⟨679, true, (149483/1000000)⟩, ⟨79, true, (40967/200000)⟩, ⟨237, true, (109989/500000)⟩, ⟨236, true, (126167/1000000)⟩, ⟨356, false, (153517/250000)⟩, ⟨56, true, (67879/500000)⟩, ⟨569, true, (2467/15625)⟩, ⟨156, true, (217809/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨679, true, (149483/1000000)⟩, ⟨79, true, (40967/200000)⟩, ⟨237, true, (109989/500000)⟩, ⟨236, true, (126167/1000000)⟩, ⟨356, false, (153517/250000)⟩, ⟨56, true, (67879/500000)⟩, ⟨156, true, (217809/1000000)⟩, ⟨578, true, (47169/500000)⟩, ⟨478, true, (65123/500000)⟩, ⟨468, true, (260789/1000000)⟩, ⟨678, true, (86007/500000)⟩, ⟨367, true, (187993/1000000)⟩, ⟨15, true, (151549/1000000)⟩, ⟨589, true, (308187/1000000)⟩, ⟨129, true, (21393/62500)⟩, ⟨128, true, (42667/125000)⟩, ⟨249, true, (116457/250000)⟩, ⟨14, true, (46907/125000)⟩, ⟨379, true, (11687/100000)⟩, ⟨178, true, (183049/1000000)⟩, ⟨157, true, (21127/125000)⟩, ⟨145, true, (78503/500000)⟩, ⟨279, true, (51477/250000)⟩, ⟨256, true, (144441/1000000)⟩, ⟨268, true, (1057/8000)⟩, ⟨168, true, (116211/1000000)⟩, ⟨169, true, (2442/15625)⟩, ⟨358, true, (106511/1000000)⟩, ⟨149, true, (36989/250000)⟩, ⟨138, true, (35243/250000)⟩, ⟨38, true, (110167/1000000)⟩, ⟨246, true, (42521/200000)⟩, ⟨146, true, (43501/125000)⟩, ⟨124, true, (143663/200000)⟩, ⟨35, true, (355689/500000)⟩, ⟨167, true, (20251/125000)⟩, ⟨579, true, (6043/50000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 21, 22, 26, 27, 29, 30, 31, 32, 33, 36, 37, 38, 39, 45, 46, 47, 51, 59, 61, 62, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 32, 72, 31, 74, 68, 29], ⟨368, true, (52489/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [44, 27, 72, 73, 34, 17], ⟨246, true, (213113/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 28, 73, 74, 48, 30], ⟨146, false, (518329/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 29, 74, 75, 76, 23, 39], ⟨567, true, (55847/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 15, 70, 38, 9], ⟨57, true, (74977/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 40, 65, 66, 38, 3], ⟨247, true, (167119/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 41, 66, 67, 51, 20, 77], ⟨279, false, (105949/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 42, 67, 68, 75, 36, 6], ⟨378, true, (25939/250000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (25939/250000)⟩, ⟨279, false, (105949/250000)⟩, ⟨247, true, (167119/1000000)⟩, ⟨57, true, (74977/500000)⟩, ⟨567, true, (55847/500000)⟩, ⟨146, false, (518329/1000000)⟩, ⟨246, true, (213113/1000000)⟩, ⟨368, true, (52489/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [48, 27, 16, 69, 70, 66, 21], ⟨579, true, (60449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [48, 66, 68, 17, 42, 24, 23], ⟨127, true, (100639/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [49, 67, 69, 18, 8, 34, 81], ⟨267, true, (7423/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [50, 68, 70, 19, 43, 36, 37], ⟨167, true, (40701/250000)⟩⟩, ⟨.polynomial 59, [88, 8], ⟨35, true, (88943/125000)⟩⟩, ⟨.polynomial 60, [89, 9], ⟨58, true, (88943/125000)⟩⟩, ⟨.polynomial 61, [3, 74], ⟨124, true, (359309/500000)⟩⟩, ⟨.polynomial 62, [94, 20, 38], ⟨25, true, (373199/1000000)⟩⟩]
def state50 : List Endpoint := [⟨25, true, (373199/1000000)⟩, ⟨124, true, (359309/500000)⟩, ⟨58, true, (88943/125000)⟩, ⟨35, true, (88943/125000)⟩, ⟨167, true, (40701/250000)⟩, ⟨267, true, (7423/62500)⟩, ⟨127, true, (100639/250000)⟩, ⟨579, true, (60449/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [93, 11, 80], ⟨45, true, (167977/500000)⟩⟩, ⟨.polynomial 67, [95, 92, 26], ⟨48, true, (446789/1000000)⟩⟩, ⟨.polynomial 68, [95, 19, 77], ⟨49, true, (78167/200000)⟩⟩, ⟨.polynomial 69, [95, 94, 29], ⟨78, true, (179007/500000)⟩⟩, ⟨.polynomial 70, [22, 93, 86], ⟨235, true, (202989/500000)⟩⟩, ⟨.polynomial 71, [24, 93, 86], ⟨123, true, (312167/1000000)⟩⟩, ⟨.polynomial 87, [16, 44, 81], ⟨249, true, (466027/1000000)⟩⟩, ⟨.polynomial 72, [46, 95, 29], ⟨125, true, (1821/4000)⟩⟩]
def state51 : List Endpoint := [⟨125, true, (1821/4000)⟩, ⟨249, true, (466027/1000000)⟩, ⟨123, true, (312167/1000000)⟩, ⟨235, true, (202989/500000)⟩, ⟨78, true, (179007/500000)⟩, ⟨49, true, (78167/200000)⟩, ⟨48, true, (446789/1000000)⟩, ⟨45, true, (167977/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [90, 42, 15], ⟨359, true, (20673/62500)⟩⟩, ⟨.polynomial 75, [86, 85, 13], ⟨146, true, (87201/250000)⟩⟩, ⟨.polynomial 76, [86, 85, 26], ⟨469, true, (335483/1000000)⟩⟩, ⟨.polynomial 77, [34, 18, 84], ⟨589, true, (77059/250000)⟩⟩, ⟨.polynomial 93, [15, 103, 58, 33, 78], ⟨36, true, (93693/1000000)⟩⟩, ⟨.polynomial 1, [12, 104, 107, 15, 80], ⟨56, true, (27161/200000)⟩⟩, ⟨.polynomial 2, [15, 101, 7, 102, 73], ⟨246, true, (213203/1000000)⟩⟩, ⟨.polynomial 3, [112, 58, 18, 105, 79], ⟨38, true, (55099/500000)⟩⟩]
def state52 : List Endpoint := [⟨38, true, (55099/500000)⟩, ⟨246, true, (213203/1000000)⟩, ⟨56, true, (27161/200000)⟩, ⟨36, true, (93693/1000000)⟩, ⟨589, true, (77059/250000)⟩, ⟨469, true, (335483/1000000)⟩, ⟨146, true, (87201/250000)⟩, ⟨359, true, (20673/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 4, [10, 100, 106, 101, 81], ⟨138, true, (141091/1000000)⟩⟩, ⟨.polynomial 6, [18, 93, 2, 94, 30], ⟨247, true, (167189/1000000)⟩⟩, ⟨.polynomial 88, [21, 30, 4, 100, 38], ⟨57, true, (149991/1000000)⟩⟩, ⟨.polynomial 89, [0, 62, 21, 101, 88], ⟨578, true, (5899/62500)⟩⟩, ⟨.polynomial 8, [48, 8, 22, 94, 74], ⟨59, true, (140003/1000000)⟩⟩, ⟨.polynomial 78, [15, 65, 51, 106, 83], ⟨139, true, (35907/125000)⟩⟩, ⟨.polynomial 13, [23, 96, 52, 59, 82], ⟨149, true, (37201/250000)⟩⟩, ⟨.polynomial 14, [7, 102, 25, 107, 90], ⟨358, true, (13317/125000)⟩⟩]
def state53 : List Endpoint := [⟨358, true, (13317/125000)⟩, ⟨149, true, (37201/250000)⟩, ⟨139, true, (35907/125000)⟩, ⟨59, true, (140003/1000000)⟩, ⟨578, true, (5899/62500)⟩, ⟨57, true, (149991/1000000)⟩, ⟨247, true, (167189/1000000)⟩, ⟨138, true, (141091/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨358, true, (13317/125000)⟩, ⟨149, true, (37201/250000)⟩, ⟨139, true, (35907/125000)⟩, ⟨59, true, (140003/1000000)⟩, ⟨578, true, (5899/62500)⟩, ⟨57, true, (149991/1000000)⟩, ⟨247, true, (167189/1000000)⟩, ⟨138, true, (141091/1000000)⟩, ⟨38, true, (55099/500000)⟩, ⟨246, true, (213203/1000000)⟩, ⟨56, true, (27161/200000)⟩, ⟨36, true, (93693/1000000)⟩, ⟨469, true, (335483/1000000)⟩, ⟨146, true, (87201/250000)⟩, ⟨359, true, (20673/62500)⟩, ⟨125, true, (1821/4000)⟩, ⟨235, true, (202989/500000)⟩, ⟨78, true, (179007/500000)⟩, ⟨49, true, (78167/200000)⟩, ⟨48, true, (446789/1000000)⟩, ⟨25, true, (373199/1000000)⟩, ⟨124, true, (359309/500000)⟩, ⟨58, true, (88943/125000)⟩, ⟨35, true, (88943/125000)⟩, ⟨167, true, (40701/250000)⟩, ⟨127, true, (100639/250000)⟩, ⟨579, true, (60449/500000)⟩, ⟨378, true, (25939/250000)⟩, ⟨279, false, (105949/250000)⟩, ⟨368, true, (52489/500000)⟩, ⟨79, true, (40967/200000)⟩, ⟨237, true, (109989/500000)⟩, ⟨236, true, (126167/1000000)⟩, ⟨478, true, (65123/500000)⟩, ⟨367, true, (187993/1000000)⟩, ⟨129, true, (21393/62500)⟩, ⟨14, true, (46907/125000)⟩, ⟨256, true, (144441/1000000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨24, false, (10278964181/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 39, 41, 42, 43, 48, 51, 54, 57, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 17, [73, 18, 72, 36, 35, 79, 57], ⟨169, true, (15669/100000)⟩⟩, ⟨.polynomial 94, [67, 20, 30, 37, 8, 80, 56], ⟨168, true, (58467/500000)⟩⟩, ⟨.polynomial 20, [38, 76, 64, 22, 80, 17, 50], ⟨17, true, (94793/500000)⟩⟩, ⟨.polynomial 79, [82, 38, 15, 84, 21, 76, 50], ⟨69, true, (58361/500000)⟩⟩, ⟨.polynomial 25, [4, 84, 26, 36, 12, 41, 58], ⟨268, true, (8301/62500)⟩⟩, ⟨.polynomial 26, [73, 77, 64, 37, 19, 78, 47], ⟨256, true, (28921/200000)⟩⟩, ⟨.polynomial 80, [65, 37, 8, 80, 20, 31, 49], ⟨279, true, (207183/1000000)⟩⟩, ⟨.polynomial 90, [66, 13, 8, 81, 70, 32, 35], ⟨145, true, (78841/500000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (78841/500000)⟩, ⟨279, true, (207183/1000000)⟩, ⟨256, true, (28921/200000)⟩, ⟨268, true, (8301/62500)⟩, ⟨69, true, (58361/500000)⟩, ⟨17, true, (94793/500000)⟩, ⟨168, true, (58467/500000)⟩, ⟨169, true, (15669/100000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 81, [29, 34, 9, 82, 43, 73, 54], ⟨157, true, (169329/1000000)⟩⟩, ⟨.polynomial 82, [91, 13, 25, 26, 29, 36, 63], ⟨278, true, (3462/15625)⟩⟩, ⟨.polynomial 33, [31, 68, 11, 0, 45, 43, 56], ⟨178, true, (46111/250000)⟩⟩, ⟨.polynomial 91, [34, 69, 11, 41, 19, 37, 62], ⟨379, true, (7313/62500)⟩⟩, ⟨.polynomial 84, [92, 8, 84], ⟨29, true, (151361/500000)⟩⟩, ⟨.polynomial 38, [24, 90, 47], ⟨37, true, (187343/500000)⟩⟩, ⟨.polynomial 39, [92, 19, 79], ⟨45, true, (335991/1000000)⟩⟩, ⟨.polynomial 40, [93, 12, 77], ⟨14, true, (187793/500000)⟩⟩]
def state55 : List Endpoint := [⟨14, true, (187793/500000)⟩, ⟨45, true, (335991/1000000)⟩, ⟨37, true, (187343/500000)⟩, ⟨29, true, (151361/500000)⟩, ⟨379, true, (7313/62500)⟩, ⟨178, true, (46111/250000)⟩, ⟨278, true, (3462/15625)⟩, ⟨157, true, (169329/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 85, [22, 9, 76], ⟨249, true, (116843/250000)⟩⟩, ⟨.polynomial 47, [91, 7, 21], ⟨258, true, (51119/125000)⟩⟩, ⟨.polynomial 49, [91, 13, 16], ⟨128, true, (1371/4000)⟩⟩, ⟨.polynomial 50, [92, 91, 18], ⟨129, true, (34269/100000)⟩⟩, ⟨.polynomial 52, [87, 8, 46], ⟨359, true, (165453/500000)⟩⟩, ⟨.polynomial 92, [25, 47, 79], ⟨589, true, (154141/500000)⟩⟩, ⟨.polynomial 55, [6, 75], ⟨15, true, (75841/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 95, 19, 103, 46, 39, 2], ⟨356, true, (4201/10000)⟩⟩]
def state56 : List Endpoint := [⟨356, true, (4201/10000)⟩, ⟨15, true, (75841/500000)⟩, ⟨589, true, (154141/500000)⟩, ⟨359, true, (165453/500000)⟩, ⟨129, true, (34269/100000)⟩, ⟨128, true, (1371/4000)⟩, ⟨258, true, (51119/125000)⟩, ⟨249, true, (116843/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [80, 96, 20, 104, 10, 55, 12], ⟨367, true, (189683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [81, 97, 21, 105, 47, 7, 3], ⟨568, true, (407761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [82, 98, 22, 106, 43, 16, 84], ⟨678, true, (5409/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 3, 37, 38, 46, 96, 91], ⟨468, true, (263763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 95, 33, 14, 47, 97, 92], ⟨478, true, (130803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [83, 96, 34, 15, 51, 29], ⟨578, true, (94389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [68, 5, 107, 41, 7, 98, 21], ⟨156, true, (217951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [69, 6, 108, 42, 34, 10, 57], ⟨569, true, (158043/1000000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (158043/1000000)⟩, ⟨156, true, (217951/1000000)⟩, ⟨578, true, (94389/1000000)⟩, ⟨478, true, (130803/1000000)⟩, ⟨468, true, (263763/1000000)⟩, ⟨678, true, (5409/31250)⟩, ⟨568, true, (407761/1000000)⟩, ⟨367, true, (189683/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [84, 4, 108, 111, 17, 54], ⟨56, true, (13581/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [85, 5, 109, 112, 87, 104, 33], ⟨356, false, (38379/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 8, 110, 1, 116, 50, 109], ⟨236, true, (63307/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [86, 5, 52, 40, 117, 51, 110], ⟨237, true, (111201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [84, 101, 110, 42, 23, 54, 39], ⟨79, true, (102569/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [85, 102, 111, 43, 109, 49, 5], ⟨679, true, (18701/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 51, 111, 47, 113, 107, 45], ⟨368, true, (52521/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [83, 38, 111, 112, 60, 22], ⟨246, true, (42689/200000)⟩⟩]
def state58 : List Endpoint := [⟨246, true, (42689/200000)⟩, ⟨368, true, (52521/500000)⟩, ⟨679, true, (18701/125000)⟩, ⟨79, true, (102569/500000)⟩, ⟨237, true, (111201/500000)⟩, ⟨236, true, (63307/500000)⟩, ⟨356, false, (38379/62500)⟩, ⟨56, true, (13581/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨246, true, (42689/200000)⟩, ⟨368, true, (52521/500000)⟩, ⟨679, true, (18701/125000)⟩, ⟨79, true, (102569/500000)⟩, ⟨237, true, (111201/500000)⟩, ⟨236, true, (63307/500000)⟩, ⟨356, false, (38379/62500)⟩, ⟨56, true, (13581/100000)⟩, ⟨156, true, (217951/1000000)⟩, ⟨578, true, (94389/1000000)⟩, ⟨478, true, (130803/1000000)⟩, ⟨468, true, (263763/1000000)⟩, ⟨678, true, (5409/31250)⟩, ⟨367, true, (189683/1000000)⟩, ⟨15, true, (75841/500000)⟩, ⟨589, true, (154141/500000)⟩, ⟨129, true, (34269/100000)⟩, ⟨128, true, (1371/4000)⟩, ⟨14, true, (187793/500000)⟩, ⟨379, true, (7313/62500)⟩, ⟨178, true, (46111/250000)⟩, ⟨157, true, (169329/1000000)⟩, ⟨145, true, (78841/500000)⟩, ⟨279, true, (207183/1000000)⟩, ⟨256, true, (28921/200000)⟩, ⟨268, true, (8301/62500)⟩, ⟨168, true, (58467/500000)⟩, ⟨169, true, (15669/100000)⟩, ⟨358, true, (13317/125000)⟩, ⟨149, true, (37201/250000)⟩, ⟨138, true, (141091/1000000)⟩, ⟨38, true, (55099/500000)⟩, ⟨146, true, (87201/250000)⟩, ⟨124, true, (359309/500000)⟩, ⟨35, true, (88943/125000)⟩, ⟨167, true, (40701/250000)⟩, ⟨579, true, (60449/500000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 24, 28, 29, 31, 32, 33, 34, 35, 38, 39, 40, 41, 47, 48, 53, 61, 63, 64, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [43, 27, 70, 71, 46, 29], ⟨146, false, (518177/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [44, 28, 71, 72, 73, 22, 37], ⟨567, true, (111757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 0, 15, 67, 36, 9], ⟨57, true, (75033/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 38, 62, 63, 36, 3], ⟨247, true, (83641/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 39, 63, 64, 49, 20, 74], ⟨279, false, (211809/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 40, 64, 65, 72, 35, 6], ⟨378, true, (6487/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [46, 26, 16, 66, 67, 63, 21], ⟨579, true, (12091/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [46, 63, 65, 17, 40, 24, 23], ⟨127, true, (201767/500000)⟩⟩]
def state59 : List Endpoint := [⟨127, true, (201767/500000)⟩, ⟨579, true, (12091/100000)⟩, ⟨378, true, (6487/62500)⟩, ⟨279, false, (211809/500000)⟩, ⟨247, true, (83641/500000)⟩, ⟨57, true, (75033/500000)⟩, ⟨567, true, (111757/1000000)⟩, ⟨146, false, (518177/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [47, 64, 66, 18, 8, 33, 78], ⟨267, true, (59467/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [48, 65, 67, 19, 41, 35, 36], ⟨167, true, (32701/200000)⟩⟩, ⟨.polynomial 59, [85, 8], ⟨35, true, (711607/1000000)⟩⟩, ⟨.polynomial 60, [86, 9], ⟨58, true, (711607/1000000)⟩⟩, ⟨.polynomial 61, [3, 71], ⟨124, true, (11231/15625)⟩⟩, ⟨.polynomial 62, [91, 20, 37], ⟨25, true, (74683/200000)⟩⟩, ⟨.polynomial 65, [90, 11, 77], ⟨45, true, (168033/500000)⟩⟩, ⟨.polynomial 67, [92, 89, 26], ⟨48, true, (449763/1000000)⟩⟩]
def state60 : List Endpoint := [⟨48, true, (449763/1000000)⟩, ⟨45, true, (168033/500000)⟩, ⟨25, true, (74683/200000)⟩, ⟨124, true, (11231/15625)⟩, ⟨58, true, (711607/1000000)⟩, ⟨35, true, (711607/1000000)⟩, ⟨167, true, (32701/200000)⟩, ⟨267, true, (59467/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 68, [92, 19, 74], ⟨49, true, (195569/500000)⟩⟩, ⟨.polynomial 69, [92, 91, 29], ⟨78, true, (22443/62500)⟩⟩, ⟨.polynomial 70, [22, 90, 83], ⟨235, true, (204201/500000)⟩⟩, ⟨.polynomial 71, [24, 90, 83], ⟨123, true, (156307/500000)⟩⟩, ⟨.polynomial 87, [16, 43, 78], ⟨249, true, (93493/200000)⟩⟩, ⟨.polynomial 72, [45, 92, 29], ⟨125, true, (113889/250000)⟩⟩, ⟨.polynomial 74, [87, 41, 15], ⟨359, true, (165459/500000)⟩⟩, ⟨.polynomial 75, [83, 82, 13], ⟨146, true, (69901/200000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (69901/200000)⟩, ⟨359, true, (165459/500000)⟩, ⟨125, true, (113889/250000)⟩, ⟨249, true, (93493/200000)⟩, ⟨123, true, (156307/500000)⟩, ⟨235, true, (204201/500000)⟩, ⟨78, true, (22443/62500)⟩, ⟨49, true, (195569/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 76, [83, 82, 26], ⟨469, true, (41951/125000)⟩⟩, ⟨.polynomial 77, [34, 18, 81], ⟨589, true, (308299/1000000)⟩⟩, ⟨.polynomial 93, [15, 100, 57, 33, 76], ⟨36, true, (93711/1000000)⟩⟩, ⟨.polynomial 1, [12, 101, 104, 15, 78], ⟨56, true, (33957/250000)⟩⟩, ⟨.polynomial 2, [15, 98, 7, 99, 71], ⟨246, true, (53373/250000)⟩⟩, ⟨.polynomial 3, [109, 57, 18, 102, 77], ⟨38, true, (11021/100000)⟩⟩, ⟨.polynomial 4, [10, 97, 103, 98, 79], ⟨138, true, (141161/1000000)⟩⟩, ⟨.polynomial 6, [18, 90, 2, 91, 30], ⟨247, true, (4183/25000)⟩⟩]
def state62 : List Endpoint := [⟨247, true, (4183/25000)⟩, ⟨138, true, (141161/1000000)⟩, ⟨38, true, (11021/100000)⟩, ⟨246, true, (53373/250000)⟩, ⟨56, true, (33957/250000)⟩, ⟨36, true, (93711/1000000)⟩, ⟨589, true, (308299/1000000)⟩, ⟨469, true, (41951/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 88, [21, 30, 4, 97, 38], ⟨57, true, (469/3125)⟩⟩, ⟨.polynomial 89, [0, 61, 21, 98, 86], ⟨578, true, (47203/500000)⟩⟩, ⟨.polynomial 8, [48, 8, 22, 91, 72], ⟨59, true, (140073/1000000)⟩⟩, ⟨.polynomial 78, [15, 64, 51, 103, 81], ⟨139, true, (287919/1000000)⟩⟩, ⟨.polynomial 13, [23, 93, 52, 58, 80], ⟨149, true, (149187/1000000)⟩⟩, ⟨.polynomial 95, [108, 0, 53, 13, 83], ⟨169, true, (19621/125000)⟩⟩, ⟨.polynomial 14, [8, 100, 26, 105, 89], ⟨358, true, (53273/500000)⟩⟩, ⟨.polynomial 94, [103, 23, 40, 57, 8, 116, 93], ⟨168, true, (117359/1000000)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (117359/1000000)⟩, ⟨358, true, (53273/500000)⟩, ⟨169, true, (19621/125000)⟩, ⟨149, true, (149187/1000000)⟩, ⟨139, true, (287919/1000000)⟩, ⟨59, true, (140073/1000000)⟩, ⟨578, true, (47203/500000)⟩, ⟨57, true, (469/3125)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨168, true, (117359/1000000)⟩, ⟨358, true, (53273/500000)⟩, ⟨169, true, (19621/125000)⟩, ⟨149, true, (149187/1000000)⟩, ⟨139, true, (287919/1000000)⟩, ⟨59, true, (140073/1000000)⟩, ⟨578, true, (47203/500000)⟩, ⟨57, true, (469/3125)⟩, ⟨247, true, (4183/25000)⟩, ⟨138, true, (141161/1000000)⟩, ⟨38, true, (11021/100000)⟩, ⟨246, true, (53373/250000)⟩, ⟨56, true, (33957/250000)⟩, ⟨36, true, (93711/1000000)⟩, ⟨469, true, (41951/125000)⟩, ⟨146, true, (69901/200000)⟩, ⟨359, true, (165459/500000)⟩, ⟨125, true, (113889/250000)⟩, ⟨235, true, (204201/500000)⟩, ⟨78, true, (22443/62500)⟩, ⟨49, true, (195569/500000)⟩, ⟨48, true, (449763/1000000)⟩, ⟨25, true, (74683/200000)⟩, ⟨124, true, (11231/15625)⟩, ⟨58, true, (711607/1000000)⟩, ⟨35, true, (711607/1000000)⟩, ⟨167, true, (32701/200000)⟩, ⟨127, true, (201767/500000)⟩, ⟨579, true, (12091/100000)⟩, ⟨378, true, (6487/62500)⟩, ⟨279, false, (211809/500000)⟩, ⟨79, true, (102569/500000)⟩, ⟨237, true, (111201/500000)⟩, ⟨236, true, (63307/500000)⟩, ⟨478, true, (130803/1000000)⟩, ⟨367, true, (189683/1000000)⟩, ⟨129, true, (34269/100000)⟩, ⟨14, true, (187793/500000)⟩, ⟨256, true, (28921/200000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 43, 44, 45, 50, 53, 56, 58, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 20, [37, 74, 62, 22, 78, 17, 49], ⟨17, true, (4743/25000)⟩⟩, ⟨.polynomial 79, [80, 37, 15, 82, 21, 74, 49], ⟨69, true, (116813/1000000)⟩⟩, ⟨.polynomial 25, [3, 82, 26, 35, 12, 40, 57], ⟨268, true, (66607/500000)⟩⟩, ⟨.polynomial 26, [71, 75, 62, 36, 19, 76, 46], ⟨256, true, (144689/1000000)⟩⟩, ⟨.polynomial 80, [63, 36, 8, 78, 20, 31, 48], ⟨279, true, (103977/500000)⟩⟩, ⟨.polynomial 90, [64, 13, 8, 79, 68, 32, 35], ⟨145, true, (6323/40000)⟩⟩, ⟨.polynomial 81, [29, 34, 9, 80, 42, 71, 53], ⟨157, true, (169459/1000000)⟩⟩, ⟨.polynomial 82, [89, 13, 25, 26, 29, 36, 62], ⟨278, true, (27889/125000)⟩⟩]
def state64 : List Endpoint := [⟨278, true, (27889/125000)⟩, ⟨157, true, (169459/1000000)⟩, ⟨145, true, (6323/40000)⟩, ⟨279, true, (103977/500000)⟩, ⟨256, true, (144689/1000000)⟩, ⟨268, true, (66607/500000)⟩, ⟨69, true, (116813/1000000)⟩, ⟨17, true, (4743/25000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 33, [31, 66, 11, 0, 44, 42, 55], ⟨178, true, (185177/1000000)⟩⟩, ⟨.polynomial 91, [34, 67, 10, 40, 19, 37, 61], ⟨379, true, (58529/500000)⟩⟩, ⟨.polynomial 84, [90, 8, 82], ⟨29, true, (302813/1000000)⟩⟩, ⟨.polynomial 38, [24, 88, 46], ⟨37, true, (188197/500000)⟩⟩, ⟨.polynomial 39, [90, 19, 77], ⟨45, true, (4201/12500)⟩⟩, ⟨.polynomial 40, [91, 12, 75], ⟨14, true, (9393/25000)⟩⟩, ⟨.polynomial 85, [22, 9, 74], ⟨249, true, (234137/500000)⟩⟩, ⟨.polynomial 47, [89, 7, 21], ⟨258, true, (205259/500000)⟩⟩]
def state65 : List Endpoint := [⟨258, true, (205259/500000)⟩, ⟨249, true, (234137/500000)⟩, ⟨14, true, (9393/25000)⟩, ⟨45, true, (4201/12500)⟩, ⟨37, true, (188197/500000)⟩, ⟨29, true, (302813/1000000)⟩, ⟨379, true, (58529/500000)⟩, ⟨178, true, (185177/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [89, 13, 16], ⟨128, true, (343573/1000000)⟩⟩, ⟨.polynomial 50, [90, 89, 19], ⟨129, true, (42871/125000)⟩⟩, ⟨.polynomial 52, [85, 8, 46], ⟨359, true, (41371/125000)⟩⟩, ⟨.polynomial 92, [25, 47, 77], ⟨589, true, (77079/250000)⟩⟩, ⟨.polynomial 55, [6, 74], ⟨15, true, (18967/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 93, 19, 101, 46, 39, 2], ⟨356, true, (210367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [79, 94, 20, 102, 10, 54, 12], ⟨367, true, (5957/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [80, 95, 21, 103, 47, 7, 3], ⟨568, true, (20409/50000)⟩⟩]
def state66 : List Endpoint := [⟨568, true, (20409/50000)⟩, ⟨367, true, (5957/31250)⟩, ⟨356, true, (210367/500000)⟩, ⟨15, true, (18967/125000)⟩, ⟨589, true, (77079/250000)⟩, ⟨359, true, (41371/125000)⟩, ⟨129, true, (42871/125000)⟩, ⟨128, true, (343573/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [81, 96, 22, 104, 43, 16, 82], ⟨678, true, (173677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 3, 37, 38, 46, 94, 89], ⟨468, true, (265459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 93, 33, 14, 47, 95, 90], ⟨478, true, (1639/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [82, 94, 34, 15, 51, 28], ⟨578, true, (11801/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [67, 5, 105, 41, 7, 96, 21], ⟨156, true, (218009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [68, 6, 106, 42, 34, 10, 57], ⟨569, true, (158109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [83, 4, 106, 109, 17, 54], ⟨56, true, (135829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [84, 5, 107, 110, 86, 102, 32], ⟨356, false, (614063/1000000)⟩⟩]
def state67 : List Endpoint := [⟨356, false, (614063/1000000)⟩, ⟨56, true, (135829/1000000)⟩, ⟨569, true, (158109/1000000)⟩, ⟨156, true, (218009/1000000)⟩, ⟨578, true, (11801/125000)⟩, ⟨478, true, (1639/12500)⟩, ⟨468, true, (265459/1000000)⟩, ⟨678, true, (173677/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 8, 108, 1, 114, 50, 107], ⟨236, true, (63437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [85, 5, 52, 40, 115, 51, 108], ⟨237, true, (44759/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [83, 99, 108, 42, 23, 54, 39], ⟨79, true, (3207/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [84, 100, 109, 43, 107, 49, 5], ⟨679, true, (149661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [84, 51, 109, 47, 111, 105, 45], ⟨368, true, (26269/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [85, 52, 110, 48, 19, 40], ⟨169, true, (78541/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [83, 0, 110, 111, 61, 23], ⟨246, true, (213637/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [84, 1, 111, 112, 87, 42], ⟨146, false, (129527/250000)⟩⟩]
def state68 : List Endpoint := [⟨146, false, (129527/250000)⟩, ⟨246, true, (213637/1000000)⟩, ⟨169, true, (78541/500000)⟩, ⟨368, true, (26269/250000)⟩, ⟨679, true, (149661/1000000)⟩, ⟨79, true, (3207/15625)⟩, ⟨237, true, (44759/200000)⟩, ⟨236, true, (63437/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨146, false, (129527/250000)⟩, ⟨246, true, (213637/1000000)⟩, ⟨169, true, (78541/500000)⟩, ⟨368, true, (26269/250000)⟩, ⟨679, true, (149661/1000000)⟩, ⟨79, true, (3207/15625)⟩, ⟨237, true, (44759/200000)⟩, ⟨236, true, (63437/500000)⟩, ⟨356, false, (614063/1000000)⟩, ⟨56, true, (135829/1000000)⟩, ⟨156, true, (218009/1000000)⟩, ⟨578, true, (11801/125000)⟩, ⟨478, true, (1639/12500)⟩, ⟨468, true, (265459/1000000)⟩, ⟨678, true, (173677/1000000)⟩, ⟨367, true, (5957/31250)⟩, ⟨15, true, (18967/125000)⟩, ⟨589, true, (77079/250000)⟩, ⟨129, true, (42871/125000)⟩, ⟨128, true, (343573/1000000)⟩, ⟨14, true, (9393/25000)⟩, ⟨379, true, (58529/500000)⟩, ⟨178, true, (185177/1000000)⟩, ⟨157, true, (169459/1000000)⟩, ⟨145, true, (6323/40000)⟩, ⟨279, true, (103977/500000)⟩, ⟨256, true, (144689/1000000)⟩, ⟨268, true, (66607/500000)⟩, ⟨168, true, (117359/1000000)⟩, ⟨358, true, (53273/500000)⟩, ⟨149, true, (149187/1000000)⟩, ⟨138, true, (141161/1000000)⟩, ⟨38, true, (11021/100000)⟩, ⟨146, true, (69901/200000)⟩, ⟨124, true, (11231/15625)⟩, ⟨35, true, (711607/1000000)⟩, ⟨167, true, (32701/200000)⟩, ⟨579, true, (12091/100000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨158, false, (20157825861/25000000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 26, 30, 31, 33, 34, 35, 36, 37, 40, 41, 43, 49, 50, 55, 63, 65, 66, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [44, 2, 71, 72, 73, 23, 37], ⟨567, true, (111783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 0, 16, 67, 36, 10], ⟨57, true, (150111/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 38, 62, 63, 36, 3], ⟨247, true, (20921/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 39, 63, 64, 49, 21, 74], ⟨279, false, (2647/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 40, 64, 65, 72, 35, 7], ⟨378, true, (25953/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [46, 27, 17, 66, 67, 63, 22], ⟨579, true, (24183/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [46, 63, 65, 18, 40, 25, 24], ⟨127, true, (201941/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [47, 64, 66, 19, 8, 34, 78], ⟨267, true, (119029/1000000)⟩⟩]
def state69 : List Endpoint := [⟨267, true, (119029/1000000)⟩, ⟨127, true, (201941/500000)⟩, ⟨579, true, (24183/200000)⟩, ⟨378, true, (25953/250000)⟩, ⟨279, false, (2647/6250)⟩, ⟨247, true, (20921/125000)⟩, ⟨57, true, (150111/1000000)⟩, ⟨567, true, (111783/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [48, 65, 67, 20, 41, 36, 10], ⟨167, true, (163989/1000000)⟩⟩, ⟨.polynomial 59, [85, 8], ⟨35, true, (711633/1000000)⟩⟩, ⟨.polynomial 60, [86, 9], ⟨58, true, (711633/1000000)⟩⟩, ⟨.polynomial 61, [3, 71], ⟨124, true, (718879/1000000)⟩⟩, ⟨.polynomial 62, [91, 21, 38], ⟨25, true, (186759/500000)⟩⟩, ⟨.polynomial 65, [90, 11, 77], ⟨45, true, (336111/1000000)⟩⟩, ⟨.polynomial 67, [92, 89, 27], ⟨48, true, (451459/1000000)⟩⟩, ⟨.polynomial 68, [92, 20, 74], ⟨49, true, (24453/62500)⟩⟩]
def state70 : List Endpoint := [⟨49, true, (24453/62500)⟩, ⟨48, true, (451459/1000000)⟩, ⟨45, true, (336111/1000000)⟩, ⟨25, true, (186759/500000)⟩, ⟨124, true, (718879/1000000)⟩, ⟨58, true, (711633/1000000)⟩, ⟨35, true, (711633/1000000)⟩, ⟨167, true, (163989/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 69, [92, 91, 30], ⟨78, true, (359677/1000000)⟩⟩, ⟨.polynomial 70, [23, 90, 83], ⟨235, true, (81959/200000)⟩⟩, ⟨.polynomial 71, [25, 90, 83], ⟨123, true, (156437/500000)⟩⟩, ⟨.polynomial 87, [16, 44, 78], ⟨249, true, (234161/500000)⟩⟩, ⟨.polynomial 72, [46, 92, 30], ⟨125, true, (227849/500000)⟩⟩, ⟨.polynomial 73, [93, 92, 23], ⟨129, true, (171541/500000)⟩⟩, ⟨.polynomial 74, [88, 43, 16], ⟨359, true, (330973/1000000)⟩⟩, ⟨.polynomial 75, [84, 83, 14], ⟨146, true, (349989/1000000)⟩⟩]
def state71 : List Endpoint := [⟨146, true, (349989/1000000)⟩, ⟨359, true, (330973/1000000)⟩, ⟨129, true, (171541/500000)⟩, ⟨125, true, (227849/500000)⟩, ⟨249, true, (234161/500000)⟩, ⟨123, true, (156437/500000)⟩, ⟨235, true, (81959/200000)⟩, ⟨78, true, (359677/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 76, [84, 83, 28], ⟨469, true, (335661/1000000)⟩⟩, ⟨.polynomial 77, [36, 19, 82], ⟨589, true, (308323/1000000)⟩⟩, ⟨.polynomial 93, [16, 101, 58, 35, 77], ⟨36, true, (46859/500000)⟩⟩, ⟨.polynomial 1, [13, 102, 105, 16, 79], ⟨56, true, (135837/1000000)⟩⟩, ⟨.polynomial 2, [16, 99, 8, 100, 72], ⟨246, true, (213663/1000000)⟩⟩, ⟨.polynomial 3, [110, 58, 19, 103, 78], ⟨38, true, (22043/200000)⟩⟩, ⟨.polynomial 4, [11, 98, 104, 99, 80], ⟨138, true, (70601/500000)⟩⟩, ⟨.polynomial 6, [19, 91, 2, 92, 31], ⟨247, true, (16739/100000)⟩⟩]
def state72 : List Endpoint := [⟨247, true, (16739/100000)⟩, ⟨138, true, (70601/500000)⟩, ⟨38, true, (22043/200000)⟩, ⟨246, true, (213663/1000000)⟩, ⟨56, true, (135837/1000000)⟩, ⟨36, true, (46859/500000)⟩, ⟨589, true, (308323/1000000)⟩, ⟨469, true, (335661/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 88, [22, 31, 4, 98, 40], ⟨57, true, (150117/1000000)⟩⟩, ⟨.polynomial 89, [0, 62, 22, 99, 87], ⟨578, true, (18883/200000)⟩⟩, ⟨.polynomial 8, [50, 8, 23, 92, 73], ⟨59, true, (140101/1000000)⟩⟩, ⟨.polynomial 78, [16, 65, 13, 104, 82], ⟨139, true, (72093/250000)⟩⟩, ⟨.polynomial 13, [24, 94, 14, 60, 81], ⟨149, true, (149441/1000000)⟩⟩, ⟨.polynomial 95, [109, 0, 15, 13, 84], ⟨169, true, (157351/1000000)⟩⟩, ⟨.polynomial 14, [8, 101, 27, 106, 90], ⟨358, true, (2131/20000)⟩⟩, ⟨.polynomial 94, [104, 24, 42, 59, 8, 117, 94], ⟨168, true, (117593/1000000)⟩⟩]
def state73 : List Endpoint := [⟨168, true, (117593/1000000)⟩, ⟨358, true, (2131/20000)⟩, ⟨169, true, (157351/1000000)⟩, ⟨149, true, (149441/1000000)⟩, ⟨139, true, (72093/250000)⟩, ⟨59, true, (140101/1000000)⟩, ⟨578, true, (18883/200000)⟩, ⟨57, true, (150117/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨168, true, (117593/1000000)⟩, ⟨358, true, (2131/20000)⟩, ⟨169, true, (157351/1000000)⟩, ⟨149, true, (149441/1000000)⟩, ⟨139, true, (72093/250000)⟩, ⟨59, true, (140101/1000000)⟩, ⟨578, true, (18883/200000)⟩, ⟨57, true, (150117/1000000)⟩, ⟨247, true, (16739/100000)⟩, ⟨138, true, (70601/500000)⟩, ⟨38, true, (22043/200000)⟩, ⟨246, true, (213663/1000000)⟩, ⟨56, true, (135837/1000000)⟩, ⟨36, true, (46859/500000)⟩, ⟨469, true, (335661/1000000)⟩, ⟨146, true, (349989/1000000)⟩, ⟨359, true, (330973/1000000)⟩, ⟨129, true, (171541/500000)⟩, ⟨125, true, (227849/500000)⟩, ⟨235, true, (81959/200000)⟩, ⟨78, true, (359677/1000000)⟩, ⟨49, true, (24453/62500)⟩, ⟨48, true, (451459/1000000)⟩, ⟨25, true, (186759/500000)⟩, ⟨124, true, (718879/1000000)⟩, ⟨58, true, (711633/1000000)⟩, ⟨35, true, (711633/1000000)⟩, ⟨167, true, (163989/1000000)⟩, ⟨127, true, (201941/500000)⟩, ⟨579, true, (24183/200000)⟩, ⟨378, true, (25953/250000)⟩, ⟨279, false, (2647/6250)⟩, ⟨79, true, (3207/15625)⟩, ⟨237, true, (44759/200000)⟩, ⟨236, true, (63437/500000)⟩, ⟨356, false, (614063/1000000)⟩, ⟨478, true, (1639/12500)⟩, ⟨367, true, (5957/31250)⟩, ⟨14, true, (9393/25000)⟩, ⟨256, true, (144689/1000000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 45, 46, 47, 48, 52, 55, 60, 66, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 20, [38, 74, 62, 23, 78, 18, 49], ⟨17, true, (9489/50000)⟩⟩, ⟨.polynomial 79, [80, 18, 15, 82, 22, 74, 49], ⟨69, true, (58437/500000)⟩⟩, ⟨.polynomial 25, [3, 82, 27, 36, 12, 41, 57], ⟨268, true, (66721/500000)⟩⟩, ⟨.polynomial 26, [71, 75, 62, 37, 19, 76, 46], ⟨256, true, (144733/1000000)⟩⟩, ⟨.polynomial 80, [63, 37, 8, 78, 20, 32, 48], ⟨279, true, (20831/100000)⟩⟩, ⟨.polynomial 90, [64, 13, 8, 79, 68, 33, 36], ⟨145, true, (7913/50000)⟩⟩, ⟨.polynomial 81, [30, 35, 9, 80, 23, 71, 53], ⟨157, true, (33911/200000)⟩⟩, ⟨.polynomial 82, [89, 13, 26, 27, 30, 37, 62], ⟨278, true, (111993/500000)⟩⟩]
def state74 : List Endpoint := [⟨278, true, (111993/500000)⟩, ⟨157, true, (33911/200000)⟩, ⟨145, true, (7913/50000)⟩, ⟨279, true, (20831/100000)⟩, ⟨256, true, (144733/1000000)⟩, ⟨268, true, (66721/500000)⟩, ⟨69, true, (58437/500000)⟩, ⟨17, true, (9489/50000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 33, [32, 66, 11, 0, 25, 44, 55], ⟨178, true, (5801/31250)⟩⟩, ⟨.polynomial 91, [35, 67, 10, 41, 19, 38, 61], ⟨379, true, (29269/250000)⟩⟩, ⟨.polynomial 84, [90, 8, 82], ⟨29, true, (151437/500000)⟩⟩, ⟨.polynomial 38, [24, 88, 48], ⟨37, true, (188671/500000)⟩⟩, ⟨.polynomial 39, [90, 19, 77], ⟨45, true, (336117/1000000)⟩⟩, ⟨.polynomial 40, [91, 12, 75], ⟨14, true, (18789/50000)⟩⟩, ⟨.polynomial 85, [22, 9, 74], ⟨249, true, (4687/10000)⟩⟩, ⟨.polynomial 47, [89, 7, 21], ⟨258, true, (411401/1000000)⟩⟩]
def state75 : List Endpoint := [⟨258, true, (411401/1000000)⟩, ⟨249, true, (4687/10000)⟩, ⟨14, true, (18789/50000)⟩, ⟨45, true, (336117/1000000)⟩, ⟨37, true, (188671/500000)⟩, ⟨29, true, (151437/500000)⟩, ⟨379, true, (29269/250000)⟩, ⟨178, true, (5801/31250)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 49, [89, 13, 16], ⟨128, true, (68807/200000)⟩⟩, ⟨.polynomial 50, [90, 89, 19], ⟨129, true, (343351/1000000)⟩⟩, ⟨.polynomial 52, [85, 8, 47], ⟨359, true, (330991/1000000)⟩⟩, ⟨.polynomial 92, [25, 48, 77], ⟨589, true, (30833/100000)⟩⟩, ⟨.polynomial 55, [6, 74], ⟨15, true, (1897/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 93, 19, 101, 47, 40, 2], ⟨356, true, (42109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [79, 94, 20, 102, 10, 55, 12], ⟨367, true, (95577/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [80, 95, 21, 103, 48, 7, 3], ⟨568, true, (204207/500000)⟩⟩]
def state76 : List Endpoint := [⟨568, true, (204207/500000)⟩, ⟨367, true, (95577/500000)⟩, ⟨356, true, (42109/100000)⟩, ⟨15, true, (1897/12500)⟩, ⟨589, true, (30833/100000)⟩, ⟨359, true, (330991/1000000)⟩, ⟨129, true, (343351/1000000)⟩, ⟨128, true, (68807/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [81, 96, 22, 104, 44, 16, 82], ⟨678, true, (17401/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 3, 37, 38, 47, 94, 89], ⟨468, true, (10657/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 93, 33, 14, 48, 95, 90], ⟨478, true, (65651/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [82, 94, 34, 15, 52, 28], ⟨578, true, (5901/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [68, 5, 105, 41, 7, 96, 21], ⟨156, true, (5451/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [69, 6, 106, 42, 34, 10, 58], ⟨569, true, (7907/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [83, 4, 106, 109, 17, 55], ⟨56, true, (67919/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [83, 7, 107, 0, 113, 50, 106], ⟨236, true, (7939/62500)⟩⟩]
def state77 : List Endpoint := [⟨236, true, (7939/62500)⟩, ⟨56, true, (67919/500000)⟩, ⟨569, true, (7907/50000)⟩, ⟨156, true, (5451/25000)⟩, ⟨578, true, (5901/62500)⟩, ⟨478, true, (65651/500000)⟩, ⟨468, true, (10657/40000)⟩, ⟨678, true, (17401/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [84, 4, 52, 39, 114, 51, 107], ⟨237, true, (56147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [82, 98, 107, 41, 22, 54, 38], ⟨79, true, (102647/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [83, 99, 108, 42, 106, 48, 4], ⟨679, true, (74843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 50, 108, 46, 110, 104, 44], ⟨368, true, (13137/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [84, 51, 109, 47, 18, 39], ⟨169, true, (78731/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [82, 0, 109, 110, 61, 22], ⟨246, true, (213731/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [83, 1, 110, 111, 86, 41], ⟨146, false, (259031/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [84, 2, 111, 112, 113, 32, 68], ⟨567, true, (111801/1000000)⟩⟩]
def state78 : List Endpoint := [⟨567, true, (111801/1000000)⟩, ⟨146, false, (259031/500000)⟩, ⟨246, true, (213731/1000000)⟩, ⟨169, true, (78731/500000)⟩, ⟨368, true, (13137/125000)⟩, ⟨679, true, (74843/500000)⟩, ⟨79, true, (102647/500000)⟩, ⟨237, true, (56147/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨567, true, (111801/1000000)⟩, ⟨146, false, (259031/500000)⟩, ⟨246, true, (213731/1000000)⟩, ⟨169, true, (78731/500000)⟩, ⟨368, true, (13137/125000)⟩, ⟨679, true, (74843/500000)⟩, ⟨79, true, (102647/500000)⟩, ⟨237, true, (56147/250000)⟩, ⟨236, true, (7939/62500)⟩, ⟨56, true, (67919/500000)⟩, ⟨156, true, (5451/25000)⟩, ⟨478, true, (65651/500000)⟩, ⟨468, true, (10657/40000)⟩, ⟨678, true, (17401/100000)⟩, ⟨367, true, (95577/500000)⟩, ⟨589, true, (30833/100000)⟩, ⟨129, true, (343351/1000000)⟩, ⟨128, true, (68807/200000)⟩, ⟨14, true, (18789/50000)⟩, ⟨379, true, (29269/250000)⟩, ⟨178, true, (5801/31250)⟩, ⟨145, true, (7913/50000)⟩, ⟨279, true, (20831/100000)⟩, ⟨256, true, (144733/1000000)⟩, ⟨268, true, (66721/500000)⟩, ⟨168, true, (117593/1000000)⟩, ⟨358, true, (2131/20000)⟩, ⟨149, true, (149441/1000000)⟩, ⟨138, true, (70601/500000)⟩, ⟨38, true, (22043/200000)⟩, ⟨146, true, (349989/1000000)⟩, ⟨124, true, (718879/1000000)⟩, ⟨35, true, (711633/1000000)⟩, ⟨167, true, (163989/1000000)⟩, ⟨356, false, (614063/1000000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨148, false, (71733/100000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 22, 23, 26, 30, 31, 34, 35, 36, 37, 40, 41, 43, 49, 50, 55, 64, 66, 67, 75, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [34, 0, 14, 62, 32, 9], ⟨57, true, (75069/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 34, 57, 58, 32, 3], ⟨247, true, (167417/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 35, 58, 59, 44, 18, 69], ⟨279, false, (21171/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 36, 59, 60, 67, 31, 7], ⟨378, true, (6489/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [41, 24, 15, 61, 62, 58, 19], ⟨579, true, (30229/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [41, 58, 60, 16, 36, 22, 21], ⟨127, true, (404231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [42, 59, 61, 17, 8, 30, 73], ⟨267, true, (119081/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [43, 60, 62, 18, 37, 32, 10], ⟨167, true, (164309/1000000)⟩⟩]
def state79 : List Endpoint := [⟨167, true, (164309/1000000)⟩, ⟨267, true, (119081/1000000)⟩, ⟨127, true, (404231/1000000)⟩, ⟨579, true, (30229/250000)⟩, ⟨378, true, (6489/62500)⟩, ⟨279, false, (21171/50000)⟩, ⟨247, true, (167417/1000000)⟩, ⟨57, true, (75069/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 59, [80, 8], ⟨35, true, (711651/1000000)⟩⟩, ⟨.polynomial 60, [81, 9], ⟨58, true, (711651/1000000)⟩⟩, ⟨.polynomial 61, [3, 66], ⟨124, true, (718931/1000000)⟩⟩, ⟨.polynomial 62, [86, 20, 34], ⟨25, true, (373571/1000000)⟩⟩, ⟨.polynomial 65, [85, 11, 72], ⟨45, true, (168069/500000)⟩⟩, ⟨.polynomial 67, [87, 84, 25], ⟨48, true, (18097/40000)⟩⟩, ⟨.polynomial 68, [87, 20, 69], ⟨49, true, (195647/500000)⟩⟩, ⟨.polynomial 69, [87, 86, 28], ⟨78, true, (36001/100000)⟩⟩]
def state80 : List Endpoint := [⟨78, true, (36001/100000)⟩, ⟨49, true, (195647/500000)⟩, ⟨48, true, (18097/40000)⟩, ⟨45, true, (168069/500000)⟩, ⟨25, true, (373571/1000000)⟩, ⟨124, true, (718931/1000000)⟩, ⟨58, true, (711651/1000000)⟩, ⟨35, true, (711651/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 70, [23, 85, 78], ⟨235, true, (102647/250000)⟩⟩, ⟨.polynomial 71, [25, 85, 78], ⟨123, true, (4891/15625)⟩⟩, ⟨.polynomial 87, [16, 40, 73], ⟨249, true, (468727/1000000)⟩⟩, ⟨.polynomial 72, [42, 87, 29], ⟨125, true, (455773/1000000)⟩⟩, ⟨.polynomial 73, [88, 87, 23], ⟨129, true, (171731/500000)⟩⟩, ⟨.polynomial 74, [83, 40, 16], ⟨359, true, (20687/62500)⟩⟩, ⟨.polynomial 75, [79, 78, 14], ⟨146, true, (350309/1000000)⟩⟩, ⟨.polynomial 76, [79, 78, 28], ⟨469, true, (167843/500000)⟩⟩]
def state81 : List Endpoint := [⟨469, true, (167843/500000)⟩, ⟨146, true, (350309/1000000)⟩, ⟨359, true, (20687/62500)⟩, ⟨129, true, (171731/500000)⟩, ⟨125, true, (455773/1000000)⟩, ⟨249, true, (468727/1000000)⟩, ⟨123, true, (4891/15625)⟩, ⟨235, true, (102647/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 93, [15, 95, 53, 33, 71], ⟨36, true, (46861/500000)⟩⟩, ⟨.polynomial 1, [12, 96, 99, 15, 73], ⟨56, true, (135843/1000000)⟩⟩, ⟨.polynomial 2, [15, 93, 7, 94, 66], ⟨246, true, (42749/200000)⟩⟩, ⟨.polynomial 3, [104, 53, 18, 97, 72], ⟨38, true, (55109/500000)⟩⟩, ⟨.polynomial 4, [10, 92, 98, 93, 74], ⟨138, true, (70613/500000)⟩⟩, ⟨.polynomial 6, [18, 85, 2, 86, 30], ⟨247, true, (167429/1000000)⟩⟩, ⟨.polynomial 88, [21, 30, 4, 92, 64], ⟨57, true, (75071/500000)⟩⟩, ⟨.polynomial 89, [0, 57, 21, 93, 81], ⟨578, true, (94421/1000000)⟩⟩]
def state82 : List Endpoint := [⟨578, true, (94421/1000000)⟩, ⟨57, true, (75071/500000)⟩, ⟨247, true, (167429/1000000)⟩, ⟨138, true, (70613/500000)⟩, ⟨38, true, (55109/500000)⟩, ⟨246, true, (42749/200000)⟩, ⟨56, true, (135843/1000000)⟩, ⟨36, true, (46861/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨578, true, (94421/1000000)⟩, ⟨57, true, (75071/500000)⟩, ⟨247, true, (167429/1000000)⟩, ⟨138, true, (70613/500000)⟩, ⟨38, true, (55109/500000)⟩, ⟨246, true, (42749/200000)⟩, ⟨56, true, (135843/1000000)⟩, ⟨36, true, (46861/500000)⟩, ⟨469, true, (167843/500000)⟩, ⟨146, true, (350309/1000000)⟩, ⟨359, true, (20687/62500)⟩, ⟨129, true, (171731/500000)⟩, ⟨125, true, (455773/1000000)⟩, ⟨123, true, (4891/15625)⟩, ⟨235, true, (102647/250000)⟩, ⟨78, true, (36001/100000)⟩, ⟨49, true, (195647/500000)⟩, ⟨48, true, (18097/40000)⟩, ⟨25, true, (373571/1000000)⟩, ⟨124, true, (718931/1000000)⟩, ⟨58, true, (711651/1000000)⟩, ⟨35, true, (711651/1000000)⟩, ⟨127, true, (404231/1000000)⟩, ⟨579, true, (30229/250000)⟩, ⟨378, true, (6489/62500)⟩, ⟨279, false, (21171/50000)⟩, ⟨368, true, (13137/125000)⟩, ⟨79, true, (102647/500000)⟩, ⟨237, true, (56147/250000)⟩, ⟨236, true, (7939/62500)⟩, ⟨367, true, (95577/500000)⟩, ⟨14, true, (18789/50000)⟩, ⟨145, true, (7913/50000)⟩, ⟨256, true, (144733/1000000)⟩, ⟨149, true, (149441/1000000)⟩, ⟨37, false, (623347/1000000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨139, false, (20801549153/31250000000)⟩, ⟨135, false, (217591/250000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨249, false, (195699933421/250000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨45, false, (2382250837/3906250000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨29, false, (61889531391/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (289042201849/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨345, true, (32409/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 29, 36, 38, 39, 40, 46, 50, 53, 55, 59, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 78, [13, 34, 11, 64, 42], ⟨139, true, (288751/1000000)⟩⟩, ⟨.polynomial 13, [20, 54, 12, 33, 41], ⟨149, true, (149599/1000000)⟩⟩, ⟨.polynomial 95, [69, 0, 13, 11, 44], ⟨169, true, (78827/500000)⟩⟩, ⟨.polynomial 14, [7, 61, 23, 66, 50], ⟨358, true, (106553/1000000)⟩⟩, ⟨.polynomial 94, [64, 21, 30, 35, 7, 77, 54], ⟨168, true, (4709/40000)⟩⟩, ⟨.polynomial 20, [36, 73, 61, 23, 77, 17, 48], ⟨17, true, (189809/1000000)⟩⟩, ⟨.polynomial 79, [79, 17, 14, 81, 22, 73, 48], ⟨69, true, (116923/1000000)⟩⟩, ⟨.polynomial 25, [3, 81, 27, 36, 11, 40, 56], ⟨268, true, (66787/500000)⟩⟩]
def state83 : List Endpoint := [⟨268, true, (66787/500000)⟩, ⟨69, true, (116923/1000000)⟩, ⟨17, true, (189809/1000000)⟩, ⟨168, true, (4709/40000)⟩, ⟨358, true, (106553/1000000)⟩, ⟨169, true, (78827/500000)⟩, ⟨149, true, (149599/1000000)⟩, ⟨139, true, (288751/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 26, [70, 74, 61, 37, 18, 75, 45], ⟨256, true, (36189/250000)⟩⟩, ⟨.polynomial 80, [62, 37, 8, 77, 19, 31, 47], ⟨279, true, (3259/15625)⟩⟩, ⟨.polynomial 90, [63, 12, 8, 78, 67, 32, 35], ⟨145, true, (158417/1000000)⟩⟩, ⟨.polynomial 81, [30, 34, 9, 79, 22, 70, 52], ⟨157, true, (42407/250000)⟩⟩, ⟨.polynomial 82, [88, 12, 26, 27, 30, 36, 61], ⟨278, true, (224483/1000000)⟩⟩, ⟨.polynomial 91, [34, 65, 9, 40, 17, 36, 59], ⟨379, true, (23417/200000)⟩⟩, ⟨.polynomial 36, [88, 20, 5], ⟨25, true, (373599/1000000)⟩⟩, ⟨.polynomial 38, [22, 86, 45], ⟨37, true, (94469/250000)⟩⟩]
def state84 : List Endpoint := [⟨37, true, (94469/250000)⟩, ⟨25, true, (373599/1000000)⟩, ⟨379, true, (23417/200000)⟩, ⟨278, true, (224483/1000000)⟩, ⟨157, true, (42407/250000)⟩, ⟨145, true, (158417/1000000)⟩, ⟨279, true, (3259/15625)⟩, ⟨256, true, (36189/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 40, [88, 10, 72], ⟨14, true, (375809/1000000)⟩⟩, ⟨.polynomial 85, [19, 7, 71], ⟨249, true, (93801/200000)⟩⟩, ⟨.polynomial 47, [86, 5, 18], ⟨258, true, (6436/15625)⟩⟩, ⟨.polynomial 50, [86, 85, 16], ⟨129, true, (171827/500000)⟩⟩, ⟨.polynomial 52, [81, 6, 43], ⟨359, true, (331001/1000000)⟩⟩, ⟨.polynomial 92, [21, 44, 73], ⟨589, true, (308337/1000000)⟩⟩, ⟨.polynomial 55, [5, 70], ⟨15, true, (37943/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 89, 16, 97, 44, 37, 2], ⟨356, true, (210647/500000)⟩⟩]
def state85 : List Endpoint := [⟨356, true, (210647/500000)⟩, ⟨15, true, (37943/250000)⟩, ⟨589, true, (308337/1000000)⟩, ⟨359, true, (331001/1000000)⟩, ⟨129, true, (171827/500000)⟩, ⟨258, true, (6436/15625)⟩, ⟨249, true, (93801/200000)⟩, ⟨14, true, (375809/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [75, 90, 17, 98, 8, 52, 10], ⟨367, true, (191457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [76, 91, 18, 99, 45, 6, 3], ⟨568, true, (8171/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [77, 92, 19, 100, 41, 13, 78], ⟨678, true, (174203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 3, 33, 34, 44, 90, 85], ⟨468, true, (266977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 89, 29, 12, 45, 91, 86], ⟨478, true, (26281/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [78, 90, 30, 13, 49, 25], ⟨578, true, (47211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [65, 5, 101, 37, 7, 92, 18], ⟨156, true, (10903/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [78, 3, 101, 104, 80, 96, 27], ⟨356, false, (307031/500000)⟩⟩]
def state86 : List Endpoint := [⟨356, false, (307031/500000)⟩, ⟨156, true, (10903/50000)⟩, ⟨578, true, (47211/500000)⟩, ⟨478, true, (26281/200000)⟩, ⟨468, true, (266977/1000000)⟩, ⟨678, true, (174203/1000000)⟩, ⟨568, true, (8171/20000)⟩, ⟨367, true, (191457/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨356, false, (307031/500000)⟩, ⟨156, true, (10903/50000)⟩, ⟨578, true, (47211/500000)⟩, ⟨478, true, (26281/200000)⟩, ⟨468, true, (266977/1000000)⟩, ⟨678, true, (174203/1000000)⟩, ⟨568, true, (8171/20000)⟩, ⟨367, true, (191457/1000000)⟩, ⟨129, true, (171827/500000)⟩, ⟨249, true, (93801/200000)⟩, ⟨14, true, (375809/1000000)⟩, ⟨25, true, (373599/1000000)⟩, ⟨157, true, (42407/250000)⟩, ⟨145, true, (158417/1000000)⟩, ⟨256, true, (36189/250000)⟩, ⟨268, true, (66787/500000)⟩, ⟨168, true, (4709/40000)⟩, ⟨358, true, (106553/1000000)⟩, ⟨149, true, (149599/1000000)⟩, ⟨57, true, (75071/500000)⟩, ⟨138, true, (70613/500000)⟩, ⟨38, true, (55109/500000)⟩, ⟨246, true, (42749/200000)⟩, ⟨56, true, (135843/1000000)⟩, ⟨146, true, (350309/1000000)⟩, ⟨235, true, (102647/250000)⟩, ⟨78, true, (36001/100000)⟩, ⟨124, true, (718931/1000000)⟩, ⟨35, true, (711651/1000000)⟩, ⟨579, true, (30229/250000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨129, false, (64593182409/125000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨235, false, (345191/500000)⟩, ⟨234, false, (146951605801/250000000000)⟩, ⟨58, false, (216477/250000)⟩, ⟨48, false, (71733/100000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72449925031/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 15, 17, 20, 21, 23, 24, 27, 28, 30, 33, 35, 36, 37, 38, 41, 46, 47, 51, 53, 55, 68, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [37, 6, 56, 23, 61, 25, 55], ⟨236, true, (127109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [38, 3, 27, 20, 62, 26, 56], ⟨237, true, (2813/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [35, 26, 55, 24, 57, 52, 22], ⟨368, true, (52553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [36, 27, 56, 25, 11, 21], ⟨169, true, (157733/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [35, 0, 56, 57, 31, 13], ⟨246, true, (42759/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [36, 1, 57, 58, 59, 17, 34], ⟨567, true, (22363/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 0, 13, 55, 34, 29], ⟨57, true, (75079/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [37, 48, 50, 10, 2, 22, 59], ⟨267, true, (119113/1000000)⟩⟩]
def state87 : List Endpoint := [⟨267, true, (119113/1000000)⟩, ⟨57, true, (75079/500000)⟩, ⟨567, true, (22363/200000)⟩, ⟨246, true, (42759/200000)⟩, ⟨169, true, (157733/1000000)⟩, ⟨368, true, (52553/500000)⟩, ⟨237, true, (2813/12500)⟩, ⟨236, true, (127109/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [38, 49, 51, 11, 32, 24, 4], ⟨167, true, (16451/100000)⟩⟩, ⟨.polynomial 59, [66, 3], ⟨35, true, (142333/200000)⟩⟩, ⟨.polynomial 60, [67, 4], ⟨58, true, (142333/200000)⟩⟩, ⟨.polynomial 61, [3, 55], ⟨124, true, (718963/1000000)⟩⟩, ⟨.polynomial 65, [70, 5, 59], ⟨45, true, (168079/500000)⟩⟩, ⟨.polynomial 67, [72, 69, 17], ⟨48, true, (452977/1000000)⟩⟩, ⟨.polynomial 69, [71, 70, 19], ⟨78, true, (360203/1000000)⟩⟩, ⟨.polynomial 70, [13, 69, 64], ⟨235, true, (2569/6250)⟩⟩]
def state88 : List Endpoint := [⟨235, true, (2569/6250)⟩, ⟨78, true, (360203/1000000)⟩, ⟨48, true, (452977/1000000)⟩, ⟨45, true, (168079/500000)⟩, ⟨124, true, (718963/1000000)⟩, ⟨58, true, (142333/200000)⟩, ⟨35, true, (142333/200000)⟩, ⟨167, true, (16451/100000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 71, [15, 69, 64], ⟨123, true, (313109/1000000)⟩⟩, ⟨.polynomial 72, [31, 70, 18], ⟨125, true, (56977/125000)⟩⟩, ⟨.polynomial 73, [71, 70, 14], ⟨129, true, (343733/1000000)⟩⟩, ⟨.polynomial 75, [64, 63, 10], ⟨146, true, (35051/100000)⟩⟩, ⟨.polynomial 93, [10, 76, 41, 43, 57], ⟨36, true, (23431/250000)⟩⟩, ⟨.polynomial 1, [8, 77, 80, 10, 59], ⟨56, true, (135847/1000000)⟩⟩, ⟨.polynomial 3, [83, 39, 12, 77, 57], ⟨38, true, (5511/50000)⟩⟩, ⟨.polynomial 4, [6, 73, 78, 74, 59], ⟨138, true, (3531/25000)⟩⟩]
def state89 : List Endpoint := [⟨138, true, (3531/25000)⟩, ⟨38, true, (5511/50000)⟩, ⟨56, true, (135847/1000000)⟩, ⟨36, true, (23431/250000)⟩, ⟨146, true, (35051/100000)⟩, ⟨129, true, (343733/1000000)⟩, ⟨125, true, (56977/125000)⟩, ⟨123, true, (313109/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨138, true, (3531/25000)⟩, ⟨38, true, (5511/50000)⟩, ⟨56, true, (135847/1000000)⟩, ⟨36, true, (23431/250000)⟩, ⟨146, true, (35051/100000)⟩, ⟨129, true, (343733/1000000)⟩, ⟨125, true, (56977/125000)⟩, ⟨235, true, (2569/6250)⟩, ⟨78, true, (360203/1000000)⟩, ⟨48, true, (452977/1000000)⟩, ⟨124, true, (718963/1000000)⟩, ⟨58, true, (142333/200000)⟩, ⟨35, true, (142333/200000)⟩, ⟨567, true, (22363/200000)⟩, ⟨368, true, (52553/500000)⟩, ⟨236, true, (127109/1000000)⟩, ⟨356, false, (307031/500000)⟩, ⟨367, true, (191457/1000000)⟩, ⟨14, true, (375809/1000000)⟩, ⟨25, true, (373599/1000000)⟩, ⟨145, true, (158417/1000000)⟩, ⟨256, true, (36189/250000)⟩, ⟨489, false, (287347312863/500000000000)⟩, ⟨125, false, (101284362077/125000000000)⟩, ⟨124, false, (425711/500000)⟩, ⟨245, false, (73808369379/125000000000)⟩, ⟨48, false, (71733/100000)⟩, ⟨35, false, (217591/250000)⟩, ⟨34, false, (50277263101/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 18, 21, 23, 24, 31, 34, 35, 37, 38, 54, 56, 57, 58, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 88, [12, 13, 2, 35, 16], ⟨57, true, (150161/1000000)⟩⟩, ⟨.polynomial 13, [11, 31, 6, 21, 24], ⟨149, true, (74861/500000)⟩⟩, ⟨.polynomial 95, [40, 0, 7, 6, 26], ⟨169, true, (7893/50000)⟩⟩, ⟨.polynomial 14, [4, 36, 14, 39, 29], ⟨358, true, (21311/200000)⟩⟩, ⟨.polynomial 94, [38, 13, 18, 22, 4, 48, 32], ⟨168, true, (117799/1000000)⟩⟩, ⟨.polynomial 20, [23, 44, 37, 24, 48, 11, 30], ⟨17, true, (7593/40000)⟩⟩, ⟨.polynomial 25, [2, 51, 17, 21, 7, 27, 33], ⟨268, true, (133649/1000000)⟩⟩, ⟨.polynomial 38, [10, 49, 24], ⟨37, true, (378181/1000000)⟩⟩]
def state90 : List Endpoint := [⟨37, true, (378181/1000000)⟩, ⟨268, true, (133649/1000000)⟩, ⟨17, true, (7593/40000)⟩, ⟨168, true, (117799/1000000)⟩, ⟨358, true, (21311/200000)⟩, ⟨169, true, (7893/50000)⟩, ⟨149, true, (74861/500000)⟩, ⟨57, true, (150161/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 40, [51, 2, 40], ⟨14, true, (15033/40000)⟩⟩, ⟨.polynomial 49, [47, 2, 4], ⟨128, true, (5382/15625)⟩⟩, ⟨.polynomial 50, [48, 47, 7], ⟨129, true, (17193/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [38, 46, 10, 3, 20, 47, 44], ⟨478, true, (16433/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [34, 41, 43, 0, 22, 2, 1], ⟨127, true, (25291/62500)⟩⟩]
def state91 : List Endpoint := [⟨127, true, (25291/62500)⟩, ⟨478, true, (16433/125000)⟩, ⟨129, true, (17193/50000)⟩, ⟨128, true, (5382/15625)⟩, ⟨14, true, (15033/40000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-452977/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-142333/200000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-15033/40000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-2569/6250),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-718963/1000000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-17193/50000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-360203/1000000),[])]
def factor16 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-25291/62500),[])]
def factor17 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-35051/100000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6]), (1,[1])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (452977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((452977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (142333/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((142333/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (15033/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((15033/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (2569/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((2569/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (718963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((718963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (17193/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((17193/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (360203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((360203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (25291/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((25291/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (35051/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((35051/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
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

def terminalBox : Box := [((135959/1000000),(117119/250000)), ((186747/1000000),(228907/500000)), ((297863/500000),(54293/62500)), ((294111/500000),(844151/1000000)), ((294111/500000),(54293/62500)), ((613129/1000000),(844151/1000000)), ((186747/1000000),(49279/125000)), ((228931/1000000),(493727/1000000)), ((499667/1000000),(775819/1000000)), ((248067/500000),(375639/500000)), ((794093/1000000),1), ((135959/1000000),(97831/250000)), ((271957/1000000),(515899/1000000)), ((841259/1000000),1)]

def box0 : Box := [((33677/250000),(475597/1000000)), ((89991/500000),(114831/250000)), ((295511/500000),(217591/250000)), ((587069/1000000),(425711/500000)), ((144371/250000),(217591/250000)), ((296901/500000),(425711/500000)), ((89991/500000),(80871/200000)), ((227049/1000000),(510301/1000000)), ((480589/1000000),(194391/250000)), ((121099/250000),(379289/500000)), ((157639/200000),1), ((33677/250000),(79689/200000)), ((244431/1000000),(131403/250000)), ((162933/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(33677/250000)⟩, ⟨1,3,true,(587069/1000000)⟩, ⟨1,11,false,(79689/200000)⟩, ⟨2,10,true,(157639/200000)⟩, ⟨3,0,false,(475597/1000000)⟩, ⟨4,11,true,(33677/250000)⟩, ⟨5,1,false,(114831/250000)⟩, ⟨5,2,true,(295511/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((33677/250000),(475597/1000000)), ((89991/500000),(114831/250000)), ((295511/500000),(435121/500000)), ((587069/1000000),(425711/500000)), ((144371/250000),(217591/250000)), ((303217/500000),(845371/1000000)), ((45337/250000),(80871/200000)), ((56927/250000),(510301/1000000)), ((480589/1000000),(194391/250000)), ((121099/250000),(757077/1000000)), ((157639/200000),1), ((33677/250000),(79689/200000)), ((10757/40000),(131403/250000)), ((834889/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(303217/500000)⟩, ⟨7,12,true,(10757/40000)⟩, ⟨8,2,false,(435121/500000)⟩, ⟨9,5,false,(845371/1000000)⟩, ⟨9,13,true,(834889/1000000)⟩, ⟨10,9,false,(757077/1000000)⟩, ⟨11,7,true,(56927/250000)⟩, ⟨12,6,true,(45337/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((134731/1000000),(475597/1000000)), ((89991/500000),(114831/250000)), ((295511/500000),(435121/500000)), ((587069/1000000),(845371/1000000)), ((144371/250000),(435121/500000)), ((303217/500000),(845371/1000000)), ((45337/250000),(400151/1000000)), ((56927/250000),(497283/1000000)), ((49747/100000),(155467/200000)), ((494911/1000000),(757077/1000000)), ((157639/200000),1), ((33677/250000),(79689/200000)), ((10757/40000),(131403/250000)), ((834889/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,false,(400151/1000000)⟩, ⟨14,8,false,(155467/200000)⟩, ⟨15,9,true,(494911/1000000)⟩, ⟨16,8,true,(49747/100000)⟩, ⟨17,7,false,(497283/1000000)⟩, ⟨18,3,false,(845371/1000000)⟩, ⟨19,4,false,(435121/500000)⟩, ⟨20,0,true,(134731/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134731/1000000),(475597/1000000)), ((45337/250000),(114831/250000)), ((295511/500000),(869133/1000000)), ((587069/1000000),(422527/500000)), ((587069/1000000),(869133/1000000)), ((303217/500000),(422527/500000)), ((45337/250000),(400151/1000000)), ((56927/250000),(497283/1000000)), ((49747/100000),(155467/200000)), ((494911/1000000),(757077/1000000)), ((157639/200000),1), ((134731/1000000),(79689/200000)), ((10757/40000),(519713/1000000)), ((834889/1000000),1)]
def cutGroup3 : List Cut := [⟨21,11,true,(134731/1000000)⟩, ⟨22,2,false,(869133/1000000)⟩, ⟨23,4,false,(869133/1000000)⟩, ⟨24,3,false,(422527/500000)⟩, ⟨25,5,false,(422527/500000)⟩, ⟨26,1,true,(45337/250000)⟩, ⟨27,4,true,(587069/1000000)⟩, ⟨28,12,false,(519713/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((8451/62500),(469229/1000000)), ((45337/250000),(458093/1000000)), ((148097/250000),(869133/1000000)), ((146927/250000),(422527/500000)), ((587069/1000000),(869133/1000000)), ((303217/500000),(422527/500000)), ((45337/250000),(400151/1000000)), ((56927/250000),(497283/1000000)), ((49747/100000),(155467/200000)), ((494911/1000000),(757077/1000000)), ((99019/125000),1), ((8451/62500),(392077/1000000)), ((10757/40000),(519713/1000000)), ((834889/1000000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(8451/62500)⟩, ⟨1,3,true,(146927/250000)⟩, ⟨1,11,false,(392077/1000000)⟩, ⟨2,10,true,(99019/125000)⟩, ⟨3,0,false,(469229/1000000)⟩, ⟨4,11,true,(8451/62500)⟩, ⟨5,1,false,(458093/1000000)⟩, ⟨5,2,true,(148097/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((8451/62500),(469229/1000000)), ((45337/250000),(458093/1000000)), ((148097/250000),(173797/200000)), ((146927/250000),(422527/500000)), ((587069/1000000),(869133/1000000)), ((612373/1000000),(844373/1000000)), ((92343/500000),(400151/1000000)), ((28527/125000),(497283/1000000)), ((49747/100000),(155467/200000)), ((494911/1000000),(751903/1000000)), ((99019/125000),1), ((8451/62500),(392077/1000000)), ((271551/1000000),(519713/1000000)), ((168097/200000),1)]
def cutGroup5 : List Cut := [⟨6,5,true,(612373/1000000)⟩, ⟨7,12,true,(271551/1000000)⟩, ⟨8,2,false,(173797/200000)⟩, ⟨9,5,false,(844373/1000000)⟩, ⟨9,13,true,(168097/200000)⟩, ⟨10,9,false,(751903/1000000)⟩, ⟨11,7,true,(28527/125000)⟩, ⟨12,6,true,(92343/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((27049/200000),(469229/1000000)), ((45337/250000),(458093/1000000)), ((148097/250000),(173797/200000)), ((146927/250000),(844373/1000000)), ((587069/1000000),(173797/200000)), ((612373/1000000),(844373/1000000)), ((92343/500000),(49467/125000)), ((28527/125000),(494133/1000000)), ((249549/500000),(776097/1000000)), ((495419/1000000),(751903/1000000)), ((99019/125000),1), ((8451/62500),(392077/1000000)), ((271551/1000000),(519713/1000000)), ((168097/200000),1)]
def cutGroup6 : List Cut := [⟨13,6,false,(49467/125000)⟩, ⟨14,8,false,(776097/1000000)⟩, ⟨15,9,true,(495419/1000000)⟩, ⟨16,8,true,(249549/500000)⟩, ⟨17,7,false,(494133/1000000)⟩, ⟨18,3,false,(844373/1000000)⟩, ⟨19,4,false,(173797/200000)⟩, ⟨20,0,true,(27049/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((27049/200000),(469229/1000000)), ((92343/500000),(458093/1000000)), ((148097/250000),(434427/500000)), ((146927/250000),(844301/1000000)), ((146927/250000),(434427/500000)), ((612373/1000000),(844301/1000000)), ((92343/500000),(49467/125000)), ((28527/125000),(494133/1000000)), ((249549/500000),(776097/1000000)), ((495419/1000000),(751903/1000000)), ((99019/125000),1), ((27049/200000),(392077/1000000)), ((271551/1000000),(129337/250000)), ((168097/200000),1)]
def cutGroup7 : List Cut := [⟨21,11,true,(27049/200000)⟩, ⟨22,2,false,(434427/500000)⟩, ⟨23,4,false,(434427/500000)⟩, ⟨24,3,false,(844301/1000000)⟩, ⟨25,5,false,(844301/1000000)⟩, ⟨26,1,true,(92343/500000)⟩, ⟨27,4,true,(146927/250000)⟩, ⟨28,12,false,(129337/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((135931/1000000),(117119/250000)), ((92343/500000),(228907/500000)), ((297863/500000),(434427/500000)), ((294111/500000),(844301/1000000)), ((146927/250000),(434427/500000)), ((612373/1000000),(844301/1000000)), ((92343/500000),(49467/125000)), ((28527/125000),(494133/1000000)), ((249549/500000),(776097/1000000)), ((495419/1000000),(751903/1000000)), ((794093/1000000),1), ((135931/1000000),(97831/250000)), ((271551/1000000),(129337/250000)), ((168097/200000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(135931/1000000)⟩, ⟨1,3,true,(294111/500000)⟩, ⟨1,11,false,(97831/250000)⟩, ⟨2,10,true,(794093/1000000)⟩, ⟨3,0,false,(117119/250000)⟩, ⟨4,11,true,(135931/1000000)⟩, ⟨5,1,false,(228907/500000)⟩, ⟨5,2,true,(297863/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((135931/1000000),(117119/250000)), ((92343/500000),(228907/500000)), ((297863/500000),(868713/1000000)), ((294111/500000),(844301/1000000)), ((146927/250000),(434427/500000)), ((613129/1000000),(168839/200000)), ((186747/1000000),(49467/125000)), ((228931/1000000),(494133/1000000)), ((249549/500000),(776097/1000000)), ((495419/1000000),(375639/500000)), ((794093/1000000),1), ((135931/1000000),(97831/250000)), ((271957/1000000),(129337/250000)), ((841259/1000000),1)]
def cutGroup9 : List Cut := [⟨6,5,true,(613129/1000000)⟩, ⟨7,12,true,(271957/1000000)⟩, ⟨8,2,false,(868713/1000000)⟩, ⟨9,5,false,(168839/200000)⟩, ⟨9,13,true,(841259/1000000)⟩, ⟨10,9,false,(375639/500000)⟩, ⟨11,7,true,(228931/1000000)⟩, ⟨12,6,true,(186747/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((135959/1000000),(117119/250000)), ((92343/500000),(228907/500000)), ((297863/500000),(868713/1000000)), ((294111/500000),(168839/200000)), ((146927/250000),(868713/1000000)), ((613129/1000000),(168839/200000)), ((186747/1000000),(49279/125000)), ((228931/1000000),(493727/1000000)), ((499667/1000000),(775819/1000000)), ((248067/500000),(375639/500000)), ((794093/1000000),1), ((135931/1000000),(97831/250000)), ((271957/1000000),(129337/250000)), ((841259/1000000),1)]
def cutGroup10 : List Cut := [⟨13,6,false,(49279/125000)⟩, ⟨14,8,false,(775819/1000000)⟩, ⟨15,9,true,(248067/500000)⟩, ⟨16,8,true,(499667/1000000)⟩, ⟨17,7,false,(493727/1000000)⟩, ⟨18,3,false,(168839/200000)⟩, ⟨19,4,false,(868713/1000000)⟩, ⟨20,0,true,(135959/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,11,true,(135959/1000000)⟩, ⟨22,2,false,(54293/62500)⟩, ⟨23,4,false,(54293/62500)⟩, ⟨24,3,false,(844151/1000000)⟩, ⟨25,5,false,(844151/1000000)⟩, ⟨26,1,true,(186747/1000000)⟩, ⟨27,4,true,(294111/500000)⟩, ⟨28,12,false,(515899/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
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
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  exact coordinate_bounds p hbox hs hstate91


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-156599117/625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((13214873583/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-30256666289/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-34972678319/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-252798379113/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-28923233493/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-21198228383/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((8428769703/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-12361817037/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-9655143883/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-13697857947/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-41822170287/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((61985691711/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-222303986023/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-23804602713/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor1 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor2 : Polynomial := [(-1,[6]), (1,[1])]
namespace CoordinateRelation3
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation3
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), (2,[6, 9]), (-1,[1, 9]), (-2,[7, 8]), (1,[1, 7]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8]), ((-10137/20000),[])]
namespace CoordinateRelation4
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,8,4)]), (1,[(0,4,1)]), (1,[(8,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation4
def factor4 : Polynomial := [(-1,[11]), (1,[3, 10]), (-1,[0, 10]), (1,[5]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), (1,[5, 6]), (-1,[5, 8]), ((-2697/5000),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[1]), ((228907/500000),[])]
def factor18 : Polynomial := [(1,[3]), ((-294111/500000),[])]
def factor19 : Polynomial := [(1,[0]), ((-135959/1000000),[])]
def factor20 : Polynomial := [(1,[6]), ((-186747/1000000),[])]
def factor21 : Polynomial := [(1,[1]), ((-186747/1000000),[])]
def factor22 : Polynomial := [(-1,[9]), ((375639/500000),[])]
def factor23 : Polynomial := [(1,[9]), ((-248067/500000),[])]
def factor24 : Polynomial := [(-1,[8]), ((775819/1000000),[])]
def factor25 : Polynomial := [(1,[11]), ((-135959/1000000),[])]
def factor26 : Polynomial := [(-1,[0]), ((117119/250000),[])]
def factor27 : Polynomial := [(-1,[10]), (1,[])]
def factor28 : Polynomial := [(-1,[2]), ((54293/62500),[])]
def factor29 : Polynomial := [(-1,[3]), ((844151/1000000),[])]
def factor30 : Polynomial := [(-1,[4]), ((54293/62500),[])]
def factor31 : Polynomial := [(-1,[5]), ((844151/1000000),[])]
def factor32 : Polynomial := [(1,[4]), ((-294111/500000),[])]
def factor33 : Polynomial := [(-1,[13]), (1,[])]
def factor34 : Polynomial := [(1,[5]), ((-613129/1000000),[])]
def factor35 : Polynomial := [(-1,[12]), ((515899/1000000),[])]
def factor36 : Polynomial := [(1,[12]), ((-271957/1000000),[])]
def factor37 : Polynomial := [(1,[7]), ((-228931/1000000),[])]
def factor38 : Polynomial := [(1,[8]), ((-499667/1000000),[])]
def factor39 : Polynomial := [(1,[10]), ((-794093/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39], [(19,[17, 18]), (28,[19, 20]), (60,[21, 22]), (21,[17, 23]), (26,[19, 24]), (25,[21, 25]), (19,[26, 27]), (37,[28, 29]), (91,[28, 22]), (62,[28, 25]), (56,[29, 20]), (54,[29, 24]), (56,[18, 27]), (42,[30, 31]), (9,[30, 22]), (42,[32, 33]), (19,[31, 24]), (3,[34, 35]), (39,[31, 36]), (19,[20, 25]), (19,[37, 27]), (46,[37, 35]), (30,[38, 25]), (7,[23, 27]), (23,[22, 39]), (49,[38, 33]), (49,[27, 33]), (49,[25, 35]), (9,[0, 26]), (49,[1, 36]), (95,[2, 34]), (95,[2, 33]), (19,[3]), (19,[4]), (1,[5]), (73,[6]), (2,[7]), (35,[8]), (25,[9]), (100,[10]), (76,[11]), (95,[12]), (37,[13]), (91,[14]), (42,[15]), (49,[16])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation3.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation3.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation3.terms) hs (by decide +kernel) hr
    unfold factor3
    norm_num [CoordinateRelation3.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation4.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 3) (k := 4) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 8)
          (c := 4) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (8,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (8,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 8) (W 6) (W 7))
      norm_num [CoordinateRelation4.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (228907/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (294111/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (135959/1000000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (186747/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (186747/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (375639/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (248067/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (775819/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (135959/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (117119/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (54293/62500) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (844151/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (54293/62500) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (844151/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (294111/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (613129/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (515899/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (271957/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (228931/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (499667/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (794093/1000000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmppm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmppmm
