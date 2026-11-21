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

/-! The scalar contradiction of the AB/EF route Rppmmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmppmp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (682016637493/1000000000000)⟩, ⟨149, false, (437658156503/1000000000000)⟩, ⟨146, false, (126871/200000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (15339803951/25000000000)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨134, false, (859717/1000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨128, false, (6131736487/7812500000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨123, false, (120650104629/200000000000)⟩, ⟨234, false, (120650104629/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨14, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨13, false, (317172389611/500000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨28, false, (30631689823/62500000000)⟩, ⟨27, false, (104079000651/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (195373951771/500000000000)⟩, ⟨249, true, (59878624397/200000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (7446089237/20000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (682016637493/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((682016637493/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (437658156503/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((437658156503/1000000000000))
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
    cap_seed hs (3,8,9) true (146817209141/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((146817209141/250000000000))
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
    cap_seed hs (2,8,9) true (6595325281/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((6595325281/8000000000))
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
    cap_seed hs (2,1,8) false (6131736487/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((6131736487/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (6223332469/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((6223332469/8000000000))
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
    cap_seed hs (2,3,4) true (120650104629/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((120650104629/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (6941/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((6941/8000))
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
    cap_seed hs (0,2,8) true (30631689823/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((30631689823/62500000000))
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
    cap_seed hs (0,2,5) true (136085124449/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((136085124449/200000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (140283/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-140283/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (-1,[78, 589]), (1,[89, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 7 8 9
def clause : Clause := [[(1,[378, 69]), (-1,[789, 36]), (-1,[389, 67]), (-1,[379, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 7 8 9
def clause : Clause := [[(-1,[78, 259]), (-1,[789, 25]), (-1,[89, 257]), (1,[79, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(-1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (1,[179, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(1,[58, 679]), (-1,[589, 67]), (-1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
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
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (-1,[68, 79]), (1,[69, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 8 2 4 5 9
def clause : Clause := [[(-1,[245, 89]), (-1,[459, 28]), (-1,[259, 48]), (1,[249, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 7 0 1 8 9
def clause : Clause := [[(-1,[18, 379]), (-1,[189, 37]), (1,[89, 137]), (-1,[19, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(-1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (-1,[67, 589]), (1,[57, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C113

namespace C114
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (-1,[38, 269]), (1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 9 2 3 1 8
def clause : Clause := [[(-1,[123, 789]), (1,[138, 279]), (-1,[128, 379]), (-1,[238, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 5 6 0 7 8 9
def clause : Clause := [[(-1,[78, 569]), (-1,[789, 56]), (-1,[89, 567]), (1,[79, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 5 8 0 2 4 7
def clause : Clause := [[(-1,[24, 578]), (1,[247, 58]), (-1,[47, 258]), (-1,[27, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.supportPent (9,6,2,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C101.terms (by
      have h := p.upper_area.1
      norm_num [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C113.terms (by
      have h := p.upper_area.2
      norm_num [C113.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,2,7,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 95, 61], ⟨69, false, (342437/1000000)⟩⟩, ⟨.polynomial 1, [100, 75, 94, 89, 26], ⟨28, true, (108727/1000000)⟩⟩, ⟨.polynomial 2, [93, 80, 92, 82, 27], ⟨15, true, (108727/1000000)⟩⟩, ⟨.polynomial 3, [90, 79, 88, 84, 25], ⟨56, true, (12441/100000)⟩⟩, ⟨.polynomial 4, [89, 78, 86, 80, 26], ⟨69, true, (12441/100000)⟩⟩, ⟨.polynomial 5, [73, 66, 72, 69, 16], ⟨246, true, (165323/1000000)⟩⟩, ⟨.polynomial 6, [78, 63, 76, 64, 11], ⟨234, true, (127319/1000000)⟩⟩, ⟨.polynomial 6, [79, 64, 77, 65, 26], ⟨138, true, (64751/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (64751/500000)⟩, ⟨234, true, (127319/1000000)⟩, ⟨246, true, (165323/1000000)⟩, ⟨69, true, (12441/100000)⟩, ⟨56, true, (12441/100000)⟩, ⟨15, true, (108727/1000000)⟩, ⟨28, true, (108727/1000000)⟩, ⟨69, false, (342437/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [100, 51, 92, 66, 31], ⟨347, true, (59669/500000)⟩⟩, ⟨.polynomial 8, [77, 51, 3, 52, 11], ⟨247, true, (125981/1000000)⟩⟩, ⟨.polynomial 9, [101, 49, 7, 63, 17], ⟨59, true, (54393/500000)⟩⟩, ⟨.polynomial 10, [92, 56, 0, 57, 35], ⟨589, true, (118941/1000000)⟩⟩, ⟨.polynomial 11, [85, 51, 78, 65, 19], ⟨259, true, (2418/15625)⟩⟩, ⟨.polynomial 12, [85, 52, 76, 69, 27], ⟨139, true, (44583/200000)⟩⟩, ⟨.polynomial 13, [82, 53, 77, 63, 28], ⟨149, true, (7923/62500)⟩⟩, ⟨.polynomial 14, [13, 65, 89, 85, 25], ⟨38, true, (115083/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (115083/1000000)⟩, ⟨149, true, (7923/62500)⟩, ⟨139, true, (44583/200000)⟩, ⟨259, true, (2418/15625)⟩, ⟨589, true, (118941/1000000)⟩, ⟨59, true, (54393/500000)⟩, ⟨247, true, (125981/1000000)⟩, ⟨347, true, (59669/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [97, 49, 91, 4, 36], ⟨578, true, (28159/250000)⟩⟩, ⟨.polynomial 16, [95, 5, 91, 56, 17], ⟨59, true, (27713/250000)⟩⟩, ⟨.polynomial 17, [55, 117, 79, 109, 5, 107, 43], ⟨256, true, (26309/250000)⟩⟩, ⟨.polynomial 18, [92, 103, 73, 117, 84, 111, 43], ⟨237, true, (68917/500000)⟩⟩, ⟨.polynomial 19, [84, 102, 81, 106, 83, 105, 52], ⟨169, true, (115007/1000000)⟩⟩, ⟨.polynomial 20, [76, 105, 59, 113, 75, 106, 45], ⟨367, true, (27569/250000)⟩⟩, ⟨.polynomial 21, [55, 111, 72, 99, 73, 98, 21], ⟨378, true, (63143/500000)⟩⟩, ⟨.polynomial 22, [62, 16, 9, 92, 76, 91, 30], ⟨249, true, (306899/1000000)⟩⟩]
def state2 : List Endpoint := [⟨249, true, (306899/1000000)⟩, ⟨378, true, (63143/500000)⟩, ⟨367, true, (27569/250000)⟩, ⟨169, true, (115007/1000000)⟩, ⟨237, true, (68917/500000)⟩, ⟨256, true, (26309/250000)⟩, ⟨59, true, (27713/250000)⟩, ⟨578, true, (28159/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [110, 89, 67, 121, 108, 90, 41], ⟨17, true, (72209/500000)⟩⟩, ⟨.polynomial 24, [100, 12, 58, 122, 99, 90, 38], ⟨79, true, (10739/62500)⟩⟩, ⟨.polynomial 25, [70, 91, 68, 92, 69, 7, 43], ⟨167, true, (7373/62500)⟩⟩, ⟨.polynomial 26, [62, 14, 60, 93, 61, 92, 40], ⟨179, true, (98569/1000000)⟩⟩, ⟨.polynomial 27, [12, 91, 78, 124, 102, 100, 40], ⟨39, true, (320669/1000000)⟩⟩, ⟨.polynomial 28, [85, 90, 68, 100, 82, 93, 33], ⟨256, true, (1571/12500)⟩⟩, ⟨.polynomial 29, [83, 124, 12, 10, 1, 95, 57], ⟨279, true, (70483/500000)⟩⟩, ⟨.polynomial 30, [116, 91, 107, 7, 114, 92, 59], ⟨468, true, (76107/500000)⟩⟩]
def state3 : List Endpoint := [⟨468, true, (76107/500000)⟩, ⟨279, true, (70483/500000)⟩, ⟨256, true, (1571/12500)⟩, ⟨39, true, (320669/1000000)⟩, ⟨179, true, (98569/1000000)⟩, ⟨167, true, (7373/62500)⟩, ⟨79, true, (10739/62500)⟩, ⟨17, true, (72209/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨468, true, (76107/500000)⟩, ⟨279, true, (70483/500000)⟩, ⟨256, true, (1571/12500)⟩, ⟨179, true, (98569/1000000)⟩, ⟨167, true, (7373/62500)⟩, ⟨79, true, (10739/62500)⟩, ⟨17, true, (72209/500000)⟩, ⟨378, true, (63143/500000)⟩, ⟨367, true, (27569/250000)⟩, ⟨169, true, (115007/1000000)⟩, ⟨237, true, (68917/500000)⟩, ⟨59, true, (27713/250000)⟩, ⟨578, true, (28159/250000)⟩, ⟨38, true, (115083/1000000)⟩, ⟨149, true, (7923/62500)⟩, ⟨259, true, (2418/15625)⟩, ⟨589, true, (118941/1000000)⟩, ⟨247, true, (125981/1000000)⟩, ⟨347, true, (59669/500000)⟩, ⟨138, true, (64751/500000)⟩, ⟨234, true, (127319/1000000)⟩, ⟨246, true, (165323/1000000)⟩, ⟨69, true, (12441/100000)⟩, ⟨56, true, (12441/100000)⟩, ⟨149, false, (437658156503/1000000000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨134, false, (859717/1000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨123, false, (120650104629/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨14, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨13, false, (317172389611/500000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨28, false, (30631689823/62500000000)⟩, ⟨27, false, (104079000651/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 33, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 102, 104, 106, 107, 108, 109, 110, 111, 113, 116, 117, 121, 122, 123, 126, 127, 129, 131] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [87, 75, 85, 76, 86, 1, 47], ⟨678, true, (123011/1000000)⟩⟩, ⟨.polynomial 32, [82, 68, 15, 11, 79, 19, 36], ⟨137, true, (7137/50000)⟩⟩, ⟨.polynomial 33, [83, 56, 16, 82, 80, 65, 37], ⟨157, true, (7913/62500)⟩⟩, ⟨.polynomial 34, [16, 12, 69, 92, 87, 71, 47], ⟨168, true, (12463/100000)⟩⟩, ⟨.polynomial 35, [20, 91, 88, 59, 15, 3, 44], ⟨679, true, (51427/500000)⟩⟩, ⟨.polynomial 36, [25, 14, 78, 81, 88, 63, 41], ⟨369, true, (168263/1000000)⟩⟩, ⟨.polynomial 37, [104, 58, 86, 90, 102, 22, 37], ⟨57, true, (150013/1000000)⟩⟩, ⟨.polynomial 38, [104, 99, 28], ⟨24, true, (351323/1000000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (351323/1000000)⟩, ⟨57, true, (150013/1000000)⟩, ⟨369, true, (168263/1000000)⟩, ⟨679, true, (51427/500000)⟩, ⟨168, true, (12463/100000)⟩, ⟨157, true, (7913/62500)⟩, ⟨137, true, (7137/50000)⟩, ⟨678, true, (123011/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [105, 30, 84], ⟨29, true, (31041/100000)⟩⟩, ⟨.polynomial 40, [55, 2, 79], ⟨37, false, (78641/125000)⟩⟩, ⟨.polynomial 41, [103, 97, 18], ⟨37, true, (74069/250000)⟩⟩, ⟨.polynomial 42, [102, 4, 74], ⟨45, true, (336013/1000000)⟩⟩, ⟨.polynomial 43, [103, 18, 72], ⟨14, true, (165209/500000)⟩⟩, ⟨.polynomial 44, [105, 99, 13], ⟨48, true, (169107/500000)⟩⟩, ⟨.polynomial 45, [105, 19, 71], ⟨49, true, (5591/15625)⟩⟩, ⟨.polynomial 46, [104, 101, 11], ⟨18, true, (31063/100000)⟩⟩]
def state5 : List Endpoint := [⟨18, true, (31063/100000)⟩, ⟨49, true, (5591/15625)⟩, ⟨48, true, (169107/500000)⟩, ⟨14, true, (165209/500000)⟩, ⟨45, true, (336013/1000000)⟩, ⟨37, true, (74069/250000)⟩, ⟨37, false, (78641/125000)⟩, ⟨29, true, (31041/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [103, 102, 15], ⟨78, true, (309011/1000000)⟩⟩, ⟨.polynomial 48, [27, 97, 87], ⟨235, true, (161917/500000)⟩⟩, ⟨.polynomial 49, [54, 35, 78], ⟨127, false, (20023/31250)⟩⟩, ⟨.polynomial 50, [36, 20, 76], ⟨249, true, (359947/1000000)⟩⟩, ⟨.polynomial 51, [99, 96, 29], ⟨129, true, (301007/1000000)⟩⟩, ⟨.polynomial 52, [28, 88, 73], ⟨389, true, (156143/500000)⟩⟩, ⟨.polynomial 53, [82, 81, 26], ⟨146, true, (9499/31250)⟩⟩, ⟨.polynomial 54, [82, 80, 18], ⟨469, true, (144427/500000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (144427/500000)⟩, ⟨146, true, (9499/31250)⟩, ⟨389, true, (156143/500000)⟩, ⟨129, true, (301007/1000000)⟩, ⟨249, true, (359947/1000000)⟩, ⟨127, false, (20023/31250)⟩, ⟨235, true, (161917/500000)⟩, ⟨78, true, (309011/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [79, 36, 23], ⟨568, true, (328647/1000000)⟩⟩, ⟨.polynomial 56, [78, 28, 77], ⟨189, true, (284569/1000000)⟩⟩, ⟨.polynomial 57, [9, 75], ⟨278, true, (75909/500000)⟩⟩, ⟨.polynomial 58, [14, 70], ⟨15, true, (127679/1000000)⟩⟩, ⟨.polynomial 59, [7, 9], ⟨179, true, (112477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [78, 106, 116, 126, 117, 8, 0], ⟨169, true, (133653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 106, 52, 127, 125, 12, 99], ⟨356, true, (362591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 107, 53, 128, 20, 41, 98], ⟨367, true, (13933/100000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (13933/100000)⟩, ⟨356, true, (362591/1000000)⟩, ⟨169, true, (133653/1000000)⟩, ⟨179, true, (112477/1000000)⟩, ⟨15, true, (127679/1000000)⟩, ⟨278, true, (75909/500000)⟩, ⟨189, true, (284569/1000000)⟩, ⟨568, true, (328647/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 108, 54, 129, 25, 112, 86], ⟨567, true, (103033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 2, 56, 126, 19, 105, 95], ⟨468, true, (194947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 102, 123, 127, 17, 41, 87], ⟨678, true, (32387/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 3, 122, 128, 7, 106, 32], ⟨156, true, (190979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [78, 96, 42, 127, 28, 117], ⟨247, true, (133657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [78, 3, 123, 129, 25, 127], ⟨56, true, (1317/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [79, 4, 124, 130, 23, 122], ⟨69, true, (134489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [80, 5, 125, 131, 79, 101], ⟨568, false, (31693/50000)⟩⟩]
def state8 : List Endpoint := [⟨568, false, (31693/50000)⟩, ⟨69, true, (134489/1000000)⟩, ⟨56, true, (1317/10000)⟩, ⟨247, true, (133657/1000000)⟩, ⟨156, true, (190979/1000000)⟩, ⟨678, true, (32387/250000)⟩, ⟨468, true, (194947/1000000)⟩, ⟨567, true, (103033/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨568, false, (31693/50000)⟩, ⟨69, true, (134489/1000000)⟩, ⟨56, true, (1317/10000)⟩, ⟨247, true, (133657/1000000)⟩, ⟨156, true, (190979/1000000)⟩, ⟨678, true, (32387/250000)⟩, ⟨468, true, (194947/1000000)⟩, ⟨567, true, (103033/1000000)⟩, ⟨367, true, (13933/100000)⟩, ⟨169, true, (133653/1000000)⟩, ⟨15, true, (127679/1000000)⟩, ⟨278, true, (75909/500000)⟩, ⟨189, true, (284569/1000000)⟩, ⟨568, true, (328647/1000000)⟩, ⟨469, true, (144427/500000)⟩, ⟨146, true, (9499/31250)⟩, ⟨389, true, (156143/500000)⟩, ⟨129, true, (301007/1000000)⟩, ⟨249, true, (359947/1000000)⟩, ⟨235, true, (161917/500000)⟩, ⟨78, true, (309011/1000000)⟩, ⟨18, true, (31063/100000)⟩, ⟨45, true, (336013/1000000)⟩, ⟨29, true, (31041/100000)⟩, ⟨57, true, (150013/1000000)⟩, ⟨369, true, (168263/1000000)⟩, ⟨137, true, (7137/50000)⟩, ⟨279, true, (70483/500000)⟩, ⟨256, true, (1571/12500)⟩, ⟨79, true, (10739/62500)⟩, ⟨59, true, (27713/250000)⟩, ⟨578, true, (28159/250000)⟩, ⟨38, true, (115083/1000000)⟩, ⟨149, true, (7923/62500)⟩, ⟨259, true, (2418/15625)⟩, ⟨589, true, (118941/1000000)⟩, ⟨347, true, (59669/500000)⟩, ⟨138, true, (64751/500000)⟩, ⟨149, false, (437658156503/1000000000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨134, false, (859717/1000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨123, false, (120650104629/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨28, false, (30631689823/62500000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 28, 31, 33, 34, 38, 41, 42, 45, 51, 52, 53, 54, 55, 56, 58, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 90, 91, 92, 93, 96, 97, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 119, 120, 121, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 137, 139] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 13, 87, 2, 97, 19, 85], ⟨236, true, (58871/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [55, 14, 88, 3, 54, 36], ⟨689, false, (19693/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [56, 33, 22, 26, 99, 21, 87], ⟨237, true, (175213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [56, 66, 32, 23, 25, 73, 72], ⟨457, true, (14881/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [57, 67, 33, 24, 95, 39], ⟨578, true, (467/4000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 79, 87, 4, 39, 80, 70], ⟨569, true, (65597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [57, 2, 89, 9, 87, 20, 0], ⟨679, true, (4099/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 73, 34, 10, 92, 85, 23], ⟨378, true, (129281/1000000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (129281/1000000)⟩, ⟨679, true, (4099/31250)⟩, ⟨569, true, (65597/500000)⟩, ⟨578, true, (467/4000)⟩, ⟨457, true, (14881/125000)⟩, ⟨237, true, (175213/1000000)⟩, ⟨689, false, (19693/31250)⟩, ⟨236, true, (58871/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [55, 3, 19, 91, 31, 38, 94], ⟨79, true, (210517/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [56, 4, 20, 92, 26, 74, 21], ⟨179, true, (147119/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,9, false⟩, [56, 19, 91, 92, 69, 99], ⟨69, false, (337071/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [57, 20, 92, 93, 95, 29], ⟨246, true, (175401/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [58, 21, 93, 94, 97, 49, 28], ⟨368, true, (135569/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [59, 22, 94, 95, 63, 46], ⟨146, false, (552467/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [60, 23, 95, 96, 63, 52], ⟨469, false, (76473/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,2, true⟩, [60, 78, 42, 26, 75, 74], ⟨27, false, (462271/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, false, (462271/1000000)⟩, ⟨469, false, (76473/125000)⟩, ⟨146, false, (552467/1000000)⟩, ⟨368, true, (135569/1000000)⟩, ⟨246, true, (175401/1000000)⟩, ⟨69, false, (337071/1000000)⟩, ⟨179, true, (147119/1000000)⟩, ⟨79, true, (210517/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 84, 42, 52, 91, 85, 81], ⟨579, true, (707/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [60, 83, 90, 53, 16, 5, 98], ⟨267, true, (106437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 84, 91, 54, 92, 33, 27], ⟨167, true, (126001/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [58, 82, 92, 11, 114, 40, 108], ⟨17, true, (78459/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 87, 88, 104, 8], ⟨247, true, (146351/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,8, false⟩, [6, 14, 87, 88, 99, 8, 37], ⟨378, true, (26561/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [20, 85, 15, 27, 93, 92, 91], ⟨457, true, (120449/1000000)⟩⟩, ⟨.polynomial 60, [109, 82], ⟨289, true, (204909/500000)⟩⟩]
def state11 : List Endpoint := [⟨289, true, (204909/500000)⟩, ⟨457, true, (120449/1000000)⟩, ⟨378, true, (26561/200000)⟩, ⟨247, true, (146351/1000000)⟩, ⟨17, true, (78459/500000)⟩, ⟨167, true, (126001/1000000)⟩, ⟨267, true, (106437/1000000)⟩, ⟨579, true, (707/6250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨289, true, (204909/500000)⟩, ⟨457, true, (120449/1000000)⟩, ⟨378, true, (26561/200000)⟩, ⟨247, true, (146351/1000000)⟩, ⟨17, true, (78459/500000)⟩, ⟨167, true, (126001/1000000)⟩, ⟨267, true, (106437/1000000)⟩, ⟨579, true, (707/6250)⟩, ⟨27, false, (462271/1000000)⟩, ⟨146, false, (552467/1000000)⟩, ⟨69, false, (337071/1000000)⟩, ⟨179, true, (147119/1000000)⟩, ⟨79, true, (210517/1000000)⟩, ⟨679, true, (4099/31250)⟩, ⟨569, true, (65597/500000)⟩, ⟨237, true, (175213/1000000)⟩, ⟨236, true, (58871/500000)⟩, ⟨568, false, (31693/50000)⟩, ⟨69, true, (134489/1000000)⟩, ⟨56, true, (1317/10000)⟩, ⟨156, true, (190979/1000000)⟩, ⟨678, true, (32387/250000)⟩, ⟨468, true, (194947/1000000)⟩, ⟨567, true, (103033/1000000)⟩, ⟨367, true, (13933/100000)⟩, ⟨169, true, (133653/1000000)⟩, ⟨15, true, (127679/1000000)⟩, ⟨18, true, (31063/100000)⟩, ⟨57, true, (150013/1000000)⟩, ⟨369, true, (168263/1000000)⟩, ⟨256, true, (1571/12500)⟩, ⟨38, true, (115083/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨28, false, (30631689823/62500000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (140283/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 17, 18, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 45, 48, 49, 52, 56, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 120, 121] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [73, 38], ⟨249, true, (9837/25000)⟩⟩, ⟨.polynomial 62, [77, 24], ⟨35, true, (702883/1000000)⟩⟩, ⟨.polynomial 63, [78, 25], ⟨58, true, (702883/1000000)⟩⟩, ⟨.polynomial 64, [79, 16], ⟨89, true, (365509/500000)⟩⟩, ⟨.polynomial 65, [10, 62], ⟨124, true, (706287/1000000)⟩⟩, ⟨.polynomial 66, [87, 24, 35], ⟨25, true, (17519/50000)⟩⟩, ⟨.polynomial 67, [88, 82, 12], ⟨27, true, (292437/1000000)⟩⟩, ⟨.polynomial 0, [89, 25, 77], ⟨29, true, (320489/1000000)⟩⟩]
def state12 : List Endpoint := [⟨29, true, (320489/1000000)⟩, ⟨27, true, (292437/1000000)⟩, ⟨25, true, (17519/50000)⟩, ⟨124, true, (706287/1000000)⟩, ⟨89, true, (365509/500000)⟩, ⟨58, true, (702883/1000000)⟩, ⟨35, true, (702883/1000000)⟩, ⟨249, true, (9837/25000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [89, 84, 32], ⟨37, true, (32533/100000)⟩⟩, ⟨.polynomial 69, [90, 27, 38], ⟨39, true, (49469/125000)⟩⟩, ⟨.polynomial 70, [89, 38, 11], ⟨45, true, (181731/500000)⟩⟩, ⟨.polynomial 71, [90, 15, 70], ⟨14, true, (171459/500000)⟩⟩, ⟨.polynomial 72, [92, 87, 34], ⟨48, true, (380947/1000000)⟩⟩, ⟨.polynomial 73, [92, 25, 70], ⟨49, true, (396517/1000000)⟩⟩, ⟨.polynomial 74, [90, 89, 35], ⟨78, true, (78887/250000)⟩⟩, ⟨.polynomial 75, [59, 27, 69], ⟨78, false, (141027/250000)⟩⟩]
def state13 : List Endpoint := [⟨78, false, (141027/250000)⟩, ⟨78, true, (78887/250000)⟩, ⟨49, true, (396517/1000000)⟩, ⟨48, true, (380947/1000000)⟩, ⟨14, true, (171459/500000)⟩, ⟨45, true, (181731/500000)⟩, ⟨39, true, (49469/125000)⟩, ⟨37, true, (32533/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [31, 88, 81], ⟨235, true, (361213/1000000)⟩⟩, ⟨.polynomial 77, [33, 88, 81], ⟨123, true, (151871/500000)⟩⟩, ⟨.polynomial 78, [21, 90, 19], ⟨245, true, (1799/5000)⟩⟩, ⟨.polynomial 79, [49, 90, 39], ⟨125, true, (409659/1000000)⟩⟩, ⟨.polynomial 80, [91, 90, 45], ⟨129, true, (319653/1000000)⟩⟩, ⟨.polynomial 81, [86, 84, 28], ⟨359, true, (3739/12500)⟩⟩, ⟨.polynomial 82, [24, 85, 76], ⟨389, true, (63761/200000)⟩⟩, ⟨.polynomial 83, [24, 81, 46], ⟨456, true, (158241/500000)⟩⟩]
def state14 : List Endpoint := [⟨456, true, (158241/500000)⟩, ⟨389, true, (63761/200000)⟩, ⟨359, true, (3739/12500)⟩, ⟨129, true, (319653/1000000)⟩, ⟨125, true, (409659/1000000)⟩, ⟨245, true, (1799/5000)⟩, ⟨123, true, (151871/500000)⟩, ⟨235, true, (361213/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 84, [83, 82, 29], ⟨146, true, (312001/1000000)⟩⟩, ⟨.polynomial 85, [80, 36, 79], ⟨189, true, (333119/1000000)⟩⟩, ⟨.polynomial 1, [109, 22, 18, 57, 74], ⟨28, true, (31501/250000)⟩⟩, ⟨.polynomial 86, [55, 102, 24, 103, 11], ⟨56, true, (14061/100000)⟩⟩, ⟨.polynomial 87, [104, 24, 103, 40, 12], ⟨69, true, (155223/1000000)⟩⟩, ⟨.polynomial 5, [24, 99, 28, 100, 67], ⟨246, true, (91513/500000)⟩⟩, ⟨.polynomial 8, [25, 88, 0, 89, 39], ⟨247, true, (149703/1000000)⟩⟩, ⟨.polynomial 9, [29, 87, 57, 9, 66], ⟨59, true, (118741/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (118741/1000000)⟩, ⟨247, true, (149703/1000000)⟩, ⟨246, true, (91513/500000)⟩, ⟨69, true, (155223/1000000)⟩, ⟨56, true, (14061/100000)⟩, ⟨28, true, (31501/250000)⟩, ⟨189, true, (333119/1000000)⟩, ⟨146, true, (312001/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 10, [29, 92, 0, 93, 79], ⟨589, true, (30433/250000)⟩⟩, ⟨.polynomial 11, [16, 89, 13, 11, 68], ⟨259, true, (179019/1000000)⟩⟩, ⟨.polynomial 13, [29, 90, 13, 96, 74], ⟨149, true, (67569/500000)⟩⟩, ⟨.polynomial 14, [8, 12, 31, 109, 72], ⟨38, true, (13119/100000)⟩⟩, ⟨.polynomial 15, [33, 90, 21, 3, 80], ⟨578, true, (59807/500000)⟩⟩, ⟨.polynomial 19, [108, 23, 107, 25, 16, 117, 90], ⟨169, true, (72761/500000)⟩⟩, ⟨.polynomial 21, [92, 119, 15, 114, 101, 113, 48], ⟨378, true, (69639/500000)⟩⟩, ⟨.polynomial 88, [20, 35, 99, 12, 5, 26, 84], ⟨249, true, (395257/1000000)⟩⟩]
def state16 : List Endpoint := [⟨249, true, (395257/1000000)⟩, ⟨378, true, (69639/500000)⟩, ⟨169, true, (72761/500000)⟩, ⟨578, true, (59807/500000)⟩, ⟨38, true, (13119/100000)⟩, ⟨149, true, (67569/500000)⟩, ⟨259, true, (179019/1000000)⟩, ⟨589, true, (30433/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [28, 112, 99, 34, 119, 20, 83], ⟨17, true, (41973/250000)⟩⟩, ⟨.polynomial 25, [16, 113, 99, 21, 100, 71, 84], ⟨167, true, (64491/500000)⟩⟩, ⟨.polynomial 28, [108, 112, 98, 58, 20, 113, 75], ⟨256, true, (65863/500000)⟩⟩, ⟨.polynomial 29, [21, 36, 11, 58, 33, 115, 92], ⟨279, true, (166353/1000000)⟩⟩, ⟨.polynomial 30, [124, 44, 119, 4, 31, 114, 94], ⟨468, true, (208729/1000000)⟩⟩, ⟨.polynomial 31, [121, 45, 30, 115, 120, 1, 95], ⟨678, true, (78467/500000)⟩⟩, ⟨.polynomial 89, [35, 7, 107, 37, 33, 111, 91], ⟨347, true, (134051/1000000)⟩⟩, ⟨.polynomial 90, [74, 110, 21, 38, 124, 8, 91], ⟨137, true, (173133/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (173133/1000000)⟩, ⟨347, true, (134051/1000000)⟩, ⟨678, true, (78467/500000)⟩, ⟨468, true, (208729/1000000)⟩, ⟨279, true, (166353/1000000)⟩, ⟨256, true, (65863/500000)⟩, ⟨167, true, (64491/500000)⟩, ⟨17, true, (41973/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨137, true, (173133/1000000)⟩, ⟨347, true, (134051/1000000)⟩, ⟨678, true, (78467/500000)⟩, ⟨468, true, (208729/1000000)⟩, ⟨279, true, (166353/1000000)⟩, ⟨256, true, (65863/500000)⟩, ⟨167, true, (64491/500000)⟩, ⟨17, true, (41973/250000)⟩, ⟨378, true, (69639/500000)⟩, ⟨169, true, (72761/500000)⟩, ⟨578, true, (59807/500000)⟩, ⟨38, true, (13119/100000)⟩, ⟨149, true, (67569/500000)⟩, ⟨589, true, (30433/250000)⟩, ⟨59, true, (118741/1000000)⟩, ⟨247, true, (149703/1000000)⟩, ⟨69, true, (155223/1000000)⟩, ⟨56, true, (14061/100000)⟩, ⟨189, true, (333119/1000000)⟩, ⟨456, true, (158241/500000)⟩, ⟨389, true, (63761/200000)⟩, ⟨359, true, (3739/12500)⟩, ⟨129, true, (319653/1000000)⟩, ⟨123, true, (151871/500000)⟩, ⟨235, true, (361213/1000000)⟩, ⟨78, false, (141027/250000)⟩, ⟨78, true, (78887/250000)⟩, ⟨48, true, (380947/1000000)⟩, ⟨45, true, (181731/500000)⟩, ⟨37, true, (32533/100000)⟩, ⟨27, true, (292437/1000000)⟩, ⟨25, true, (17519/50000)⟩, ⟨124, true, (706287/1000000)⟩, ⟨89, true, (365509/500000)⟩, ⟨58, true, (702883/1000000)⟩, ⟨35, true, (702883/1000000)⟩, ⟨457, true, (120449/1000000)⟩, ⟨267, true, (106437/1000000)⟩, ⟨579, true, (707/6250)⟩, ⟨27, false, (462271/1000000)⟩, ⟨146, false, (552467/1000000)⟩, ⟨179, true, (147119/1000000)⟩, ⟨79, true, (210517/1000000)⟩, ⟨679, true, (4099/31250)⟩, ⟨569, true, (65597/500000)⟩, ⟨237, true, (175213/1000000)⟩, ⟨568, false, (31693/50000)⟩, ⟨567, true, (103033/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨48, false, (363671/500000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨28, false, (30631689823/62500000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨345, true, (127859/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 24, 25, 26, 27, 30, 31, 32, 33, 35, 37, 39, 41, 42, 43, 44, 45, 46, 49, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 71, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 33, [32, 38, 12, 86, 22, 36, 57], ⟨157, true, (162119/1000000)⟩⟩, ⟨.polynomial 34, [12, 10, 21, 92, 34, 79, 65], ⟨168, true, (140251/1000000)⟩⟩, ⟨.polynomial 91, [98, 46, 26, 18, 37, 86, 70], ⟨369, true, (196403/1000000)⟩⟩, ⟨.polynomial 92, [99, 13, 27, 29, 34, 11, 68], ⟨278, true, (199399/1000000)⟩⟩, ⟨.polynomial 93, [32, 74, 80, 46, 31, 42, 65], ⟨479, true, (111191/1000000)⟩⟩, ⟨.polynomial 37, [36, 75, 91, 38, 35, 18, 58], ⟨57, true, (16517/100000)⟩⟩, ⟨.polynomial 39, [101, 22, 90], ⟨29, true, (341223/1000000)⟩⟩, ⟨.polynomial 40, [72, 1, 86], ⟨37, false, (613971/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, false, (613971/1000000)⟩, ⟨29, true, (341223/1000000)⟩, ⟨57, true, (16517/100000)⟩, ⟨479, true, (111191/1000000)⟩, ⟨278, true, (199399/1000000)⟩, ⟨369, true, (196403/1000000)⟩, ⟨168, true, (140251/1000000)⟩, ⟨157, true, (162119/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 42, [100, 2, 44], ⟨45, true, (378619/1000000)⟩⟩, ⟨.polynomial 43, [101, 16, 83], ⟨14, true, (88473/250000)⟩⟩, ⟨.polynomial 44, [103, 98, 13], ⟨48, true, (394729/1000000)⟩⟩, ⟨.polynomial 46, [102, 99, 9], ⟨18, true, (326251/1000000)⟩⟩, ⟨.polynomial 47, [101, 100, 14], ⟨78, true, (171467/500000)⟩⟩, ⟨.polynomial 94, [101, 29, 73], ⟨689, false, (309701/500000)⟩⟩, ⟨.polynomial 95, [1, 74, 84], ⟨79, false, (431691/1000000)⟩⟩, ⟨.polynomial 50, [30, 19, 10], ⟨249, true, (427247/1000000)⟩⟩]
def state19 : List Endpoint := [⟨249, true, (427247/1000000)⟩, ⟨79, false, (431691/1000000)⟩, ⟨689, false, (309701/500000)⟩, ⟨78, true, (171467/500000)⟩, ⟨18, true, (326251/1000000)⟩, ⟨48, true, (394729/1000000)⟩, ⟨14, true, (88473/250000)⟩, ⟨45, true, (378619/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [101, 100, 25], ⟨129, true, (165761/500000)⟩⟩, ⟨.polynomial 96, [13, 21, 87], ⟨289, true, (7168/15625)⟩⟩, ⟨.polynomial 52, [26, 95, 88], ⟨389, true, (162639/500000)⟩⟩, ⟨.polynomial 53, [93, 92, 25], ⟨146, true, (157491/500000)⟩⟩, ⟨.polynomial 54, [93, 15, 63], ⟨469, true, (335359/1000000)⟩⟩, ⟨.polynomial 55, [68, 31, 23], ⟨568, true, (379581/1000000)⟩⟩, ⟨.polynomial 58, [12, 85], ⟨15, true, (136749/1000000)⟩⟩, ⟨.polynomial 97, [47, 82], ⟨234, true, (9093/62500)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (9093/62500)⟩, ⟨15, true, (136749/1000000)⟩, ⟨568, true, (379581/1000000)⟩, ⟨469, true, (335359/1000000)⟩, ⟨146, true, (157491/500000)⟩, ⟨389, true, (162639/500000)⟩, ⟨289, true, (7168/15625)⟩, ⟨129, true, (165761/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 98, [5, 74], ⟨358, true, (22897/200000)⟩⟩, ⟨.polynomial 99, [46, 73], ⟨589, true, (25481/200000)⟩⟩, ⟨.polynomial 100, [45, 66], ⟨145, true, (145567/1000000)⟩⟩, ⟨.polynomial 101, [0], ⟨134, false, (854433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [67, 65, 117, 123, 118, 11, 69], ⟨169, true, (151873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [95, 113, 45, 124, 64, 53, 50], ⟨356, true, (388417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [96, 114, 46, 125, 59, 75, 107], ⟨367, true, (158037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [97, 115, 47, 126, 25, 117, 69], ⟨567, true, (54621/500000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (54621/500000)⟩, ⟨367, true, (158037/1000000)⟩, ⟨356, true, (388417/1000000)⟩, ⟨169, true, (151873/1000000)⟩, ⟨134, false, (854433/1000000)⟩, ⟨145, true, (145567/1000000)⟩, ⟨589, true, (25481/200000)⟩, ⟨358, true, (22897/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [97, 2, 49, 126, 21, 113, 108], ⟨468, true, (113689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 2, 122, 127, 10, 113, 32], ⟨156, true, (204773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [26, 3, 123, 128, 48, 55, 72], ⟨569, true, (7137/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [97, 2, 123, 128, 100, 118, 10], ⟨356, false, (309063/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [97, 14, 124, 53, 71, 47], ⟨36, true, (48301/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [98, 15, 125, 54, 133, 61, 124], ⟨236, true, (121749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [99, 48, 25, 32, 134, 62, 125], ⟨237, true, (49753/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [64, 41, 127, 128, 33, 73], ⟨56, true, (35777/250000)⟩⟩]
def state22 : List Endpoint := [⟨56, true, (35777/250000)⟩, ⟨237, true, (49753/250000)⟩, ⟨236, true, (121749/1000000)⟩, ⟨36, true, (48301/500000)⟩, ⟨356, false, (309063/500000)⟩, ⟨569, true, (7137/50000)⟩, ⟨156, true, (204773/1000000)⟩, ⟨468, true, (113689/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨56, true, (35777/250000)⟩, ⟨237, true, (49753/250000)⟩, ⟨236, true, (121749/1000000)⟩, ⟨36, true, (48301/500000)⟩, ⟨356, false, (309063/500000)⟩, ⟨569, true, (7137/50000)⟩, ⟨156, true, (204773/1000000)⟩, ⟨468, true, (113689/500000)⟩, ⟨567, true, (54621/500000)⟩, ⟨367, true, (158037/1000000)⟩, ⟨169, true, (151873/1000000)⟩, ⟨134, false, (854433/1000000)⟩, ⟨145, true, (145567/1000000)⟩, ⟨589, true, (25481/200000)⟩, ⟨234, true, (9093/62500)⟩, ⟨15, true, (136749/1000000)⟩, ⟨469, true, (335359/1000000)⟩, ⟨146, true, (157491/500000)⟩, ⟨389, true, (162639/500000)⟩, ⟨289, true, (7168/15625)⟩, ⟨129, true, (165761/500000)⟩, ⟨249, true, (427247/1000000)⟩, ⟨79, false, (431691/1000000)⟩, ⟨689, false, (309701/500000)⟩, ⟨78, true, (171467/500000)⟩, ⟨18, true, (326251/1000000)⟩, ⟨14, true, (88473/250000)⟩, ⟨45, true, (378619/1000000)⟩, ⟨29, true, (341223/1000000)⟩, ⟨57, true, (16517/100000)⟩, ⟨479, true, (111191/1000000)⟩, ⟨278, true, (199399/1000000)⟩, ⟨369, true, (196403/1000000)⟩, ⟨137, true, (173133/1000000)⟩, ⟨347, true, (134051/1000000)⟩, ⟨678, true, (78467/500000)⟩, ⟨279, true, (166353/1000000)⟩, ⟨256, true, (65863/500000)⟩, ⟨38, true, (13119/100000)⟩, ⟨149, true, (67569/500000)⟩, ⟨59, true, (118741/1000000)⟩, ⟨247, true, (149703/1000000)⟩, ⟨69, true, (155223/1000000)⟩, ⟨189, true, (333119/1000000)⟩, ⟨456, true, (158241/500000)⟩, ⟨359, true, (3739/12500)⟩, ⟨123, true, (151871/500000)⟩, ⟨124, true, (706287/1000000)⟩, ⟨89, true, (365509/500000)⟩, ⟨58, true, (702883/1000000)⟩, ⟨79, true, (210517/1000000)⟩, ⟨568, false, (31693/50000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨28, false, (30631689823/62500000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 44, 45, 51, 52, 54, 55, 56, 58, 59, 61, 63, 72, 73, 74, 82, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [64, 73, 50, 24, 28, 57], ⟨279, false, (373617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,8, false⟩, [65, 74, 51, 25, 39, 19], ⟨378, true, (14263/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 75, 52, 26, 29, 81, 80], ⟨457, true, (24723/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [67, 76, 53, 27, 52, 16], ⟨578, true, (125699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 1, 92, 45, 90, 20, 9], ⟨679, true, (142079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [64, 1, 36, 93, 25, 80, 48], ⟨179, true, (160247/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 16, 92, 93, 53, 27], ⟨246, true, (94323/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [65, 17, 93, 94, 69, 46], ⟨146, false, (275537/500000)⟩⟩]
def state23 : List Endpoint := [⟨146, false, (275537/500000)⟩, ⟨246, true, (94323/500000)⟩, ⟨179, true, (160247/1000000)⟩, ⟨679, true, (142079/1000000)⟩, ⟨578, true, (125699/1000000)⟩, ⟨457, true, (24723/200000)⟩, ⟨378, true, (14263/100000)⟩, ⟨279, false, (373617/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,2, true⟩, [65, 81, 44, 39, 78, 77], ⟨27, false, (461091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 86, 42, 43, 54, 87, 84], ⟨579, true, (57717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 40, 90, 44, 56, 57, 30], ⟨127, true, (359249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [67, 41, 91, 45, 13, 4, 97], ⟨267, true, (54653/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 42, 92, 46, 93, 29, 22], ⟨167, true, (131483/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 0, 89, 90, 60, 6], ⟨247, true, (15103/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [65, 49, 10, 22, 54, 56, 62], ⟨79, true, (231497/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [38, 88, 10, 50, 59, 94, 93], ⟨457, true, (63277/500000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (63277/500000)⟩, ⟨79, true, (231497/1000000)⟩, ⟨247, true, (15103/100000)⟩, ⟨167, true, (131483/1000000)⟩, ⟨267, true, (54653/500000)⟩, ⟨127, true, (359249/1000000)⟩, ⟨579, true, (57717/500000)⟩, ⟨27, false, (461091/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [107, 24], ⟨35, true, (177273/250000)⟩⟩, ⟨.polynomial 63, [108, 25], ⟨58, true, (177273/250000)⟩⟩, ⟨.polynomial 64, [109, 13], ⟨89, true, (741929/1000000)⟩⟩, ⟨.polynomial 65, [7, 95], ⟨124, true, (177289/250000)⟩⟩, ⟨.polynomial 66, [116, 20, 57], ⟨25, true, (183917/500000)⟩⟩, ⟨.polynomial 67, [117, 112, 9], ⟨27, true, (147653/500000)⟩⟩, ⟨.polynomial 68, [25, 113, 31], ⟨37, true, (347639/1000000)⟩⟩, ⟨.polynomial 69, [26, 65, 55], ⟨39, true, (112057/250000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (112057/250000)⟩, ⟨37, true, (347639/1000000)⟩, ⟨27, true, (147653/500000)⟩, ⟨25, true, (183917/500000)⟩, ⟨124, true, (177289/250000)⟩, ⟨89, true, (741929/1000000)⟩, ⟨58, true, (177273/250000)⟩, ⟨35, true, (177273/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 70, [118, 53, 8], ⟨45, true, (96181/250000)⟩⟩, ⟨.polynomial 72, [120, 115, 32], ⟨48, true, (206689/500000)⟩⟩, ⟨.polynomial 73, [120, 11, 56], ⟨49, true, (54461/125000)⟩⟩, ⟨.polynomial 75, [91, 12, 100], ⟨78, false, (67891/125000)⟩⟩, ⟨.polynomial 76, [29, 116, 110], ⟨235, true, (96253/250000)⟩⟩, ⟨.polynomial 77, [31, 116, 110], ⟨123, true, (307749/1000000)⟩⟩, ⟨.polynomial 102, [16, 66, 60], ⟨249, true, (214287/500000)⟩⟩, ⟨.polynomial 79, [68, 118, 37], ⟨125, true, (429499/1000000)⟩⟩]
def state26 : List Endpoint := [⟨125, true, (429499/1000000)⟩, ⟨249, true, (214287/500000)⟩, ⟨123, true, (307749/1000000)⟩, ⟨235, true, (96253/250000)⟩, ⟨78, false, (67891/125000)⟩, ⟨49, true, (54461/125000)⟩, ⟨48, true, (206689/500000)⟩, ⟨45, true, (96181/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨125, true, (429499/1000000)⟩, ⟨249, true, (214287/500000)⟩, ⟨123, true, (307749/1000000)⟩, ⟨235, true, (96253/250000)⟩, ⟨78, false, (67891/125000)⟩, ⟨49, true, (54461/125000)⟩, ⟨48, true, (206689/500000)⟩, ⟨45, true, (96181/250000)⟩, ⟨39, true, (112057/250000)⟩, ⟨37, true, (347639/1000000)⟩, ⟨27, true, (147653/500000)⟩, ⟨25, true, (183917/500000)⟩, ⟨124, true, (177289/250000)⟩, ⟨89, true, (741929/1000000)⟩, ⟨58, true, (177273/250000)⟩, ⟨35, true, (177273/250000)⟩, ⟨457, true, (63277/500000)⟩, ⟨79, true, (231497/1000000)⟩, ⟨167, true, (131483/1000000)⟩, ⟨267, true, (54653/500000)⟩, ⟨127, true, (359249/1000000)⟩, ⟨579, true, (57717/500000)⟩, ⟨27, false, (461091/1000000)⟩, ⟨146, false, (275537/500000)⟩, ⟨179, true, (160247/1000000)⟩, ⟨679, true, (142079/1000000)⟩, ⟨378, true, (14263/100000)⟩, ⟨279, false, (373617/1000000)⟩, ⟨56, true, (35777/250000)⟩, ⟨237, true, (49753/250000)⟩, ⟨236, true, (121749/1000000)⟩, ⟨356, false, (309063/500000)⟩, ⟨567, true, (54621/500000)⟩, ⟨367, true, (158037/1000000)⟩, ⟨169, true, (151873/1000000)⟩, ⟨145, true, (145567/1000000)⟩, ⟨589, true, (25481/200000)⟩, ⟨234, true, (9093/62500)⟩, ⟨15, true, (136749/1000000)⟩, ⟨289, true, (7168/15625)⟩, ⟨79, false, (431691/1000000)⟩, ⟨689, false, (309701/500000)⟩, ⟨78, true, (171467/500000)⟩, ⟨18, true, (326251/1000000)⟩, ⟨14, true, (88473/250000)⟩, ⟨29, true, (341223/1000000)⟩, ⟨57, true, (16517/100000)⟩, ⟨479, true, (111191/1000000)⟩, ⟨256, true, (65863/500000)⟩, ⟨38, true, (13119/100000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨135, false, (872141/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 32, 33, 34, 36, 40, 41, 42, 44, 45, 46, 47, 51, 54, 55, 56, 57, 58, 60, 61, 62, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [84, 83, 34], ⟨129, true, (337873/1000000)⟩⟩, ⟨.polynomial 81, [80, 78, 22], ⟨359, true, (150717/500000)⟩⟩, ⟨.polynomial 82, [28, 79, 72], ⟨389, true, (32863/100000)⟩⟩, ⟨.polynomial 83, [19, 76, 35], ⟨456, true, (82199/250000)⟩⟩, ⟨.polynomial 84, [78, 77, 22], ⟨146, true, (317483/1000000)⟩⟩, ⟨.polynomial 103, [78, 52, 30], ⟨469, true, (34627/100000)⟩⟩, ⟨.polynomial 85, [77, 30, 76], ⟨189, true, (346247/1000000)⟩⟩, ⟨.polynomial 1, [101, 20, 52, 56, 72], ⟨28, true, (68347/500000)⟩⟩]
def state27 : List Endpoint := [⟨28, true, (68347/500000)⟩, ⟨189, true, (346247/1000000)⟩, ⟨469, true, (34627/100000)⟩, ⟨146, true, (317483/1000000)⟩, ⟨456, true, (82199/250000)⟩, ⟨389, true, (32863/100000)⟩, ⟨359, true, (150717/500000)⟩, ⟨129, true, (337873/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 104, [23, 95, 57, 36, 71], ⟨36, true, (19529/200000)⟩⟩, ⟨.polynomial 86, [55, 96, 23, 97, 13], ⟨56, true, (1497/10000)⟩⟩, ⟨.polynomial 87, [98, 23, 97, 27, 14], ⟨69, true, (4167/25000)⟩⟩, ⟨.polynomial 5, [23, 94, 12, 95, 67], ⟨246, true, (5917/31250)⟩⟩, ⟨.polynomial 8, [24, 85, 0, 86, 35], ⟨247, true, (9477/62500)⟩⟩, ⟨.polynomial 9, [28, 85, 51, 11, 66], ⟨59, true, (122877/1000000)⟩⟩, ⟨.polynomial 13, [26, 86, 13, 49, 72], ⟨149, true, (35193/250000)⟩⟩, ⟨.polynomial 105, [24, 85, 57, 92, 55], ⟨378, true, (148771/1000000)⟩⟩]
def state28 : List Endpoint := [⟨378, true, (148771/1000000)⟩, ⟨149, true, (35193/250000)⟩, ⟨59, true, (122877/1000000)⟩, ⟨247, true, (9477/62500)⟩, ⟨246, true, (5917/31250)⟩, ⟨69, true, (4167/25000)⟩, ⟨56, true, (1497/10000)⟩, ⟨36, true, (19529/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 106, [62, 86, 58, 37, 56], ⟨578, true, (127283/1000000)⟩⟩, ⟨.polynomial 14, [9, 14, 30, 103, 72], ⟨38, true, (17273/125000)⟩⟩, ⟨.polynomial 19, [102, 23, 101, 62, 17, 110, 87], ⟨169, true, (38729/250000)⟩⟩, ⟨.polynomial 23, [63, 104, 93, 30, 110, 19, 80], ⟨17, true, (175239/1000000)⟩⟩, ⟨.polynomial 25, [15, 105, 93, 20, 94, 68, 81], ⟨167, true, (33439/250000)⟩⟩, ⟨.polynomial 107, [3, 104, 18, 114, 34, 51, 86], ⟨268, true, (160699/1000000)⟩⟩, ⟨.polynomial 28, [102, 105, 94, 52, 20, 106, 73], ⟨256, true, (66289/500000)⟩⟩, ⟨.polynomial 29, [21, 33, 9, 52, 31, 108, 89], ⟨279, true, (1779/10000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (1779/10000)⟩, ⟨256, true, (66289/500000)⟩, ⟨268, true, (160699/1000000)⟩, ⟨167, true, (33439/250000)⟩, ⟨17, true, (175239/1000000)⟩, ⟨169, true, (38729/250000)⟩, ⟨38, true, (17273/125000)⟩, ⟨578, true, (127283/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 108, [96, 11, 9, 109, 99, 44, 51], ⟨145, true, (5069/31250)⟩⟩, ⟨.polynomial 30, [117, 64, 112, 26, 31, 108, 92], ⟨468, true, (14307/62500)⟩⟩, ⟨.polynomial 31, [114, 65, 68, 109, 113, 2, 93], ⟨678, true, (86199/500000)⟩⟩, ⟨.polynomial 89, [34, 11, 103, 36, 33, 106, 90], ⟨347, true, (147541/1000000)⟩⟩, ⟨.polynomial 90, [71, 105, 21, 37, 117, 12, 90], ⟨137, true, (189651/1000000)⟩⟩, ⟨.polynomial 33, [41, 50, 14, 114, 28, 45, 88], ⟨157, true, (17047/100000)⟩⟩, ⟨.polynomial 34, [12, 11, 27, 120, 43, 108, 95], ⟨168, true, (145351/1000000)⟩⟩, ⟨.polynomial 36, [68, 12, 113, 114, 33, 25, 91], ⟨369, true, (210857/1000000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (210857/1000000)⟩, ⟨168, true, (145351/1000000)⟩, ⟨157, true, (17047/100000)⟩, ⟨137, true, (189651/1000000)⟩, ⟨347, true, (147541/1000000)⟩, ⟨678, true, (86199/500000)⟩, ⟨468, true, (14307/62500)⟩, ⟨145, true, (5069/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨369, true, (210857/1000000)⟩, ⟨168, true, (145351/1000000)⟩, ⟨157, true, (17047/100000)⟩, ⟨137, true, (189651/1000000)⟩, ⟨347, true, (147541/1000000)⟩, ⟨678, true, (86199/500000)⟩, ⟨468, true, (14307/62500)⟩, ⟨145, true, (5069/31250)⟩, ⟨279, true, (1779/10000)⟩, ⟨256, true, (66289/500000)⟩, ⟨268, true, (160699/1000000)⟩, ⟨167, true, (33439/250000)⟩, ⟨17, true, (175239/1000000)⟩, ⟨169, true, (38729/250000)⟩, ⟨38, true, (17273/125000)⟩, ⟨578, true, (127283/1000000)⟩, ⟨378, true, (148771/1000000)⟩, ⟨149, true, (35193/250000)⟩, ⟨59, true, (122877/1000000)⟩, ⟨247, true, (9477/62500)⟩, ⟨69, true, (4167/25000)⟩, ⟨56, true, (1497/10000)⟩, ⟨36, true, (19529/200000)⟩, ⟨189, true, (346247/1000000)⟩, ⟨456, true, (82199/250000)⟩, ⟨359, true, (150717/500000)⟩, ⟨123, true, (307749/1000000)⟩, ⟨235, true, (96253/250000)⟩, ⟨78, false, (67891/125000)⟩, ⟨48, true, (206689/500000)⟩, ⟨45, true, (96181/250000)⟩, ⟨25, true, (183917/500000)⟩, ⟨124, true, (177289/250000)⟩, ⟨89, true, (741929/1000000)⟩, ⟨58, true, (177273/250000)⟩, ⟨35, true, (177273/250000)⟩, ⟨457, true, (63277/500000)⟩, ⟨79, true, (231497/1000000)⟩, ⟨267, true, (54653/500000)⟩, ⟨579, true, (57717/500000)⟩, ⟨27, false, (461091/1000000)⟩, ⟨179, true, (160247/1000000)⟩, ⟨679, true, (142079/1000000)⟩, ⟨237, true, (49753/250000)⟩, ⟨356, false, (309063/500000)⟩, ⟨567, true, (54621/500000)⟩, ⟨367, true, (158037/1000000)⟩, ⟨589, true, (25481/200000)⟩, ⟨689, false, (309701/500000)⟩, ⟨78, true, (171467/500000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 30, 34, 35, 36, 38, 39, 43, 44, 45, 46, 47, 48, 49, 51, 53, 54, 56, 57, 61, 63, 64, 65, 68, 73, 74, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [93, 15, 27, 49, 31, 16, 65], ⟨278, true, (56927/250000)⟩⟩, ⟨.polynomial 93, [31, 70, 76, 38, 30, 40, 63], ⟨479, true, (2421/20000)⟩⟩, ⟨.polynomial 109, [23, 71, 47, 35, 89, 49, 50], ⟨57, true, (172457/1000000)⟩⟩, ⟨.polynomial 39, [95, 23, 85], ⟨29, true, (8817/25000)⟩⟩, ⟨.polynomial 40, [69, 1, 82], ⟨37, false, (151671/250000)⟩⟩, ⟨.polynomial 41, [27, 92, 51], ⟨37, true, (174341/500000)⟩⟩, ⟨.polynomial 43, [96, 18, 79], ⟨14, true, (361239/1000000)⟩⟩, ⟨.polynomial 44, [98, 93, 13], ⟨48, true, (6483/15625)⟩⟩]
def state31 : List Endpoint := [⟨48, true, (6483/15625)⟩, ⟨14, true, (361239/1000000)⟩, ⟨37, true, (174341/500000)⟩, ⟨37, false, (151671/250000)⟩, ⟨29, true, (8817/25000)⟩, ⟨57, true, (172457/1000000)⟩, ⟨479, true, (2421/20000)⟩, ⟨278, true, (56927/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 110, [29, 70, 94], ⟨568, false, (24997/40000)⟩⟩, ⟨.polynomial 47, [96, 95, 14], ⟨78, true, (179199/500000)⟩⟩, ⟨.polynomial 94, [96, 30, 71], ⟨689, false, (121589/200000)⟩⟩, ⟨.polynomial 95, [1, 72, 80], ⟨79, false, (416227/1000000)⟩⟩, ⟨.polynomial 50, [31, 20, 10], ⟨249, true, (225291/500000)⟩⟩, ⟨.polynomial 111, [96, 23, 14], ⟨128, true, (7981/20000)⟩⟩, ⟨.polynomial 51, [97, 96, 27], ⟨129, true, (85229/250000)⟩⟩, ⟨.polynomial 96, [14, 23, 84], ⟨289, true, (31163/62500)⟩⟩]
def state32 : List Endpoint := [⟨289, true, (31163/62500)⟩, ⟨129, true, (85229/250000)⟩, ⟨128, true, (7981/20000)⟩, ⟨249, true, (225291/500000)⟩, ⟨79, false, (416227/1000000)⟩, ⟨689, false, (121589/200000)⟩, ⟨78, true, (179199/500000)⟩, ⟨568, false, (24997/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [32, 92, 85], ⟨389, true, (334771/1000000)⟩⟩, ⟨.polynomial 53, [90, 89, 28], ⟨146, true, (79939/250000)⟩⟩, ⟨.polynomial 54, [90, 16, 60], ⟨469, true, (356129/1000000)⟩⟩, ⟨.polynomial 55, [64, 34, 24], ⟨568, true, (408923/1000000)⟩⟩, ⟨.polynomial 58, [13, 83], ⟨15, true, (34897/250000)⟩⟩, ⟨.polynomial 97, [48, 81], ⟨234, true, (77537/500000)⟩⟩, ⟨.polynomial 112, [46, 66], ⟨345, true, (8133/62500)⟩⟩, ⟨.polynomial 98, [6, 75], ⟨358, true, (58913/500000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (58913/500000)⟩, ⟨345, true, (8133/62500)⟩, ⟨234, true, (77537/500000)⟩, ⟨15, true, (34897/250000)⟩, ⟨568, true, (408923/1000000)⟩, ⟨469, true, (356129/1000000)⟩, ⟨146, true, (79939/250000)⟩, ⟨389, true, (334771/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 99, [49, 74], ⟨589, true, (128391/1000000)⟩⟩, ⟨.polynomial 101, [32], ⟨134, false, (26181/31250)⟩⟩, ⟨.polynomial 113, [3], ⟨135, false, (54367/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [67, 65, 114, 119, 115, 12, 68], ⟨169, true, (78283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [94, 110, 48, 120, 63, 55, 53], ⟨356, true, (19977/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [95, 111, 49, 121, 23, 72, 105], ⟨367, true, (42859/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [96, 112, 50, 122, 27, 114, 69], ⟨567, true, (110931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [96, 2, 52, 53, 23, 111, 106], ⟨468, true, (30059/125000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (30059/125000)⟩, ⟨567, true, (110931/1000000)⟩, ⟨367, true, (42859/250000)⟩, ⟨356, true, (19977/50000)⟩, ⟨169, true, (78283/500000)⟩, ⟨135, false, (54367/62500)⟩, ⟨134, false, (26181/31250)⟩, ⟨589, true, (128391/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [27, 2, 119, 54, 11, 111, 34], ⟨156, true, (8363/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [28, 3, 120, 55, 51, 58, 72], ⟨569, true, (146049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [96, 14, 120, 55, 69, 48], ⟨36, true, (99849/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [97, 15, 121, 56, 128, 62, 120], ⟨236, true, (1243/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [98, 51, 26, 33, 129, 63, 121], ⟨237, true, (26703/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [99, 52, 27, 34, 102, 13], ⟨357, false, (315103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [66, 43, 124, 125, 35, 72], ⟨56, true, (150947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [67, 44, 125, 126, 104, 1, 15], ⟨356, false, (607247/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, false, (607247/1000000)⟩, ⟨56, true, (150947/1000000)⟩, ⟨357, false, (315103/1000000)⟩, ⟨237, true, (26703/125000)⟩, ⟨236, true, (1243/10000)⟩, ⟨36, true, (99849/1000000)⟩, ⟨569, true, (146049/1000000)⟩, ⟨156, true, (8363/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨356, false, (607247/1000000)⟩, ⟨56, true, (150947/1000000)⟩, ⟨237, true, (26703/125000)⟩, ⟨236, true, (1243/10000)⟩, ⟨36, true, (99849/1000000)⟩, ⟨569, true, (146049/1000000)⟩, ⟨156, true, (8363/40000)⟩, ⟨468, true, (30059/125000)⟩, ⟨567, true, (110931/1000000)⟩, ⟨367, true, (42859/250000)⟩, ⟨169, true, (78283/500000)⟩, ⟨135, false, (54367/62500)⟩, ⟨134, false, (26181/31250)⟩, ⟨589, true, (128391/1000000)⟩, ⟨234, true, (77537/500000)⟩, ⟨15, true, (34897/250000)⟩, ⟨469, true, (356129/1000000)⟩, ⟨146, true, (79939/250000)⟩, ⟨389, true, (334771/1000000)⟩, ⟨289, true, (31163/62500)⟩, ⟨129, true, (85229/250000)⟩, ⟨128, true, (7981/20000)⟩, ⟨249, true, (225291/500000)⟩, ⟨79, false, (416227/1000000)⟩, ⟨689, false, (121589/200000)⟩, ⟨78, true, (179199/500000)⟩, ⟨568, false, (24997/40000)⟩, ⟨14, true, (361239/1000000)⟩, ⟨29, true, (8817/25000)⟩, ⟨57, true, (172457/1000000)⟩, ⟨479, true, (2421/20000)⟩, ⟨278, true, (56927/250000)⟩, ⟨369, true, (210857/1000000)⟩, ⟨137, true, (189651/1000000)⟩, ⟨347, true, (147541/1000000)⟩, ⟨678, true, (86199/500000)⟩, ⟨145, true, (5069/31250)⟩, ⟨279, true, (1779/10000)⟩, ⟨256, true, (66289/500000)⟩, ⟨38, true, (17273/125000)⟩, ⟨149, true, (35193/250000)⟩, ⟨59, true, (122877/1000000)⟩, ⟨247, true, (9477/62500)⟩, ⟨69, true, (4167/25000)⟩, ⟨189, true, (346247/1000000)⟩, ⟨456, true, (82199/250000)⟩, ⟨359, true, (150717/500000)⟩, ⟨123, true, (307749/1000000)⟩, ⟨124, true, (177289/250000)⟩, ⟨89, true, (741929/1000000)⟩, ⟨58, true, (177273/250000)⟩, ⟨457, true, (63277/500000)⟩, ⟨79, true, (231497/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 39, 40, 43, 44, 45, 47, 48, 49, 54, 57, 58, 59, 60, 63, 64, 65, 66, 72, 73, 74, 76, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [64, 72, 52, 25, 28, 57], ⟨279, false, (71539/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,8, false⟩, [65, 73, 53, 26, 40, 19], ⟨378, true, (76549/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [66, 74, 54, 27, 52, 15], ⟨578, true, (64521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [66, 54, 90, 45, 88, 19, 8], ⟨679, true, (146219/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [63, 1, 35, 91, 24, 78, 48], ⟨179, true, (411/2500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 15, 90, 91, 53, 27], ⟨246, true, (193007/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 16, 91, 92, 68, 46], ⟨146, false, (68767/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 83, 40, 41, 53, 84, 81], ⟨579, true, (116137/1000000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (116137/1000000)⟩, ⟨146, false, (68767/125000)⟩, ⟨246, true, (193007/1000000)⟩, ⟨179, true, (411/2500)⟩, ⟨679, true, (146219/1000000)⟩, ⟨578, true, (64521/500000)⟩, ⟨378, true, (76549/500000)⟩, ⟨279, false, (71539/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 38, 87, 42, 55, 56, 28], ⟨127, true, (364691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [65, 39, 88, 43, 12, 3, 94], ⟨267, true, (27663/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 40, 89, 44, 90, 27, 20], ⟨167, true, (67043/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 0, 86, 87, 59, 5], ⟨247, true, (152509/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [38, 47, 9, 20, 53, 55, 61], ⟨79, true, (24181/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [37, 85, 9, 48, 58, 91, 90], ⟨457, true, (12907/100000)⟩⟩, ⟨.polynomial 62, [104, 22], ⟨35, true, (710781/1000000)⟩⟩, ⟨.polynomial 63, [105, 23], ⟨58, true, (710781/1000000)⟩⟩]
def state37 : List Endpoint := [⟨58, true, (710781/1000000)⟩, ⟨35, true, (710781/1000000)⟩, ⟨457, true, (12907/100000)⟩, ⟨79, true, (24181/100000)⟩, ⟨247, true, (152509/1000000)⟩, ⟨167, true, (67043/500000)⟩, ⟨267, true, (27663/250000)⟩, ⟨127, true, (364691/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [106, 12], ⟨89, true, (746069/1000000)⟩⟩, ⟨.polynomial 65, [7, 92], ⟨124, true, (355251/500000)⟩⟩, ⟨.polynomial 66, [113, 19, 56], ⟨25, true, (15061/40000)⟩⟩, ⟨.polynomial 67, [114, 109, 9], ⟨27, true, (74163/250000)⟩⟩, ⟨.polynomial 68, [24, 110, 29], ⟨37, true, (72857/200000)⟩⟩, ⟨.polynomial 69, [25, 64, 53], ⟨39, true, (238693/500000)⟩⟩, ⟨.polynomial 70, [115, 51, 8], ⟨45, true, (394527/1000000)⟩⟩, ⟨.polynomial 72, [117, 112, 30], ⟨48, true, (53309/125000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (53309/125000)⟩, ⟨45, true, (394527/1000000)⟩, ⟨39, true, (238693/500000)⟩, ⟨37, true, (72857/200000)⟩, ⟨27, true, (74163/250000)⟩, ⟨25, true, (15061/40000)⟩, ⟨124, true, (355251/500000)⟩, ⟨89, true, (746069/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [117, 11, 54], ⟨49, true, (22793/50000)⟩⟩, ⟨.polynomial 75, [89, 12, 97], ⟨78, false, (106563/200000)⟩⟩, ⟨.polynomial 76, [28, 113, 107], ⟨235, true, (49953/125000)⟩⟩, ⟨.polynomial 77, [30, 113, 107], ⟨123, true, (3103/10000)⟩⟩, ⟨.polynomial 102, [16, 65, 58], ⟨249, true, (451459/1000000)⟩⟩, ⟨.polynomial 79, [67, 115, 35], ⟨125, true, (434653/1000000)⟩⟩, ⟨.polynomial 80, [116, 115, 40], ⟨129, true, (171283/500000)⟩⟩, ⟨.polynomial 81, [112, 110, 23], ⟨359, true, (302137/1000000)⟩⟩]
def state39 : List Endpoint := [⟨359, true, (302137/1000000)⟩, ⟨129, true, (171283/500000)⟩, ⟨125, true, (434653/1000000)⟩, ⟨249, true, (451459/1000000)⟩, ⟨123, true, (3103/10000)⟩, ⟨235, true, (49953/125000)⟩, ⟨78, false, (106563/200000)⟩, ⟨49, true, (22793/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨359, true, (302137/1000000)⟩, ⟨129, true, (171283/500000)⟩, ⟨125, true, (434653/1000000)⟩, ⟨249, true, (451459/1000000)⟩, ⟨123, true, (3103/10000)⟩, ⟨235, true, (49953/125000)⟩, ⟨78, false, (106563/200000)⟩, ⟨49, true, (22793/50000)⟩, ⟨48, true, (53309/125000)⟩, ⟨45, true, (394527/1000000)⟩, ⟨39, true, (238693/500000)⟩, ⟨37, true, (72857/200000)⟩, ⟨27, true, (74163/250000)⟩, ⟨25, true, (15061/40000)⟩, ⟨124, true, (355251/500000)⟩, ⟨89, true, (746069/1000000)⟩, ⟨58, true, (710781/1000000)⟩, ⟨35, true, (710781/1000000)⟩, ⟨457, true, (12907/100000)⟩, ⟨79, true, (24181/100000)⟩, ⟨167, true, (67043/500000)⟩, ⟨127, true, (364691/1000000)⟩, ⟨579, true, (116137/1000000)⟩, ⟨146, false, (68767/125000)⟩, ⟨179, true, (411/2500)⟩, ⟨679, true, (146219/1000000)⟩, ⟨378, true, (76549/500000)⟩, ⟨279, false, (71539/200000)⟩, ⟨356, false, (607247/1000000)⟩, ⟨56, true, (150947/1000000)⟩, ⟨237, true, (26703/125000)⟩, ⟨236, true, (1243/10000)⟩, ⟨567, true, (110931/1000000)⟩, ⟨367, true, (42859/250000)⟩, ⟨135, false, (54367/62500)⟩, ⟨589, true, (128391/1000000)⟩, ⟨234, true, (77537/500000)⟩, ⟨15, true, (34897/250000)⟩, ⟨289, true, (31163/62500)⟩, ⟨128, true, (7981/20000)⟩, ⟨79, false, (416227/1000000)⟩, ⟨689, false, (121589/200000)⟩, ⟨78, true, (179199/500000)⟩, ⟨14, true, (361239/1000000)⟩, ⟨29, true, (8817/25000)⟩, ⟨57, true, (172457/1000000)⟩, ⟨479, true, (2421/20000)⟩, ⟨145, true, (5069/31250)⟩, ⟨256, true, (66289/500000)⟩, ⟨38, true, (17273/125000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 40, 41, 43, 45, 46, 47, 51, 53, 55, 56, 57, 59, 60, 61, 62, 68, 70, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 82, [26, 76, 69], ⟨389, true, (169549/500000)⟩⟩, ⟨.polynomial 83, [19, 73, 33], ⟨456, true, (333001/1000000)⟩⟩, ⟨.polynomial 84, [75, 74, 22], ⟨146, true, (160043/500000)⟩⟩, ⟨.polynomial 103, [75, 49, 28], ⟨469, true, (360269/1000000)⟩⟩, ⟨.polynomial 85, [74, 28, 73], ⟨189, true, (219/625)⟩⟩, ⟨.polynomial 1, [98, 20, 49, 54, 69], ⟨28, true, (141927/1000000)⟩⟩, ⟨.polynomial 104, [23, 92, 55, 35, 68], ⟨36, true, (25057/250000)⟩⟩, ⟨.polynomial 86, [52, 93, 23, 94, 13], ⟨56, true, (38541/250000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (38541/250000)⟩, ⟨36, true, (25057/250000)⟩, ⟨28, true, (141927/1000000)⟩, ⟨189, true, (219/625)⟩, ⟨469, true, (360269/1000000)⟩, ⟨146, true, (160043/500000)⟩, ⟨456, true, (333001/1000000)⟩, ⟨389, true, (169549/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 87, [95, 23, 94, 27, 14], ⟨69, true, (43107/250000)⟩⟩, ⟨.polynomial 5, [23, 91, 12, 92, 64], ⟨246, true, (193377/1000000)⟩⟩, ⟨.polynomial 8, [24, 82, 0, 83, 33], ⟨247, true, (152799/1000000)⟩⟩, ⟨.polynomial 9, [28, 82, 48, 11, 45], ⟨59, true, (4979/40000)⟩⟩, ⟨.polynomial 13, [26, 83, 13, 59, 69], ⟨149, true, (148731/1000000)⟩⟩, ⟨.polynomial 105, [24, 82, 55, 89, 53], ⟨378, true, (161473/1000000)⟩⟩, ⟨.polynomial 106, [59, 83, 56, 36, 54], ⟨578, true, (69267/500000)⟩⟩, ⟨.polynomial 14, [9, 14, 30, 100, 69], ⟨38, true, (142539/1000000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (142539/1000000)⟩, ⟨578, true, (69267/500000)⟩, ⟨378, true, (161473/1000000)⟩, ⟨149, true, (148731/1000000)⟩, ⟨59, true, (4979/40000)⟩, ⟨247, true, (152799/1000000)⟩, ⟨246, true, (193377/1000000)⟩, ⟨69, true, (43107/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 19, [99, 23, 98, 59, 17, 107, 84], ⟨169, true, (79671/500000)⟩⟩, ⟨.polynomial 23, [60, 101, 90, 30, 107, 19, 77], ⟨17, true, (35693/200000)⟩⟩, ⟨.polynomial 25, [15, 102, 90, 20, 91, 66, 78], ⟨167, true, (135067/1000000)⟩⟩, ⟨.polynomial 107, [3, 101, 18, 111, 34, 50, 83], ⟨268, true, (2582/15625)⟩⟩, ⟨.polynomial 28, [99, 102, 91, 51, 20, 103, 71], ⟨256, true, (133017/1000000)⟩⟩, ⟨.polynomial 29, [21, 33, 9, 51, 31, 105, 86], ⟨279, true, (46041/250000)⟩⟩, ⟨.polynomial 108, [93, 11, 9, 106, 96, 43, 49], ⟨145, true, (5413/31250)⟩⟩, ⟨.polynomial 30, [114, 61, 109, 26, 31, 105, 89], ⟨468, true, (121129/500000)⟩⟩]
def state42 : List Endpoint := [⟨468, true, (121129/500000)⟩, ⟨145, true, (5413/31250)⟩, ⟨279, true, (46041/250000)⟩, ⟨256, true, (133017/1000000)⟩, ⟨268, true, (2582/15625)⟩, ⟨167, true, (135067/1000000)⟩, ⟨17, true, (35693/200000)⟩, ⟨169, true, (79671/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [111, 62, 66, 106, 110, 2, 90], ⟨678, true, (45809/250000)⟩⟩, ⟨.polynomial 89, [34, 11, 100, 36, 33, 103, 87], ⟨347, true, (31637/200000)⟩⟩, ⟨.polynomial 114, [65, 102, 21, 56, 27, 12, 80], ⟨137, true, (50727/250000)⟩⟩, ⟨.polynomial 33, [41, 49, 14, 111, 28, 45, 85], ⟨157, true, (173999/1000000)⟩⟩, ⟨.polynomial 34, [12, 11, 27, 117, 43, 105, 92], ⟨168, true, (18569/125000)⟩⟩, ⟨.polynomial 36, [65, 12, 110, 111, 33, 25, 88], ⟨369, true, (219463/1000000)⟩⟩, ⟨.polynomial 92, [123, 15, 35, 72, 43, 16, 95], ⟨278, true, (124353/500000)⟩⟩, ⟨.polynomial 93, [40, 100, 106, 50, 39, 53, 93], ⟨479, true, (62647/500000)⟩⟩]
def state43 : List Endpoint := [⟨479, true, (62647/500000)⟩, ⟨278, true, (124353/500000)⟩, ⟨369, true, (219463/1000000)⟩, ⟨168, true, (18569/125000)⟩, ⟨157, true, (173999/1000000)⟩, ⟨137, true, (50727/250000)⟩, ⟨347, true, (31637/200000)⟩, ⟨678, true, (45809/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨479, true, (62647/500000)⟩, ⟨278, true, (124353/500000)⟩, ⟨369, true, (219463/1000000)⟩, ⟨168, true, (18569/125000)⟩, ⟨157, true, (173999/1000000)⟩, ⟨137, true, (50727/250000)⟩, ⟨347, true, (31637/200000)⟩, ⟨678, true, (45809/250000)⟩, ⟨468, true, (121129/500000)⟩, ⟨145, true, (5413/31250)⟩, ⟨279, true, (46041/250000)⟩, ⟨256, true, (133017/1000000)⟩, ⟨268, true, (2582/15625)⟩, ⟨167, true, (135067/1000000)⟩, ⟨17, true, (35693/200000)⟩, ⟨169, true, (79671/500000)⟩, ⟨38, true, (142539/1000000)⟩, ⟨578, true, (69267/500000)⟩, ⟨378, true, (161473/1000000)⟩, ⟨149, true, (148731/1000000)⟩, ⟨59, true, (4979/40000)⟩, ⟨247, true, (152799/1000000)⟩, ⟨69, true, (43107/250000)⟩, ⟨56, true, (38541/250000)⟩, ⟨36, true, (25057/250000)⟩, ⟨189, true, (219/625)⟩, ⟨456, true, (333001/1000000)⟩, ⟨359, true, (302137/1000000)⟩, ⟨123, true, (3103/10000)⟩, ⟨235, true, (49953/125000)⟩, ⟨78, false, (106563/200000)⟩, ⟨124, true, (355251/500000)⟩, ⟨89, true, (746069/1000000)⟩, ⟨58, true, (710781/1000000)⟩, ⟨35, true, (710781/1000000)⟩, ⟨79, true, (24181/100000)⟩, ⟨579, true, (116137/1000000)⟩, ⟨679, true, (146219/1000000)⟩, ⟨356, false, (607247/1000000)⟩, ⟨237, true, (26703/125000)⟩, ⟨567, true, (110931/1000000)⟩, ⟨367, true, (42859/250000)⟩, ⟨589, true, (128391/1000000)⟩, ⟨689, false, (121589/200000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 30, 32, 36, 37, 38, 46, 47, 48, 49, 51, 54, 57, 60, 62, 64, 65, 67, 73, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 109, [23, 63, 40, 32, 81, 42, 43], ⟨57, true, (179357/1000000)⟩⟩, ⟨.polynomial 39, [87, 23, 77], ⟨29, true, (89607/250000)⟩⟩, ⟨.polynomial 40, [61, 1, 74], ⟨37, false, (74973/125000)⟩⟩, ⟨.polynomial 41, [27, 84, 44], ⟨37, true, (45583/125000)⟩⟩, ⟨.polynomial 43, [88, 18, 71], ⟨14, true, (72893/200000)⟩⟩, ⟨.polynomial 44, [90, 85, 13], ⟨48, true, (214129/500000)⟩⟩, ⟨.polynomial 47, [87, 86, 13], ⟨78, true, (92309/250000)⟩⟩, ⟨.polynomial 94, [87, 29, 62], ⟨689, false, (602197/1000000)⟩⟩]
def state44 : List Endpoint := [⟨689, false, (602197/1000000)⟩, ⟨78, true, (92309/250000)⟩, ⟨48, true, (214129/500000)⟩, ⟨14, true, (72893/200000)⟩, ⟨37, true, (45583/125000)⟩, ⟨37, false, (74973/125000)⟩, ⟨29, true, (89607/250000)⟩, ⟨57, true, (179357/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 95, [1, 63, 71], ⟨79, false, (405389/1000000)⟩⟩, ⟨.polynomial 50, [30, 19, 9], ⟨249, true, (462257/1000000)⟩⟩, ⟨.polynomial 111, [87, 22, 13], ⟨128, true, (1017/2500)⟩⟩, ⟨.polynomial 51, [88, 87, 26], ⟨129, true, (172671/500000)⟩⟩, ⟨.polynomial 96, [13, 22, 75], ⟨289, true, (52587/100000)⟩⟩, ⟨.polynomial 52, [31, 83, 76], ⟨389, true, (347473/1000000)⟩⟩, ⟨.polynomial 53, [81, 80, 27], ⟨146, true, (321067/1000000)⟩⟩, ⟨.polynomial 55, [55, 32, 22], ⟨568, true, (432701/1000000)⟩⟩]
def state45 : List Endpoint := [⟨568, true, (432701/1000000)⟩, ⟨146, true, (321067/1000000)⟩, ⟨389, true, (347473/1000000)⟩, ⟨289, true, (52587/100000)⟩, ⟨129, true, (172671/500000)⟩, ⟨128, true, (1017/2500)⟩, ⟨249, true, (462257/1000000)⟩, ⟨79, false, (405389/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 115, [23, 53, 79], ⟨689, true, (84491/200000)⟩⟩, ⟨.polynomial 58, [12, 74], ⟨15, true, (28167/200000)⟩⟩, ⟨.polynomial 97, [47, 72], ⟨234, true, (160959/1000000)⟩⟩, ⟨.polynomial 112, [45, 57], ⟨345, true, (135333/1000000)⟩⟩, ⟨.polynomial 98, [6, 66], ⟨358, true, (15287/125000)⟩⟩, ⟨.polynomial 99, [48, 65], ⟨589, true, (12869/100000)⟩⟩, ⟨.polynomial 101, [31], ⟨134, false, (25837/31250)⟩⟩, ⟨.polynomial 113, [3], ⟨135, false, (864667/1000000)⟩⟩]
def state46 : List Endpoint := [⟨135, false, (864667/1000000)⟩, ⟨134, false, (25837/31250)⟩, ⟨589, true, (12869/100000)⟩, ⟨358, true, (15287/125000)⟩, ⟨345, true, (135333/1000000)⟩, ⟨234, true, (160959/1000000)⟩, ⟨15, true, (28167/200000)⟩, ⟨689, true, (84491/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 100, 46, 110, 58, 53, 51], ⟨356, true, (50733/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [85, 101, 47, 111, 21, 64, 95], ⟨367, true, (180169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 102, 48, 112, 25, 104, 62], ⟨567, true, (112269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [86, 2, 50, 51, 21, 101, 96], ⟨468, true, (249017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 2, 109, 52, 10, 101, 32], ⟨156, true, (211443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [26, 3, 110, 53, 49, 56, 65], ⟨569, true, (73741/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [86, 14, 110, 53, 64, 46], ⟨36, true, (20303/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [87, 15, 111, 54, 118, 60, 110], ⟨236, true, (62933/500000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (62933/500000)⟩, ⟨36, true, (20303/200000)⟩, ⟨569, true, (73741/500000)⟩, ⟨156, true, (211443/1000000)⟩, ⟨468, true, (249017/1000000)⟩, ⟨567, true, (112269/1000000)⟩, ⟨367, true, (180169/1000000)⟩, ⟨356, true, (50733/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [88, 49, 25, 31, 119, 61, 111], ⟨237, true, (22349/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [89, 50, 26, 32, 92, 12], ⟨357, false, (73853/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [90, 51, 27, 33, 90], ⟨578, false, (39879/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [65, 42, 115, 116, 34, 68], ⟨56, true, (19421/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [66, 43, 116, 117, 95, 2, 15], ⟨356, false, (597903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [67, 44, 117, 118, 95, 107, 23], ⟨369, false, (11621/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [68, 45, 118, 119, 94, 3], ⟨568, false, (38777/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [94, 102, 74, 32, 37, 87], ⟨279, false, (346781/1000000)⟩⟩]
def state48 : List Endpoint := [⟨279, false, (346781/1000000)⟩, ⟨568, false, (38777/62500)⟩, ⟨369, false, (11621/25000)⟩, ⟨356, false, (597903/1000000)⟩, ⟨56, true, (19421/125000)⟩, ⟨578, false, (39879/125000)⟩, ⟨357, false, (73853/250000)⟩, ⟨237, true, (22349/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 3,8, false⟩, [95, 103, 75, 33, 56, 26], ⟨378, true, (163153/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [91, 58, 42, 119, 29, 106, 66], ⟨179, true, (16871/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [92, 59, 43, 120, 118, 12, 25], ⟨679, true, (37451/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [92, 58, 119, 120, 74, 33], ⟨246, true, (97587/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [93, 59, 120, 121, 97, 63], ⟨146, false, (137203/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [22, 112, 50, 51, 72, 113, 110], ⟨579, true, (29131/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [93, 46, 116, 52, 74, 77, 34], ⟨127, true, (367967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [94, 47, 117, 53, 15, 3, 123], ⟨267, true, (111367/1000000)⟩⟩]
def state49 : List Endpoint := [⟨267, true, (111367/1000000)⟩, ⟨127, true, (367967/1000000)⟩, ⟨579, true, (29131/250000)⟩, ⟨146, false, (137203/250000)⟩, ⟨246, true, (97587/500000)⟩, ⟨679, true, (37451/250000)⟩, ⟨179, true, (16871/100000)⟩, ⟨378, true, (163153/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨267, true, (111367/1000000)⟩, ⟨127, true, (367967/1000000)⟩, ⟨579, true, (29131/250000)⟩, ⟨146, false, (137203/250000)⟩, ⟨246, true, (97587/500000)⟩, ⟨679, true, (37451/250000)⟩, ⟨179, true, (16871/100000)⟩, ⟨378, true, (163153/1000000)⟩, ⟨279, false, (346781/1000000)⟩, ⟨568, false, (38777/62500)⟩, ⟨369, false, (11621/25000)⟩, ⟨356, false, (597903/1000000)⟩, ⟨56, true, (19421/125000)⟩, ⟨237, true, (22349/100000)⟩, ⟨236, true, (62933/500000)⟩, ⟨36, true, (20303/200000)⟩, ⟨156, true, (211443/1000000)⟩, ⟨468, true, (249017/1000000)⟩, ⟨567, true, (112269/1000000)⟩, ⟨367, true, (180169/1000000)⟩, ⟨135, false, (864667/1000000)⟩, ⟨589, true, (12869/100000)⟩, ⟨234, true, (160959/1000000)⟩, ⟨15, true, (28167/200000)⟩, ⟨146, true, (321067/1000000)⟩, ⟨289, true, (52587/100000)⟩, ⟨129, true, (172671/500000)⟩, ⟨128, true, (1017/2500)⟩, ⟨79, false, (405389/1000000)⟩, ⟨689, false, (602197/1000000)⟩, ⟨78, true, (92309/250000)⟩, ⟨14, true, (72893/200000)⟩, ⟨29, true, (89607/250000)⟩, ⟨57, true, (179357/1000000)⟩, ⟨479, true, (62647/500000)⟩, ⟨369, true, (219463/1000000)⟩, ⟨347, true, (31637/200000)⟩, ⟨678, true, (45809/250000)⟩, ⟨145, true, (5413/31250)⟩, ⟨279, true, (46041/250000)⟩, ⟨256, true, (133017/1000000)⟩, ⟨169, true, (79671/500000)⟩, ⟨38, true, (142539/1000000)⟩, ⟨578, true, (69267/500000)⟩, ⟨59, true, (4979/40000)⟩, ⟨69, true, (43107/250000)⟩, ⟨456, true, (333001/1000000)⟩, ⟨124, true, (355251/500000)⟩, ⟨89, true, (746069/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 21, 22, 24, 26, 29, 30, 33, 35, 36, 37, 39, 40, 41, 43, 46, 47, 48, 50, 54, 55, 57, 58, 59, 63, 64, 65, 68, 70, 74, 79, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 34, 75, 36, 76, 24, 41], ⟨167, true, (27151/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 0, 72, 73, 48, 5], ⟨247, true, (153473/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [11, 39, 45, 20, 46, 47, 50], ⟨79, true, (247661/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [32, 71, 8, 40, 49, 77, 76], ⟨457, true, (8129/62500)⟩⟩, ⟨.polynomial 62, [90, 22], ⟨35, true, (712119/1000000)⟩⟩, ⟨.polynomial 63, [91, 23], ⟨58, true, (712119/1000000)⟩⟩, ⟨.polynomial 64, [92, 11], ⟨89, true, (374827/500000)⟩⟩, ⟨.polynomial 65, [7, 78], ⟨124, true, (711217/1000000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (711217/1000000)⟩, ⟨89, true, (374827/500000)⟩, ⟨58, true, (712119/1000000)⟩, ⟨35, true, (712119/1000000)⟩, ⟨457, true, (8129/62500)⟩, ⟨79, true, (247661/1000000)⟩, ⟨247, true, (153473/1000000)⟩, ⟨167, true, (27151/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [99, 20, 48], ⟨25, true, (76277/200000)⟩⟩, ⟨.polynomial 67, [100, 95, 9], ⟨27, true, (297367/1000000)⟩⟩, ⟨.polynomial 68, [25, 96, 29], ⟨37, true, (93671/250000)⟩⟩, ⟨.polynomial 69, [26, 56, 46], ⟨39, true, (246703/500000)⟩⟩, ⟨.polynomial 70, [101, 45, 8], ⟨45, true, (402421/1000000)⟩⟩, ⟨.polynomial 72, [103, 98, 30], ⟨48, true, (435017/1000000)⟩⟩, ⟨.polynomial 73, [103, 11, 48], ⟨49, true, (93191/200000)⟩⟩, ⟨.polynomial 75, [75, 12, 83], ⟨78, false, (131741/250000)⟩⟩]
def state51 : List Endpoint := [⟨78, false, (131741/250000)⟩, ⟨49, true, (93191/200000)⟩, ⟨48, true, (435017/1000000)⟩, ⟨45, true, (402421/1000000)⟩, ⟨39, true, (246703/500000)⟩, ⟨37, true, (93671/250000)⟩, ⟨27, true, (297367/1000000)⟩, ⟨25, true, (76277/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 76, [29, 99, 93], ⟨235, true, (40949/100000)⟩⟩, ⟨.polynomial 77, [31, 99, 93], ⟨123, true, (155933/500000)⟩⟩, ⟨.polynomial 102, [16, 57, 52], ⟨249, true, (462931/1000000)⟩⟩, ⟨.polynomial 79, [59, 101, 35], ⟨125, true, (21873/50000)⟩⟩, ⟨.polynomial 81, [97, 95, 22], ⟨359, true, (75631/250000)⟩⟩, ⟨.polynomial 82, [28, 96, 89], ⟨389, true, (349153/1000000)⟩⟩, ⟨.polynomial 83, [18, 93, 40], ⟨456, true, (335333/1000000)⟩⟩, ⟨.polynomial 84, [95, 94, 22], ⟨146, true, (64351/200000)⟩⟩]
def state52 : List Endpoint := [⟨146, true, (64351/200000)⟩, ⟨456, true, (335333/1000000)⟩, ⟨389, true, (349153/1000000)⟩, ⟨359, true, (75631/250000)⟩, ⟨125, true, (21873/50000)⟩, ⟨249, true, (462931/1000000)⟩, ⟨123, true, (155933/500000)⟩, ⟨235, true, (40949/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 103, [95, 58, 29], ⟨469, true, (184049/500000)⟩⟩, ⟨.polynomial 85, [94, 31, 93], ⟨189, true, (35471/100000)⟩⟩, ⟨.polynomial 116, [63, 31, 94], ⟨689, true, (10651/25000)⟩⟩, ⟨.polynomial 1, [119, 20, 59, 69, 90], ⟨28, true, (145157/1000000)⟩⟩, ⟨.polynomial 104, [23, 113, 70, 40, 89], ⟨36, true, (3183/31250)⟩⟩, ⟨.polynomial 86, [62, 114, 23, 115, 13], ⟨56, true, (15733/100000)⟩⟩, ⟨.polynomial 87, [116, 23, 115, 27, 14], ⟨69, true, (22001/125000)⟩⟩, ⟨.polynomial 5, [23, 112, 12, 113, 85], ⟨246, true, (39081/200000)⟩⟩]
def state53 : List Endpoint := [⟨246, true, (39081/200000)⟩, ⟨69, true, (22001/125000)⟩, ⟨56, true, (15733/100000)⟩, ⟨36, true, (3183/31250)⟩, ⟨28, true, (145157/1000000)⟩, ⟨689, true, (10651/25000)⟩, ⟨189, true, (35471/100000)⟩, ⟨469, true, (184049/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 8, [24, 103, 0, 104, 35], ⟨247, true, (153633/1000000)⟩⟩, ⟨.polynomial 9, [28, 103, 56, 12, 53], ⟨59, true, (62933/500000)⟩⟩, ⟨.polynomial 13, [26, 104, 60, 72, 90], ⟨149, true, (154011/1000000)⟩⟩, ⟨.polynomial 105, [24, 103, 65, 110, 63], ⟨378, true, (85331/500000)⟩⟩, ⟨.polynomial 106, [69, 104, 66, 38, 64], ⟨578, true, (73639/500000)⟩⟩, ⟨.polynomial 14, [9, 15, 30, 121, 90], ⟨38, true, (73021/500000)⟩⟩, ⟨.polynomial 19, [120, 23, 119, 69, 64, 128, 105], ⟨169, true, (80777/500000)⟩⟩, ⟨.polynomial 23, [70, 122, 111, 30, 128, 19, 98], ⟨17, true, (180123/1000000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (180123/1000000)⟩, ⟨169, true, (80777/500000)⟩, ⟨38, true, (73021/500000)⟩, ⟨578, true, (73639/500000)⟩, ⟨378, true, (85331/500000)⟩, ⟨149, true, (154011/1000000)⟩, ⟨59, true, (62933/500000)⟩, ⟨247, true, (153633/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨17, true, (180123/1000000)⟩, ⟨169, true, (80777/500000)⟩, ⟨38, true, (73021/500000)⟩, ⟨578, true, (73639/500000)⟩, ⟨378, true, (85331/500000)⟩, ⟨149, true, (154011/1000000)⟩, ⟨59, true, (62933/500000)⟩, ⟨247, true, (153633/1000000)⟩, ⟨69, true, (22001/125000)⟩, ⟨56, true, (15733/100000)⟩, ⟨36, true, (3183/31250)⟩, ⟨689, true, (10651/25000)⟩, ⟨189, true, (35471/100000)⟩, ⟨469, true, (184049/500000)⟩, ⟨146, true, (64351/200000)⟩, ⟨456, true, (335333/1000000)⟩, ⟨389, true, (349153/1000000)⟩, ⟨359, true, (75631/250000)⟩, ⟨125, true, (21873/50000)⟩, ⟨249, true, (462931/1000000)⟩, ⟨123, true, (155933/500000)⟩, ⟨235, true, (40949/100000)⟩, ⟨78, false, (131741/250000)⟩, ⟨48, true, (435017/1000000)⟩, ⟨45, true, (402421/1000000)⟩, ⟨39, true, (246703/500000)⟩, ⟨37, true, (93671/250000)⟩, ⟨27, true, (297367/1000000)⟩, ⟨25, true, (76277/200000)⟩, ⟨124, true, (711217/1000000)⟩, ⟨89, true, (374827/500000)⟩, ⟨58, true, (712119/1000000)⟩, ⟨35, true, (712119/1000000)⟩, ⟨457, true, (8129/62500)⟩, ⟨79, true, (247661/1000000)⟩, ⟨127, true, (367967/1000000)⟩, ⟨579, true, (29131/250000)⟩, ⟨679, true, (37451/250000)⟩, ⟨179, true, (16871/100000)⟩, ⟨279, false, (346781/1000000)⟩, ⟨369, false, (11621/25000)⟩, ⟨356, false, (597903/1000000)⟩, ⟨237, true, (22349/100000)⟩, ⟨236, true, (62933/500000)⟩, ⟨567, true, (112269/1000000)⟩, ⟨367, true, (180169/1000000)⟩, ⟨589, true, (12869/100000)⟩, ⟨234, true, (160959/1000000)⟩, ⟨289, true, (52587/100000)⟩, ⟨129, true, (172671/500000)⟩, ⟨128, true, (1017/2500)⟩, ⟨689, false, (602197/1000000)⟩, ⟨78, true, (92309/250000)⟩, ⟨256, true, (133017/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 42, 45, 46, 48, 50, 51, 53, 54, 58, 59, 61, 62, 65, 66, 67, 69, 70, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 25, [14, 88, 76, 18, 77, 53, 64], ⟨167, true, (27163/200000)⟩⟩, ⟨.polynomial 107, [3, 87, 17, 97, 31, 44, 69], ⟨268, true, (168709/1000000)⟩⟩, ⟨.polynomial 28, [85, 88, 77, 45, 19, 89, 57], ⟨256, true, (833/6250)⟩⟩, ⟨.polynomial 29, [20, 30, 9, 45, 28, 91, 72], ⟨279, true, (11751/62500)⟩⟩, ⟨.polynomial 108, [79, 11, 9, 92, 82, 39, 43], ⟨145, true, (36237/200000)⟩⟩, ⟨.polynomial 30, [100, 53, 95, 24, 28, 91, 75], ⟨468, true, (250579/1000000)⟩⟩, ⟨.polynomial 31, [97, 54, 58, 92, 96, 2, 76], ⟨678, true, (190619/1000000)⟩⟩, ⟨.polynomial 89, [31, 11, 86, 33, 30, 89, 73], ⟨347, true, (165947/1000000)⟩⟩]
def state55 : List Endpoint := [⟨347, true, (165947/1000000)⟩, ⟨678, true, (190619/1000000)⟩, ⟨468, true, (250579/1000000)⟩, ⟨145, true, (36237/200000)⟩, ⟨279, true, (11751/62500)⟩, ⟨256, true, (833/6250)⟩, ⟨268, true, (168709/1000000)⟩, ⟨167, true, (27163/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 114, [58, 88, 20, 50, 57, 12, 66], ⟨137, true, (213537/1000000)⟩⟩, ⟨.polynomial 33, [38, 45, 14, 97, 58, 42, 71], ⟨157, true, (175919/1000000)⟩⟩, ⟨.polynomial 34, [12, 11, 26, 103, 40, 91, 78], ⟨168, true, (30227/200000)⟩⟩, ⟨.polynomial 117, [108, 22, 100, 19, 13, 97, 51], ⟨28, true, (149669/1000000)⟩⟩, ⟨.polynomial 36, [59, 13, 97, 98, 32, 25, 75], ⟨369, true, (14029/62500)⟩⟩, ⟨.polynomial 92, [110, 16, 34, 65, 41, 17, 82], ⟨278, true, (263699/1000000)⟩⟩, ⟨.polynomial 93, [38, 87, 93, 48, 37, 50, 80], ⟨479, true, (25621/200000)⟩⟩, ⟨.polynomial 118, [35, 88, 65, 95, 104, 53, 54], ⟨138, true, (237977/1000000)⟩⟩]
def state56 : List Endpoint := [⟨138, true, (237977/1000000)⟩, ⟨479, true, (25621/200000)⟩, ⟨278, true, (263699/1000000)⟩, ⟨369, true, (14029/62500)⟩, ⟨28, true, (149669/1000000)⟩, ⟨168, true, (30227/200000)⟩, ⟨157, true, (175919/1000000)⟩, ⟨137, true, (213537/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 109, [25, 89, 60, 46, 107, 62, 67], ⟨57, true, (183931/1000000)⟩⟩, ⟨.polynomial 39, [113, 25, 103], ⟨29, true, (45251/125000)⟩⟩, ⟨.polynomial 40, [87, 1, 100], ⟨37, false, (59521/100000)⟩⟩, ⟨.polynomial 41, [29, 110, 64], ⟨37, true, (15001/40000)⟩⟩, ⟨.polynomial 43, [114, 20, 97], ⟨14, true, (366123/1000000)⟩⟩, ⟨.polynomial 44, [116, 111, 15], ⟨48, true, (436579/1000000)⟩⟩, ⟨.polynomial 47, [113, 112, 15], ⟨78, true, (376619/1000000)⟩⟩, ⟨.polynomial 94, [113, 31, 88], ⟨689, false, (598617/1000000)⟩⟩]
def state57 : List Endpoint := [⟨689, false, (598617/1000000)⟩, ⟨78, true, (376619/1000000)⟩, ⟨48, true, (436579/1000000)⟩, ⟨14, true, (366123/1000000)⟩, ⟨37, true, (15001/40000)⟩, ⟨37, false, (59521/100000)⟩, ⟨29, true, (45251/125000)⟩, ⟨57, true, (183931/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 95, [1, 89, 97], ⟨79, false, (199003/500000)⟩⟩, ⟨.polynomial 50, [32, 21, 10], ⟨249, true, (234877/500000)⟩⟩, ⟨.polynomial 111, [113, 24, 15], ⟨128, true, (103211/250000)⟩⟩, ⟨.polynomial 51, [114, 113, 28], ⟨129, true, (173777/500000)⟩⟩, ⟨.polynomial 96, [14, 24, 101], ⟨289, true, (108943/200000)⟩⟩, ⟨.polynomial 52, [33, 109, 102], ⟨389, true, (178331/500000)⟩⟩, ⟨.polynomial 53, [107, 106, 29], ⟨146, true, (64363/200000)⟩⟩, ⟨.polynomial 55, [75, 34, 24], ⟨568, true, (225083/500000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (225083/500000)⟩, ⟨146, true, (64363/200000)⟩, ⟨389, true, (178331/500000)⟩, ⟨289, true, (108943/200000)⟩, ⟨129, true, (173777/500000)⟩, ⟨128, true, (103211/250000)⟩, ⟨249, true, (234877/500000)⟩, ⟨79, false, (199003/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨568, true, (225083/500000)⟩, ⟨146, true, (64363/200000)⟩, ⟨389, true, (178331/500000)⟩, ⟨289, true, (108943/200000)⟩, ⟨129, true, (173777/500000)⟩, ⟨128, true, (103211/250000)⟩, ⟨249, true, (234877/500000)⟩, ⟨79, false, (199003/500000)⟩, ⟨689, false, (598617/1000000)⟩, ⟨78, true, (376619/1000000)⟩, ⟨48, true, (436579/1000000)⟩, ⟨14, true, (366123/1000000)⟩, ⟨37, true, (15001/40000)⟩, ⟨37, false, (59521/100000)⟩, ⟨29, true, (45251/125000)⟩, ⟨57, true, (183931/1000000)⟩, ⟨138, true, (237977/1000000)⟩, ⟨479, true, (25621/200000)⟩, ⟨278, true, (263699/1000000)⟩, ⟨369, true, (14029/62500)⟩, ⟨28, true, (149669/1000000)⟩, ⟨157, true, (175919/1000000)⟩, ⟨137, true, (213537/1000000)⟩, ⟨347, true, (165947/1000000)⟩, ⟨678, true, (190619/1000000)⟩, ⟨145, true, (36237/200000)⟩, ⟨279, true, (11751/62500)⟩, ⟨256, true, (833/6250)⟩, ⟨169, true, (80777/500000)⟩, ⟨38, true, (73021/500000)⟩, ⟨578, true, (73639/500000)⟩, ⟨149, true, (154011/1000000)⟩, ⟨59, true, (62933/500000)⟩, ⟨69, true, (22001/125000)⟩, ⟨56, true, (15733/100000)⟩, ⟨36, true, (3183/31250)⟩, ⟨189, true, (35471/100000)⟩, ⟨456, true, (335333/1000000)⟩, ⟨359, true, (75631/250000)⟩, ⟨123, true, (155933/500000)⟩, ⟨235, true, (40949/100000)⟩, ⟨78, false, (131741/250000)⟩, ⟨124, true, (711217/1000000)⟩, ⟨89, true, (374827/500000)⟩, ⟨58, true, (712119/1000000)⟩, ⟨35, true, (712119/1000000)⟩, ⟨79, true, (247661/1000000)⟩, ⟨579, true, (29131/250000)⟩, ⟨679, true, (37451/250000)⟩, ⟨356, false, (597903/1000000)⟩, ⟨237, true, (22349/100000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (20717/31250)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 33, 34, 35, 37, 38, 40, 41, 42, 44, 47, 49, 52, 53, 54, 61, 62, 63, 64, 66, 68, 69, 73, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 115, [24, 48, 70], ⟨689, true, (433423/1000000)⟩⟩, ⟨.polynomial 58, [12, 65], ⟨15, true, (35369/250000)⟩⟩, ⟨.polynomial 97, [42, 63], ⟨234, true, (164933/1000000)⟩⟩, ⟨.polynomial 112, [40, 52], ⟨345, true, (8709/62500)⟩⟩, ⟨.polynomial 98, [6, 57], ⟨358, true, (125531/1000000)⟩⟩, ⟨.polynomial 99, [43, 56], ⟨589, true, (25771/200000)⟩⟩, ⟨.polynomial 101, [31], ⟨134, false, (163763/200000)⟩⟩, ⟨.polynomial 113, [3], ⟨135, false, (53791/62500)⟩⟩]
def state59 : List Endpoint := [⟨135, false, (53791/62500)⟩, ⟨134, false, (163763/200000)⟩, ⟨589, true, (25771/200000)⟩, ⟨358, true, (125531/1000000)⟩, ⟨345, true, (8709/62500)⟩, ⟨234, true, (164933/1000000)⟩, ⟨15, true, (35369/250000)⟩, ⟨689, true, (433423/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 91, 41, 101, 53, 48, 46], ⟨356, true, (102559/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 92, 42, 102, 21, 59, 86], ⟨367, true, (11631/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 93, 43, 103, 25, 95, 57], ⟨567, true, (113143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 2, 45, 46, 21, 92, 87], ⟨468, true, (63653/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 2, 100, 47, 10, 92, 33], ⟨156, true, (53209/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [26, 3, 101, 48, 45, 51, 60], ⟨569, true, (74253/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [77, 14, 101, 48, 59, 43], ⟨36, true, (102813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [78, 15, 102, 49, 109, 55, 101], ⟨236, true, (31731/250000)⟩⟩]
def state60 : List Endpoint := [⟨236, true, (31731/250000)⟩, ⟨36, true, (102813/1000000)⟩, ⟨569, true, (74253/500000)⟩, ⟨156, true, (53209/250000)⟩, ⟨468, true, (63653/250000)⟩, ⟨567, true, (113143/1000000)⟩, ⟨367, true, (11631/62500)⟩, ⟨356, true, (102559/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [79, 46, 25, 31, 110, 56, 102], ⟨237, true, (115191/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [80, 47, 26, 32, 83, 12], ⟨357, false, (141031/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [81, 48, 27, 33, 81], ⟨578, false, (12283/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [60, 43, 106, 107, 34, 63], ⟨56, true, (158137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [61, 44, 107, 108, 86, 2, 15], ⟨356, false, (591931/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [62, 45, 108, 109, 86, 98, 23], ⟨369, false, (459139/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [63, 46, 109, 110, 85, 3], ⟨568, false, (615577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [85, 93, 69, 32, 37, 78], ⟨279, false, (169691/500000)⟩⟩]
def state61 : List Endpoint := [⟨279, false, (169691/500000)⟩, ⟨568, false, (615577/1000000)⟩, ⟨369, false, (459139/1000000)⟩, ⟨356, false, (591931/1000000)⟩, ⟨56, true, (158137/1000000)⟩, ⟨578, false, (12283/40000)⟩, ⟨357, false, (141031/500000)⟩, ⟨237, true, (115191/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [81, 54, 42, 109, 28, 96, 60], ⟨179, true, (539/3125)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [82, 55, 43, 110, 108, 11, 24], ⟨679, true, (152513/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [82, 54, 109, 110, 68, 32], ⟨246, true, (9827/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [83, 55, 110, 111, 113, 43, 29], ⟨368, true, (80503/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [84, 56, 111, 112, 88, 59], ⟨146, false, (547933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [22, 103, 51, 52, 67, 104, 101], ⟨579, true, (116797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [84, 47, 107, 53, 69, 72, 34], ⟨127, true, (184969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [85, 48, 108, 54, 15, 4, 114], ⟨267, true, (55923/500000)⟩⟩]
def state62 : List Endpoint := [⟨267, true, (55923/500000)⟩, ⟨127, true, (184969/500000)⟩, ⟨579, true, (116797/1000000)⟩, ⟨146, false, (547933/1000000)⟩, ⟨368, true, (80503/500000)⟩, ⟨246, true, (9827/50000)⟩, ⟨679, true, (152513/1000000)⟩, ⟨179, true, (539/3125)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨267, true, (55923/500000)⟩, ⟨127, true, (184969/500000)⟩, ⟨579, true, (116797/1000000)⟩, ⟨146, false, (547933/1000000)⟩, ⟨368, true, (80503/500000)⟩, ⟨246, true, (9827/50000)⟩, ⟨679, true, (152513/1000000)⟩, ⟨179, true, (539/3125)⟩, ⟨279, false, (169691/500000)⟩, ⟨568, false, (615577/1000000)⟩, ⟨369, false, (459139/1000000)⟩, ⟨356, false, (591931/1000000)⟩, ⟨56, true, (158137/1000000)⟩, ⟨237, true, (115191/500000)⟩, ⟨236, true, (31731/250000)⟩, ⟨36, true, (102813/1000000)⟩, ⟨569, true, (74253/500000)⟩, ⟨156, true, (53209/250000)⟩, ⟨468, true, (63653/250000)⟩, ⟨567, true, (113143/1000000)⟩, ⟨367, true, (11631/62500)⟩, ⟨356, true, (102559/250000)⟩, ⟨135, false, (53791/62500)⟩, ⟨589, true, (25771/200000)⟩, ⟨358, true, (125531/1000000)⟩, ⟨234, true, (164933/1000000)⟩, ⟨15, true, (35369/250000)⟩, ⟨146, true, (64363/200000)⟩, ⟨389, true, (178331/500000)⟩, ⟨289, true, (108943/200000)⟩, ⟨129, true, (173777/500000)⟩, ⟨128, true, (103211/250000)⟩, ⟨79, false, (199003/500000)⟩, ⟨689, false, (598617/1000000)⟩, ⟨78, true, (376619/1000000)⟩, ⟨14, true, (366123/1000000)⟩, ⟨57, true, (183931/1000000)⟩, ⟨479, true, (25621/200000)⟩, ⟨369, true, (14029/62500)⟩, ⟨28, true, (149669/1000000)⟩, ⟨347, true, (165947/1000000)⟩, ⟨678, true, (190619/1000000)⟩, ⟨145, true, (36237/200000)⟩, ⟨279, true, (11751/62500)⟩, ⟨256, true, (833/6250)⟩, ⟨169, true, (80777/500000)⟩, ⟨578, true, (73639/500000)⟩, ⟨59, true, (62933/500000)⟩, ⟨69, true, (22001/125000)⟩, ⟨456, true, (335333/1000000)⟩, ⟨124, true, (711217/1000000)⟩, ⟨89, true, (374827/500000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 43, 47, 49, 51, 52, 55, 56, 57, 58, 59, 60, 62, 64, 65, 69, 74, 75, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 37, 77, 40, 78, 27, 45], ⟨167, true, (137039/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 0, 74, 75, 51, 6], ⟨247, true, (19259/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [11, 43, 48, 21, 49, 50, 53], ⟨79, true, (126257/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 44, 49, 22, 14, 27], ⟨357, false, (55353/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [37, 74, 10, 45, 53, 80, 79], ⟨457, true, (16331/125000)⟩⟩, ⟨.polynomial 62, [93, 24], ⟨35, true, (712993/1000000)⟩⟩, ⟨.polynomial 63, [94, 25], ⟨58, true, (712993/1000000)⟩⟩, ⟨.polynomial 64, [95, 13], ⟨89, true, (752363/1000000)⟩⟩]
def state63 : List Endpoint := [⟨89, true, (752363/1000000)⟩, ⟨58, true, (712993/1000000)⟩, ⟨35, true, (712993/1000000)⟩, ⟨457, true, (16331/125000)⟩, ⟨357, false, (55353/200000)⟩, ⟨79, true, (126257/500000)⟩, ⟨247, true, (19259/125000)⟩, ⟨167, true, (137039/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 65, [8, 81], ⟨124, true, (44481/62500)⟩⟩, ⟨.polynomial 66, [102, 21, 53], ⟨25, true, (384417/1000000)⟩⟩, ⟨.polynomial 67, [103, 98, 10], ⟨27, true, (148923/500000)⟩⟩, ⟨.polynomial 68, [26, 99, 31], ⟨37, true, (381909/1000000)⟩⟩, ⟨.polynomial 69, [27, 60, 50], ⟨39, true, (100657/200000)⟩⟩, ⟨.polynomial 70, [104, 49, 8], ⟨45, true, (407579/1000000)⟩⟩, ⟨.polynomial 72, [106, 101, 32], ⟨48, true, (110153/250000)⟩⟩, ⟨.polynomial 73, [106, 12, 52], ⟨49, true, (473619/1000000)⟩⟩]
def state64 : List Endpoint := [⟨49, true, (473619/1000000)⟩, ⟨48, true, (110153/250000)⟩, ⟨45, true, (407579/1000000)⟩, ⟨39, true, (100657/200000)⟩, ⟨37, true, (381909/1000000)⟩, ⟨27, true, (148923/500000)⟩, ⟨25, true, (384417/1000000)⟩, ⟨124, true, (44481/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 75, [78, 13, 86], ⟨78, false, (522111/1000000)⟩⟩, ⟨.polynomial 76, [30, 102, 96], ⟨235, true, (208191/500000)⟩⟩, ⟨.polynomial 77, [32, 102, 96], ⟨123, true, (78231/250000)⟩⟩, ⟨.polynomial 102, [17, 62, 56], ⟨249, true, (470193/1000000)⟩⟩, ⟨.polynomial 79, [64, 104, 37], ⟨125, true, (109779/250000)⟩⟩, ⟨.polynomial 81, [100, 98, 23], ⟨359, true, (302797/1000000)⟩⟩, ⟨.polynomial 83, [17, 95, 41], ⟨456, true, (336791/1000000)⟩⟩, ⟨.polynomial 84, [97, 96, 22], ⟨146, true, (323039/1000000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (323039/1000000)⟩, ⟨456, true, (336791/1000000)⟩, ⟨359, true, (302797/1000000)⟩, ⟨125, true, (109779/250000)⟩, ⟨249, true, (470193/1000000)⟩, ⟨123, true, (78231/250000)⟩, ⟨235, true, (208191/500000)⟩, ⟨78, false, (522111/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 103, [97, 61, 30], ⟨469, true, (186809/500000)⟩⟩, ⟨.polynomial 85, [96, 32, 95], ⟨189, true, (4481/12500)⟩⟩, ⟨.polynomial 116, [67, 32, 96], ⟨689, true, (109033/250000)⟩⟩, ⟨.polynomial 86, [63, 114, 20, 115, 10], ⟨56, true, (79881/500000)⟩⟩, ⟨.polynomial 87, [116, 20, 115, 25, 11], ⟨69, true, (178991/1000000)⟩⟩, ⟨.polynomial 5, [20, 112, 9, 113, 85], ⟨246, true, (196693/1000000)⟩⟩, ⟨.polynomial 8, [21, 103, 0, 104, 33], ⟨247, true, (154179/1000000)⟩⟩, ⟨.polynomial 9, [25, 103, 57, 9, 53], ⟨59, true, (63409/500000)⟩⟩]
def state66 : List Endpoint := [⟨59, true, (63409/500000)⟩, ⟨247, true, (154179/1000000)⟩, ⟨246, true, (196693/1000000)⟩, ⟨69, true, (178991/1000000)⟩, ⟨56, true, (79881/500000)⟩, ⟨689, true, (109033/250000)⟩, ⟨189, true, (4481/12500)⟩, ⟨469, true, (186809/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 13, [23, 104, 62, 74, 90], ⟨149, true, (987/6250)⟩⟩, ⟨.polynomial 119, [5, 37, 120, 54, 42], ⟨36, true, (103763/1000000)⟩⟩, ⟨.polynomial 105, [22, 104, 68, 111, 66], ⟨378, true, (177241/1000000)⟩⟩, ⟨.polynomial 106, [71, 105, 69, 37, 67], ⟨578, true, (153499/1000000)⟩⟩, ⟨.polynomial 14, [75, 64, 28, 122, 91], ⟨38, true, (74811/500000)⟩⟩, ⟨.polynomial 19, [121, 21, 120, 72, 67, 129, 106], ⟨169, true, (163139/1000000)⟩⟩, ⟨.polynomial 23, [73, 123, 112, 28, 129, 17, 99], ⟨17, true, (181089/1000000)⟩⟩, ⟨.polynomial 107, [2, 122, 67, 132, 31, 53, 104], ⟨268, true, (34263/200000)⟩⟩]
def state67 : List Endpoint := [⟨268, true, (34263/200000)⟩, ⟨17, true, (181089/1000000)⟩, ⟨169, true, (163139/1000000)⟩, ⟨38, true, (74811/500000)⟩, ⟨578, true, (153499/1000000)⟩, ⟨378, true, (177241/1000000)⟩, ⟨36, true, (103763/1000000)⟩, ⟨149, true, (987/6250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨268, true, (34263/200000)⟩, ⟨17, true, (181089/1000000)⟩, ⟨169, true, (163139/1000000)⟩, ⟨38, true, (74811/500000)⟩, ⟨578, true, (153499/1000000)⟩, ⟨378, true, (177241/1000000)⟩, ⟨36, true, (103763/1000000)⟩, ⟨149, true, (987/6250)⟩, ⟨59, true, (63409/500000)⟩, ⟨247, true, (154179/1000000)⟩, ⟨69, true, (178991/1000000)⟩, ⟨56, true, (79881/500000)⟩, ⟨689, true, (109033/250000)⟩, ⟨189, true, (4481/12500)⟩, ⟨469, true, (186809/500000)⟩, ⟨146, true, (323039/1000000)⟩, ⟨456, true, (336791/1000000)⟩, ⟨359, true, (302797/1000000)⟩, ⟨249, true, (470193/1000000)⟩, ⟨123, true, (78231/250000)⟩, ⟨235, true, (208191/500000)⟩, ⟨48, true, (110153/250000)⟩, ⟨45, true, (407579/1000000)⟩, ⟨39, true, (100657/200000)⟩, ⟨37, true, (381909/1000000)⟩, ⟨27, true, (148923/500000)⟩, ⟨25, true, (384417/1000000)⟩, ⟨124, true, (44481/62500)⟩, ⟨89, true, (752363/1000000)⟩, ⟨35, true, (712993/1000000)⟩, ⟨457, true, (16331/125000)⟩, ⟨357, false, (55353/200000)⟩, ⟨127, true, (184969/500000)⟩, ⟨579, true, (116797/1000000)⟩, ⟨679, true, (152513/1000000)⟩, ⟨179, true, (539/3125)⟩, ⟨279, false, (169691/500000)⟩, ⟨568, false, (615577/1000000)⟩, ⟨369, false, (459139/1000000)⟩, ⟨356, false, (591931/1000000)⟩, ⟨237, true, (115191/500000)⟩, ⟨236, true, (31731/250000)⟩, ⟨569, true, (74253/500000)⟩, ⟨567, true, (113143/1000000)⟩, ⟨367, true, (11631/62500)⟩, ⟨589, true, (25771/200000)⟩, ⟨234, true, (164933/1000000)⟩, ⟨389, true, (178331/500000)⟩, ⟨289, true, (108943/200000)⟩, ⟨129, true, (173777/500000)⟩, ⟨128, true, (103211/250000)⟩, ⟨689, false, (598617/1000000)⟩, ⟨78, true, (376619/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨249, false, (161566205087/200000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 41, 42, 46, 47, 48, 49, 50, 51, 53, 54, 56, 59, 60, 63, 65, 68, 69, 70, 71, 73, 74, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 28, [81, 84, 73, 41, 17, 85, 54], ⟨256, true, (133459/1000000)⟩⟩, ⟨.polynomial 29, [18, 26, 9, 41, 24, 87, 68], ⟨279, true, (7623/40000)⟩⟩, ⟨.polynomial 108, [75, 11, 9, 88, 78, 34, 38], ⟨145, true, (11681/62500)⟩⟩, ⟨.polynomial 30, [96, 51, 91, 21, 24, 87, 71], ⟨468, true, (128079/500000)⟩⟩, ⟨.polynomial 31, [93, 52, 56, 88, 92, 2, 72], ⟨678, true, (39137/200000)⟩⟩, ⟨.polynomial 89, [27, 10, 82, 29, 26, 85, 69], ⟨347, true, (85713/500000)⟩⟩, ⟨.polynomial 114, [56, 84, 19, 46, 55, 11, 62], ⟨137, true, (221469/1000000)⟩⟩, ⟨.polynomial 120, [59, 49, 78, 18, 35, 50, 44], ⟨79, true, (126639/500000)⟩⟩]
def state68 : List Endpoint := [⟨79, true, (126639/500000)⟩, ⟨137, true, (221469/1000000)⟩, ⟨347, true, (85713/500000)⟩, ⟨678, true, (39137/200000)⟩, ⟨468, true, (128079/500000)⟩, ⟨145, true, (11681/62500)⟩, ⟨279, true, (7623/40000)⟩, ⟨256, true, (133459/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 33, [35, 41, 15, 94, 57, 38, 68], ⟨157, true, (88643/500000)⟩⟩, ⟨.polynomial 34, [12, 11, 56, 100, 37, 88, 75], ⟨168, true, (19157/125000)⟩⟩, ⟨.polynomial 117, [105, 22, 97, 20, 13, 94, 48], ⟨28, true, (154901/1000000)⟩⟩, ⟨.polynomial 36, [57, 13, 94, 95, 30, 25, 72], ⟨369, true, (227977/1000000)⟩⟩, ⟨.polynomial 92, [107, 16, 32, 64, 38, 17, 79], ⟨278, true, (137149/500000)⟩⟩, ⟨.polynomial 93, [35, 84, 90, 5, 34, 46, 77], ⟨479, true, (2603/20000)⟩⟩, ⟨.polynomial 118, [33, 85, 64, 92, 101, 49, 50], ⟨138, true, (3846/15625)⟩⟩, ⟨.polynomial 109, [26, 86, 58, 43, 104, 60, 66], ⟨57, true, (187041/1000000)⟩⟩]
def state69 : List Endpoint := [⟨57, true, (187041/1000000)⟩, ⟨138, true, (3846/15625)⟩, ⟨479, true, (2603/20000)⟩, ⟨278, true, (137149/500000)⟩, ⟨369, true, (227977/1000000)⟩, ⟨28, true, (154901/1000000)⟩, ⟨168, true, (19157/125000)⟩, ⟨157, true, (88643/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 39, [110, 26, 100], ⟨29, true, (364991/1000000)⟩⟩, ⟨.polynomial 40, [84, 1, 97], ⟨37, false, (5921/10000)⟩⟩, ⟨.polynomial 41, [24, 107, 62], ⟨37, true, (382859/1000000)⟩⟩, ⟨.polynomial 43, [111, 20, 94], ⟨14, true, (367089/1000000)⟩⟩, ⟨.polynomial 44, [113, 108, 16], ⟨48, true, (221079/500000)⟩⟩, ⟨.polynomial 121, [5, 73, 25], ⟨58, true, (717159/1000000)⟩⟩, ⟨.polynomial 47, [111, 110, 17], ⟨78, true, (76337/200000)⟩⟩, ⟨.polynomial 95, [15, 86, 94], ⟨78, false, (521347/1000000)⟩⟩]
def state70 : List Endpoint := [⟨78, false, (521347/1000000)⟩, ⟨78, true, (76337/200000)⟩, ⟨58, true, (717159/1000000)⟩, ⟨48, true, (221079/500000)⟩, ⟨14, true, (367089/1000000)⟩, ⟨37, true, (382859/1000000)⟩, ⟨37, false, (5921/10000)⟩, ⟨29, true, (364991/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 95, [1, 87, 95], ⟨79, false, (19647/50000)⟩⟩, ⟨.polynomial 50, [34, 23, 11], ⟨249, true, (59363/125000)⟩⟩, ⟨.polynomial 122, [112, 13, 30], ⟨258, true, (520797/1000000)⟩⟩, ⟨.polynomial 111, [112, 27, 17], ⟨128, true, (417571/1000000)⟩⟩, ⟨.polynomial 51, [113, 112, 30], ⟨129, true, (349139/1000000)⟩⟩, ⟨.polynomial 96, [16, 27, 100], ⟨289, true, (557873/1000000)⟩⟩, ⟨.polynomial 52, [35, 108, 101], ⟨389, true, (363241/1000000)⟩⟩, ⟨.polynomial 55, [74, 35, 26], ⟨568, true, (462327/1000000)⟩⟩]
def state71 : List Endpoint := [⟨568, true, (462327/1000000)⟩, ⟨389, true, (363241/1000000)⟩, ⟨289, true, (557873/1000000)⟩, ⟨129, true, (349139/1000000)⟩, ⟨128, true, (417571/1000000)⟩, ⟨258, true, (520797/1000000)⟩, ⟨249, true, (59363/125000)⟩, ⟨79, false, (19647/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨568, true, (462327/1000000)⟩, ⟨389, true, (363241/1000000)⟩, ⟨289, true, (557873/1000000)⟩, ⟨129, true, (349139/1000000)⟩, ⟨128, true, (417571/1000000)⟩, ⟨258, true, (520797/1000000)⟩, ⟨249, true, (59363/125000)⟩, ⟨79, false, (19647/50000)⟩, ⟨78, false, (521347/1000000)⟩, ⟨78, true, (76337/200000)⟩, ⟨58, true, (717159/1000000)⟩, ⟨48, true, (221079/500000)⟩, ⟨14, true, (367089/1000000)⟩, ⟨37, true, (382859/1000000)⟩, ⟨37, false, (5921/10000)⟩, ⟨29, true, (364991/1000000)⟩, ⟨57, true, (187041/1000000)⟩, ⟨138, true, (3846/15625)⟩, ⟨479, true, (2603/20000)⟩, ⟨278, true, (137149/500000)⟩, ⟨369, true, (227977/1000000)⟩, ⟨28, true, (154901/1000000)⟩, ⟨157, true, (88643/500000)⟩, ⟨79, true, (126639/500000)⟩, ⟨137, true, (221469/1000000)⟩, ⟨347, true, (85713/500000)⟩, ⟨678, true, (39137/200000)⟩, ⟨145, true, (11681/62500)⟩, ⟨279, true, (7623/40000)⟩, ⟨256, true, (133459/1000000)⟩, ⟨169, true, (163139/1000000)⟩, ⟨38, true, (74811/500000)⟩, ⟨578, true, (153499/1000000)⟩, ⟨378, true, (177241/1000000)⟩, ⟨36, true, (103763/1000000)⟩, ⟨149, true, (987/6250)⟩, ⟨59, true, (63409/500000)⟩, ⟨69, true, (178991/1000000)⟩, ⟨56, true, (79881/500000)⟩, ⟨189, true, (4481/12500)⟩, ⟨146, true, (323039/1000000)⟩, ⟨456, true, (336791/1000000)⟩, ⟨359, true, (302797/1000000)⟩, ⟨123, true, (78231/250000)⟩, ⟨235, true, (208191/500000)⟩, ⟨124, true, (44481/62500)⟩, ⟨89, true, (752363/1000000)⟩, ⟨35, true, (712993/1000000)⟩, ⟨357, false, (55353/200000)⟩, ⟨579, true, (116797/1000000)⟩, ⟨679, true, (152513/1000000)⟩, ⟨356, false, (591931/1000000)⟩, ⟨237, true, (115191/500000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 51, 52, 59, 60, 61, 63, 65, 66, 71, 72, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 115, [26, 50, 70], ⟨689, true, (220599/500000)⟩⟩, ⟨.polynomial 58, [13, 65], ⟨15, true, (141849/1000000)⟩⟩, ⟨.polynomial 97, [46, 63], ⟨234, true, (167709/1000000)⟩⟩, ⟨.polynomial 112, [44, 54], ⟨345, true, (35479/250000)⟩⟩, ⟨.polynomial 123, [37, 52], ⟨358, true, (129289/1000000)⟩⟩, ⟨.polynomial 99, [47, 58], ⟨589, true, (128971/1000000)⟩⟩, ⟨.polynomial 101, [33], ⟨134, false, (50819/62500)⟩⟩, ⟨.polynomial 113, [3], ⟨135, false, (214521/250000)⟩⟩]
def state72 : List Endpoint := [⟨135, false, (214521/250000)⟩, ⟨134, false, (50819/62500)⟩, ⟨589, true, (128971/1000000)⟩, ⟨358, true, (129289/1000000)⟩, ⟨345, true, (35479/250000)⟩, ⟨234, true, (167709/1000000)⟩, ⟨15, true, (141849/1000000)⟩, ⟨689, true, (220599/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 91, 45, 100, 55, 52, 50], ⟨356, true, (413461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 92, 46, 101, 22, 61, 86], ⟨367, true, (95273/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 93, 47, 102, 26, 95, 59], ⟨567, true, (56869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 2, 49, 45, 22, 92, 87], ⟨468, true, (258527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [26, 2, 100, 46, 10, 92, 34], ⟨156, true, (21381/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [27, 3, 101, 47, 49, 55, 62], ⟨569, true, (37309/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [77, 14, 101, 52, 61, 45], ⟨36, true, (12997/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [78, 15, 102, 53, 108, 59, 101], ⟨236, true, (127663/1000000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (127663/1000000)⟩, ⟨36, true, (12997/125000)⟩, ⟨569, true, (37309/250000)⟩, ⟨156, true, (21381/100000)⟩, ⟨468, true, (258527/1000000)⟩, ⟨567, true, (56869/500000)⟩, ⟨367, true, (95273/500000)⟩, ⟨356, true, (413461/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [79, 48, 25, 32, 109, 60, 102], ⟨237, true, (235261/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [80, 49, 26, 33, 83, 12], ⟨357, false, (272583/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [81, 50, 27, 34, 81], ⟨578, false, (298899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [27, 45, 106, 107, 35, 29], ⟨56, true, (80647/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [28, 46, 107, 108, 43, 66], ⟨69, true, (17939/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [29, 47, 108, 109, 87, 3, 16], ⟨356, false, (586551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [30, 48, 109, 110, 87, 99, 23], ⟨369, false, (226973/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [31, 49, 110, 111, 86, 4], ⟨568, false, (611403/1000000)⟩⟩]
def state74 : List Endpoint := [⟨568, false, (611403/1000000)⟩, ⟨369, false, (226973/500000)⟩, ⟨356, false, (586551/1000000)⟩, ⟨69, true, (17939/100000)⟩, ⟨56, true, (80647/500000)⟩, ⟨578, false, (298899/1000000)⟩, ⟨357, false, (272583/1000000)⟩, ⟨237, true, (235261/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 8,9, true⟩, [86, 23, 3, 111, 86], ⟨689, false, (119047/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [87, 95, 48, 34, 40, 81], ⟨279, false, (41781/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [84, 58, 45, 111, 29, 98, 65], ⟨179, true, (175279/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [85, 59, 46, 112, 110, 13, 26], ⟨679, true, (19307/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [85, 58, 111, 112, 73, 34], ⟨246, true, (197477/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [86, 59, 112, 113, 115, 46, 30], ⟨368, true, (163461/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [87, 60, 113, 114, 90, 65], ⟨146, false, (273641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [24, 105, 55, 56, 73, 106, 103], ⟨579, true, (23399/200000)⟩⟩]
def state75 : List Endpoint := [⟨579, true, (23399/200000)⟩, ⟨146, false, (273641/500000)⟩, ⟨368, true, (163461/1000000)⟩, ⟨246, true, (197477/1000000)⟩, ⟨679, true, (19307/125000)⟩, ⟨179, true, (175279/1000000)⟩, ⟨279, false, (41781/125000)⟩, ⟨689, false, (119047/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨579, true, (23399/200000)⟩, ⟨146, false, (273641/500000)⟩, ⟨368, true, (163461/1000000)⟩, ⟨246, true, (197477/1000000)⟩, ⟨679, true, (19307/125000)⟩, ⟨179, true, (175279/1000000)⟩, ⟨279, false, (41781/125000)⟩, ⟨689, false, (119047/200000)⟩, ⟨568, false, (611403/1000000)⟩, ⟨369, false, (226973/500000)⟩, ⟨356, false, (586551/1000000)⟩, ⟨69, true, (17939/100000)⟩, ⟨56, true, (80647/500000)⟩, ⟨237, true, (235261/1000000)⟩, ⟨236, true, (127663/1000000)⟩, ⟨36, true, (12997/125000)⟩, ⟨569, true, (37309/250000)⟩, ⟨156, true, (21381/100000)⟩, ⟨468, true, (258527/1000000)⟩, ⟨567, true, (56869/500000)⟩, ⟨367, true, (95273/500000)⟩, ⟨356, true, (413461/1000000)⟩, ⟨135, false, (214521/250000)⟩, ⟨589, true, (128971/1000000)⟩, ⟨234, true, (167709/1000000)⟩, ⟨15, true, (141849/1000000)⟩, ⟨389, true, (363241/1000000)⟩, ⟨289, true, (557873/1000000)⟩, ⟨129, true, (349139/1000000)⟩, ⟨128, true, (417571/1000000)⟩, ⟨258, true, (520797/1000000)⟩, ⟨79, false, (19647/50000)⟩, ⟨78, true, (76337/200000)⟩, ⟨14, true, (367089/1000000)⟩, ⟨57, true, (187041/1000000)⟩, ⟨138, true, (3846/15625)⟩, ⟨479, true, (2603/20000)⟩, ⟨369, true, (227977/1000000)⟩, ⟨28, true, (154901/1000000)⟩, ⟨347, true, (85713/500000)⟩, ⟨678, true, (39137/200000)⟩, ⟨145, true, (11681/62500)⟩, ⟨279, true, (7623/40000)⟩, ⟨256, true, (133459/1000000)⟩, ⟨169, true, (163139/1000000)⟩, ⟨578, true, (153499/1000000)⟩, ⟨149, true, (987/6250)⟩, ⟨59, true, (63409/500000)⟩, ⟨146, true, (323039/1000000)⟩, ⟨456, true, (336791/1000000)⟩, ⟨123, true, (78231/250000)⟩, ⟨124, true, (44481/62500)⟩, ⟨89, true, (752363/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 33, 34, 35, 36, 37, 39, 41, 44, 48, 49, 50, 52, 53, 57, 58, 59, 60, 61, 62, 64, 67, 68, 72, 73, 75, 77, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 36, 77, 39, 50, 51, 28], ⟨127, true, (92827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [56, 37, 78, 40, 15, 4, 84], ⟨267, true, (112187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 38, 79, 41, 80, 50, 46], ⟨167, true, (27613/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 0, 76, 77, 54, 6], ⟨247, true, (2414/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [12, 44, 49, 23, 51, 15, 56], ⟨79, true, (51277/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [12, 75, 9, 45, 54, 81, 80], ⟨457, true, (13109/100000)⟩⟩, ⟨.polynomial 62, [94, 25], ⟨35, true, (178397/250000)⟩⟩, ⟨.polynomial 64, [95, 11], ⟨89, true, (377153/500000)⟩⟩]
def state76 : List Endpoint := [⟨89, true, (377153/500000)⟩, ⟨35, true, (178397/250000)⟩, ⟨457, true, (13109/100000)⟩, ⟨79, true, (51277/200000)⟩, ⟨247, true, (2414/15625)⟩, ⟨167, true, (27613/200000)⟩, ⟨267, true, (112187/1000000)⟩, ⟨127, true, (92827/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 65, [6, 81], ⟨124, true, (712037/1000000)⟩⟩, ⟨.polynomial 124, [101, 100, 12], ⟨24, true, (383477/1000000)⟩⟩, ⟨.polynomial 66, [102, 22, 53], ⟨25, true, (387753/1000000)⟩⟩, ⟨.polynomial 67, [103, 99, 9], ⟨27, true, (298187/1000000)⟩⟩, ⟨.polynomial 68, [27, 100, 32], ⟨37, true, (193761/500000)⟩⟩, ⟨.polynomial 69, [28, 24, 50], ⟨39, true, (511343/1000000)⟩⟩, ⟨.polynomial 70, [104, 48, 8], ⟨45, true, (411131/1000000)⟩⟩, ⟨.polynomial 72, [106, 102, 33], ⟨48, true, (444527/1000000)⟩⟩]
def state77 : List Endpoint := [⟨48, true, (444527/1000000)⟩, ⟨45, true, (411131/1000000)⟩, ⟨39, true, (511343/1000000)⟩, ⟨37, true, (193761/500000)⟩, ⟨27, true, (298187/1000000)⟩, ⟨25, true, (387753/1000000)⟩, ⟨24, true, (383477/1000000)⟩, ⟨124, true, (712037/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 73, [106, 11, 52], ⟨49, true, (95907/200000)⟩⟩, ⟨.polynomial 125, [51, 49, 62], ⟨58, true, (28889/40000)⟩⟩, ⟨.polynomial 75, [80, 13, 88], ⟨78, false, (3239/6250)⟩⟩, ⟨.polynomial 76, [32, 104, 98], ⟨235, true, (421261/1000000)⟩⟩, ⟨.polynomial 77, [34, 104, 98], ⟨123, true, (313663/1000000)⟩⟩, ⟨.polynomial 102, [17, 63, 57], ⟨249, true, (475221/1000000)⟩⟩, ⟨.polynomial 79, [65, 106, 39], ⟨125, true, (440269/1000000)⟩⟩, ⟨.polynomial 81, [102, 100, 23], ⟨359, true, (60599/200000)⟩⟩]
def state78 : List Endpoint := [⟨359, true, (60599/200000)⟩, ⟨125, true, (440269/1000000)⟩, ⟨249, true, (475221/1000000)⟩, ⟨123, true, (313663/1000000)⟩, ⟨235, true, (421261/1000000)⟩, ⟨78, false, (3239/6250)⟩, ⟨58, true, (28889/40000)⟩, ⟨49, true, (95907/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 83, [18, 97, 43], ⟨456, true, (84457/250000)⟩⟩, ⟨.polynomial 84, [99, 98, 22], ⟨146, true, (64813/200000)⟩⟩, ⟨.polynomial 103, [99, 62, 30], ⟨469, true, (188803/500000)⟩⟩, ⟨.polynomial 85, [98, 32, 97], ⟨189, true, (361279/1000000)⟩⟩, ⟨.polynomial 116, [68, 32, 98], ⟨689, true, (443141/1000000)⟩⟩, ⟨.polynomial 86, [63, 116, 11, 117, 10], ⟨56, true, (16317/100000)⟩⟩, ⟨.polynomial 87, [118, 22, 117, 25, 11], ⟨69, true, (45343/250000)⟩⟩, ⟨.polynomial 5, [22, 114, 9, 115, 88], ⟨246, true, (197587/1000000)⟩⟩]
def state79 : List Endpoint := [⟨246, true, (197587/1000000)⟩, ⟨69, true, (45343/250000)⟩, ⟨56, true, (16317/100000)⟩, ⟨689, true, (443141/1000000)⟩, ⟨189, true, (361279/1000000)⟩, ⟨469, true, (188803/500000)⟩, ⟨146, true, (64813/200000)⟩, ⟨456, true, (84457/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 8, [23, 105, 0, 106, 33], ⟨247, true, (154573/1000000)⟩⟩, ⟨.polynomial 9, [26, 105, 58, 9, 55], ⟨59, true, (127427/1000000)⟩⟩, ⟨.polynomial 126, [13, 80, 62, 116, 94], ⟨139, true, (285453/1000000)⟩⟩, ⟨.polynomial 13, [26, 107, 63, 76, 94], ⟨149, true, (40187/250000)⟩⟩, ⟨.polynomial 119, [6, 38, 123, 57, 44], ⟨36, true, (21303/200000)⟩⟩, ⟨.polynomial 105, [24, 107, 69, 114, 68], ⟨378, true, (182053/1000000)⟩⟩, ⟨.polynomial 106, [72, 108, 70, 38, 69], ⟨578, true, (19739/125000)⟩⟩, ⟨.polynomial 127, [124, 44, 38, 39, 45], ⟨157, true, (35747/200000)⟩⟩]
def state80 : List Endpoint := [⟨157, true, (35747/200000)⟩, ⟨578, true, (19739/125000)⟩, ⟨378, true, (182053/1000000)⟩, ⟨36, true, (21303/200000)⟩, ⟨149, true, (40187/250000)⟩, ⟨139, true, (285453/1000000)⟩, ⟨59, true, (127427/1000000)⟩, ⟨247, true, (154573/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨157, true, (35747/200000)⟩, ⟨578, true, (19739/125000)⟩, ⟨378, true, (182053/1000000)⟩, ⟨36, true, (21303/200000)⟩, ⟨149, true, (40187/250000)⟩, ⟨139, true, (285453/1000000)⟩, ⟨59, true, (127427/1000000)⟩, ⟨247, true, (154573/1000000)⟩, ⟨69, true, (45343/250000)⟩, ⟨56, true, (16317/100000)⟩, ⟨689, true, (443141/1000000)⟩, ⟨189, true, (361279/1000000)⟩, ⟨469, true, (188803/500000)⟩, ⟨146, true, (64813/200000)⟩, ⟨456, true, (84457/250000)⟩, ⟨359, true, (60599/200000)⟩, ⟨125, true, (440269/1000000)⟩, ⟨249, true, (475221/1000000)⟩, ⟨123, true, (313663/1000000)⟩, ⟨235, true, (421261/1000000)⟩, ⟨49, true, (95907/200000)⟩, ⟨48, true, (444527/1000000)⟩, ⟨45, true, (411131/1000000)⟩, ⟨39, true, (511343/1000000)⟩, ⟨37, true, (193761/500000)⟩, ⟨27, true, (298187/1000000)⟩, ⟨25, true, (387753/1000000)⟩, ⟨24, true, (383477/1000000)⟩, ⟨124, true, (712037/1000000)⟩, ⟨89, true, (377153/500000)⟩, ⟨35, true, (178397/250000)⟩, ⟨127, true, (92827/250000)⟩, ⟨579, true, (23399/200000)⟩, ⟨368, true, (163461/1000000)⟩, ⟨679, true, (19307/125000)⟩, ⟨179, true, (175279/1000000)⟩, ⟨279, false, (41781/125000)⟩, ⟨689, false, (119047/200000)⟩, ⟨568, false, (611403/1000000)⟩, ⟨369, false, (226973/500000)⟩, ⟨356, false, (586551/1000000)⟩, ⟨237, true, (235261/1000000)⟩, ⟨236, true, (127663/1000000)⟩, ⟨569, true, (37309/250000)⟩, ⟨567, true, (56869/500000)⟩, ⟨367, true, (95273/500000)⟩, ⟨135, false, (214521/250000)⟩, ⟨589, true, (128971/1000000)⟩, ⟨234, true, (167709/1000000)⟩, ⟨389, true, (363241/1000000)⟩, ⟨289, true, (557873/1000000)⟩, ⟨129, true, (349139/1000000)⟩, ⟨128, true, (417571/1000000)⟩, ⟨258, true, (520797/1000000)⟩, ⟨78, true, (76337/200000)⟩, ⟨14, true, (367089/1000000)⟩, ⟨138, true, (3846/15625)⟩, ⟨28, true, (154901/1000000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 53, 54, 56, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 75, 78, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 14, [57, 49, 29, 91, 61], ⟨38, true, (153341/1000000)⟩⟩, ⟨.polynomial 19, [90, 21, 89, 56, 52, 97, 75], ⟨169, true, (82151/500000)⟩⟩, ⟨.polynomial 128, [85, 31, 35, 96, 58, 10, 72], ⟨168, true, (156197/1000000)⟩⟩, ⟨.polynomial 23, [58, 93, 82, 29, 98, 19, 69], ⟨17, true, (181919/1000000)⟩⟩, ⟨.polynomial 107, [3, 92, 53, 101, 33, 46, 74], ⟨268, true, (173431/1000000)⟩⟩, ⟨.polynomial 28, [90, 93, 82, 47, 20, 94, 64], ⟨256, true, (66793/500000)⟩⟩, ⟨.polynomial 29, [21, 31, 12, 47, 29, 96, 77], ⟨279, true, (96247/500000)⟩⟩, ⟨.polynomial 129, [53, 43, 84, 48, 12, 97, 38], ⟨359, false, (642019/1000000)⟩⟩]
def state81 : List Endpoint := [⟨359, false, (642019/1000000)⟩, ⟨279, true, (96247/500000)⟩, ⟨256, true, (66793/500000)⟩, ⟨268, true, (173431/1000000)⟩, ⟨17, true, (181919/1000000)⟩, ⟨168, true, (156197/1000000)⟩, ⟨169, true, (82151/500000)⟩, ⟨38, true, (153341/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 108, [85, 15, 12, 98, 88, 39, 44], ⟨145, true, (38209/200000)⟩⟩, ⟨.polynomial 30, [105, 59, 101, 26, 30, 97, 81], ⟨468, true, (260047/1000000)⟩⟩, ⟨.polynomial 31, [103, 60, 64, 98, 102, 3, 82], ⟨678, true, (19923/100000)⟩⟩, ⟨.polynomial 89, [33, 13, 92, 35, 32, 95, 79], ⟨347, true, (175453/1000000)⟩⟩, ⟨.polynomial 114, [64, 94, 23, 53, 63, 14, 73], ⟨137, true, (227301/1000000)⟩⟩, ⟨.polynomial 120, [67, 56, 88, 22, 42, 57, 51], ⟨79, true, (129153/500000)⟩⟩, ⟨.polynomial 130, [41, 15, 109, 67, 39, 95, 82], ⟨247, true, (7879/50000)⟩⟩, ⟨.polynomial 117, [113, 25, 106, 23, 14, 103, 54], ⟨28, true, (159359/1000000)⟩⟩]
def state82 : List Endpoint := [⟨28, true, (159359/1000000)⟩, ⟨247, true, (7879/50000)⟩, ⟨79, true, (129153/500000)⟩, ⟨137, true, (227301/1000000)⟩, ⟨347, true, (175453/1000000)⟩, ⟨678, true, (19923/100000)⟩, ⟨468, true, (260047/1000000)⟩, ⟨145, true, (38209/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 36, [64, 14, 103, 104, 34, 28, 81], ⟨369, true, (230507/1000000)⟩⟩, ⟨.polynomial 92, [115, 18, 36, 71, 43, 19, 88], ⟨278, true, (14107/50000)⟩⟩, ⟨.polynomial 93, [40, 93, 99, 4, 39, 50, 86], ⟨479, true, (65849/500000)⟩⟩, ⟨.polynomial 118, [37, 94, 71, 101, 110, 54, 55], ⟨138, true, (10089/40000)⟩⟩, ⟨.polynomial 109, [29, 95, 64, 49, 113, 67, 57], ⟨57, true, (189777/1000000)⟩⟩, ⟨.polynomial 39, [118, 29, 109], ⟨29, true, (91843/250000)⟩⟩, ⟨.polynomial 40, [93, 1, 106], ⟨37, false, (147341/250000)⟩⟩, ⟨.polynomial 41, [26, 116, 68], ⟨37, true, (390061/1000000)⟩⟩]
def state83 : List Endpoint := [⟨37, true, (390061/1000000)⟩, ⟨37, false, (147341/250000)⟩, ⟨29, true, (91843/250000)⟩, ⟨57, true, (189777/1000000)⟩, ⟨138, true, (10089/40000)⟩, ⟨479, true, (65849/500000)⟩, ⟨278, true, (14107/50000)⟩, ⟨369, true, (230507/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨37, true, (390061/1000000)⟩, ⟨37, false, (147341/250000)⟩, ⟨29, true, (91843/250000)⟩, ⟨57, true, (189777/1000000)⟩, ⟨138, true, (10089/40000)⟩, ⟨479, true, (65849/500000)⟩, ⟨278, true, (14107/50000)⟩, ⟨369, true, (230507/1000000)⟩, ⟨28, true, (159359/1000000)⟩, ⟨247, true, (7879/50000)⟩, ⟨79, true, (129153/500000)⟩, ⟨137, true, (227301/1000000)⟩, ⟨347, true, (175453/1000000)⟩, ⟨678, true, (19923/100000)⟩, ⟨468, true, (260047/1000000)⟩, ⟨145, true, (38209/200000)⟩, ⟨359, false, (642019/1000000)⟩, ⟨279, true, (96247/500000)⟩, ⟨256, true, (66793/500000)⟩, ⟨268, true, (173431/1000000)⟩, ⟨17, true, (181919/1000000)⟩, ⟨168, true, (156197/1000000)⟩, ⟨169, true, (82151/500000)⟩, ⟨157, true, (35747/200000)⟩, ⟨578, true, (19739/125000)⟩, ⟨378, true, (182053/1000000)⟩, ⟨36, true, (21303/200000)⟩, ⟨149, true, (40187/250000)⟩, ⟨59, true, (127427/1000000)⟩, ⟨69, true, (45343/250000)⟩, ⟨56, true, (16317/100000)⟩, ⟨189, true, (361279/1000000)⟩, ⟨146, true, (64813/200000)⟩, ⟨456, true, (84457/250000)⟩, ⟨359, true, (60599/200000)⟩, ⟨123, true, (313663/1000000)⟩, ⟨235, true, (421261/1000000)⟩, ⟨124, true, (712037/1000000)⟩, ⟨89, true, (377153/500000)⟩, ⟨35, true, (178397/250000)⟩, ⟨579, true, (23399/200000)⟩, ⟨679, true, (19307/125000)⟩, ⟨356, false, (586551/1000000)⟩, ⟨237, true, (235261/1000000)⟩, ⟨567, true, (56869/500000)⟩, ⟨78, true, (76337/200000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 35, 37, 38, 39, 42, 43, 52, 53, 54, 56, 58, 64, 65, 68, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 43, [83, 20, 67], ⟨14, true, (367919/1000000)⟩⟩, ⟨.polynomial 44, [85, 81, 15], ⟨48, true, (446047/1000000)⟩⟩, ⟨.polynomial 121, [5, 47, 26], ⟨58, true, (364687/500000)⟩⟩, ⟨.polynomial 47, [84, 83, 16], ⟨78, true, (38523/100000)⟩⟩, ⟨.polynomial 95, [14, 59, 67], ⟨78, false, (516319/1000000)⟩⟩, ⟨.polynomial 95, [1, 60, 68], ⟨79, false, (77879/200000)⟩⟩, ⟨.polynomial 50, [15, 23, 11], ⟨249, true, (120443/250000)⟩⟩, ⟨.polynomial 122, [85, 13, 31], ⟨258, true, (133263/250000)⟩⟩]
def state84 : List Endpoint := [⟨258, true, (133263/250000)⟩, ⟨249, true, (120443/250000)⟩, ⟨79, false, (77879/200000)⟩, ⟨78, false, (516319/1000000)⟩, ⟨78, true, (38523/100000)⟩, ⟨58, true, (364687/500000)⟩, ⟨48, true, (446047/1000000)⟩, ⟨14, true, (367919/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 111, [85, 27, 29], ⟨128, true, (105657/250000)⟩⟩, ⟨.polynomial 51, [86, 85, 31], ⟨129, true, (175151/500000)⟩⟩, ⟨.polynomial 96, [16, 27, 73], ⟨289, true, (283817/500000)⟩⟩, ⟨.polynomial 52, [36, 81, 74], ⟨389, true, (368053/1000000)⟩⟩, ⟨.polynomial 55, [56, 36, 25], ⟨568, true, (2943/6250)⟩⟩, ⟨.polynomial 115, [26, 54, 76], ⟨689, true, (223343/500000)⟩⟩, ⟨.polynomial 58, [13, 71], ⟨15, true, (14217/100000)⟩⟩, ⟨.polynomial 112, [48, 57], ⟨345, true, (144129/1000000)⟩⟩]
def state85 : List Endpoint := [⟨345, true, (144129/1000000)⟩, ⟨15, true, (14217/100000)⟩, ⟨689, true, (223343/500000)⟩, ⟨568, true, (2943/6250)⟩, ⟨389, true, (368053/1000000)⟩, ⟨289, true, (283817/500000)⟩, ⟨129, true, (175151/500000)⟩, ⟨128, true, (105657/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 98, [4, 32], ⟨358, true, (34267/250000)⟩⟩, ⟨.polynomial 99, [51, 63], ⟨589, true, (4033/31250)⟩⟩, ⟨.polynomial 101, [33], ⟨134, false, (161791/200000)⟩⟩, ⟨.polynomial 113, [3], ⟨135, false, (855871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 96, 49, 105, 59, 56, 54], ⟨356, true, (415847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [81, 97, 50, 106, 21, 64, 91], ⟨367, true, (194107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 98, 51, 107, 25, 100, 62], ⟨567, true, (57127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 2, 53, 49, 21, 97, 92], ⟨468, true, (32667/125000)⟩⟩]
def state86 : List Endpoint := [⟨468, true, (32667/125000)⟩, ⟨567, true, (57127/500000)⟩, ⟨367, true, (194107/1000000)⟩, ⟨356, true, (415847/1000000)⟩, ⟨135, false, (855871/1000000)⟩, ⟨134, false, (161791/200000)⟩, ⟨589, true, (4033/31250)⟩, ⟨358, true, (34267/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 2, 105, 50, 9, 97, 47], ⟨156, true, (3356/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [26, 3, 106, 51, 53, 59, 65], ⟨569, true, (149781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [82, 13, 106, 56, 112, 62, 105], ⟨236, true, (64093/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [83, 51, 23, 30, 113, 63, 106], ⟨237, true, (238749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [84, 52, 24, 31, 87, 11], ⟨357, false, (1651/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [85, 53, 25, 32, 85], ⟨578, false, (146309/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [25, 43, 110, 111, 33, 27], ⟨56, true, (82779/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [26, 44, 111, 112, 41, 69], ⟨69, true, (22799/125000)⟩⟩]
def state87 : List Endpoint := [⟨69, true, (22799/125000)⟩, ⟨56, true, (82779/500000)⟩, ⟨578, false, (146309/500000)⟩, ⟨357, false, (1651/6250)⟩, ⟨237, true, (238749/1000000)⟩, ⟨236, true, (64093/500000)⟩, ⟨569, true, (149781/1000000)⟩, ⟨156, true, (3356/15625)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [27, 45, 112, 113, 91, 3, 15], ⟨356, false, (580851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [28, 46, 113, 114, 89, 3], ⟨568, false, (607777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [29, 47, 114, 115, 28, 97], ⟨679, false, (14523/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 8,9, true⟩, [90, 21, 3, 115, 90], ⟨689, false, (592233/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [91, 99, 46, 32, 38, 85], ⟨279, false, (529/1600)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [88, 61, 43, 115, 27, 102, 68], ⟨179, true, (177303/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [89, 62, 44, 116, 114, 12, 24], ⟨679, true, (38969/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [89, 61, 115, 116, 76, 32], ⟨246, true, (198677/1000000)⟩⟩]
def state88 : List Endpoint := [⟨246, true, (198677/1000000)⟩, ⟨679, true, (38969/250000)⟩, ⟨179, true, (177303/1000000)⟩, ⟨279, false, (529/1600)⟩, ⟨689, false, (592233/1000000)⟩, ⟨679, false, (14523/62500)⟩, ⟨568, false, (607777/1000000)⟩, ⟨356, false, (580851/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [90, 62, 116, 117, 119, 44, 28], ⟨368, true, (165273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [22, 108, 52, 53, 75, 109, 106], ⟨579, true, (117141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [90, 47, 112, 54, 77, 79, 32], ⟨127, true, (74459/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [91, 48, 113, 55, 16, 3, 119], ⟨267, true, (56251/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [92, 49, 114, 56, 115, 76, 66], ⟨167, true, (2777/20000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [11, 58, 69, 22, 73, 13, 83], ⟨79, true, (8111/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 59, 70, 23, 13, 29], ⟨357, false, (255489/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [11, 110, 8, 60, 80, 116, 115], ⟨457, true, (65723/500000)⟩⟩]
def state89 : List Endpoint := [⟨457, true, (65723/500000)⟩, ⟨357, false, (255489/1000000)⟩, ⟨79, true, (8111/31250)⟩, ⟨167, true, (2777/20000)⟩, ⟨267, true, (56251/500000)⟩, ⟨127, true, (74459/200000)⟩, ⟨579, true, (117141/1000000)⟩, ⟨368, true, (165273/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨457, true, (65723/500000)⟩, ⟨357, false, (255489/1000000)⟩, ⟨79, true, (8111/31250)⟩, ⟨167, true, (2777/20000)⟩, ⟨267, true, (56251/500000)⟩, ⟨127, true, (74459/200000)⟩, ⟨579, true, (117141/1000000)⟩, ⟨368, true, (165273/1000000)⟩, ⟨246, true, (198677/1000000)⟩, ⟨679, true, (38969/250000)⟩, ⟨179, true, (177303/1000000)⟩, ⟨279, false, (529/1600)⟩, ⟨689, false, (592233/1000000)⟩, ⟨679, false, (14523/62500)⟩, ⟨568, false, (607777/1000000)⟩, ⟨356, false, (580851/1000000)⟩, ⟨69, true, (22799/125000)⟩, ⟨56, true, (82779/500000)⟩, ⟨578, false, (146309/500000)⟩, ⟨237, true, (238749/1000000)⟩, ⟨236, true, (64093/500000)⟩, ⟨569, true, (149781/1000000)⟩, ⟨156, true, (3356/15625)⟩, ⟨468, true, (32667/125000)⟩, ⟨567, true, (57127/500000)⟩, ⟨367, true, (194107/1000000)⟩, ⟨356, true, (415847/1000000)⟩, ⟨135, false, (855871/1000000)⟩, ⟨589, true, (4033/31250)⟩, ⟨15, true, (14217/100000)⟩, ⟨389, true, (368053/1000000)⟩, ⟨289, true, (283817/500000)⟩, ⟨129, true, (175151/500000)⟩, ⟨128, true, (105657/250000)⟩, ⟨258, true, (133263/250000)⟩, ⟨249, true, (120443/250000)⟩, ⟨79, false, (77879/200000)⟩, ⟨78, true, (38523/100000)⟩, ⟨14, true, (367919/1000000)⟩, ⟨57, true, (189777/1000000)⟩, ⟨138, true, (10089/40000)⟩, ⟨479, true, (65849/500000)⟩, ⟨369, true, (230507/1000000)⟩, ⟨28, true, (159359/1000000)⟩, ⟨247, true, (7879/50000)⟩, ⟨145, true, (38209/200000)⟩, ⟨256, true, (66793/500000)⟩, ⟨578, true, (19739/125000)⟩, ⟨36, true, (21303/200000)⟩, ⟨149, true, (40187/250000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨125, false, (817875186827/1000000000000)⟩, ⟨124, false, (859717/1000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨39, false, (665801953/800000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (561024127407/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 36, 37, 38, 39, 40, 41, 42, 44, 47, 51, 52, 53, 55, 56, 57, 63, 66, 72, 74, 75, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 62, [85, 24], ⟨35, true, (89263/125000)⟩⟩, ⟨.polynomial 64, [86, 10], ⟨89, true, (377863/500000)⟩⟩, ⟨.polynomial 65, [6, 72], ⟨124, true, (22261/31250)⟩⟩, ⟨.polynomial 124, [92, 91, 11], ⟨24, true, (384677/1000000)⟩⟩, ⟨.polynomial 66, [93, 21, 50], ⟨25, true, (24509/62500)⟩⟩, ⟨.polynomial 67, [94, 90, 9], ⟨27, true, (149251/500000)⟩⟩, ⟨.polynomial 68, [54, 91, 31], ⟨37, true, (196811/500000)⟩⟩, ⟨.polynomial 69, [55, 23, 49], ⟨39, true, (259707/500000)⟩⟩]
def state90 : List Endpoint := [⟨39, true, (259707/500000)⟩, ⟨37, true, (196811/500000)⟩, ⟨27, true, (149251/500000)⟩, ⟨25, true, (24509/62500)⟩, ⟨24, true, (384677/1000000)⟩, ⟨124, true, (22261/31250)⟩, ⟨89, true, (377863/500000)⟩, ⟨35, true, (89263/125000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 70, [95, 47, 8], ⟨45, true, (414223/1000000)⟩⟩, ⟨.polynomial 72, [97, 93, 32], ⟨48, true, (55917/125000)⟩⟩, ⟨.polynomial 73, [97, 12, 51], ⟨49, true, (1937/4000)⟩⟩, ⟨.polynomial 125, [50, 48, 58], ⟨58, true, (732919/1000000)⟩⟩, ⟨.polynomial 75, [71, 14, 79], ⟨78, false, (515073/1000000)⟩⟩, ⟨.polynomial 76, [32, 95, 89], ⟨235, true, (424749/1000000)⟩⟩, ⟨.polynomial 77, [34, 95, 89], ⟨123, true, (157093/500000)⟩⟩, ⟨.polynomial 79, [61, 96, 37], ⟨125, true, (44137/100000)⟩⟩]
def state91 : List Endpoint := [⟨125, true, (44137/100000)⟩, ⟨123, true, (157093/500000)⟩, ⟨235, true, (424749/1000000)⟩, ⟨78, false, (515073/1000000)⟩, ⟨58, true, (732919/1000000)⟩, ⟨49, true, (1937/4000)⟩, ⟨48, true, (55917/125000)⟩, ⟨45, true, (414223/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 81, [92, 90, 22], ⟨359, true, (303141/1000000)⟩⟩, ⟨.polynomial 83, [17, 87, 41], ⟨456, true, (3387/10000)⟩⟩, ⟨.polynomial 84, [89, 88, 21], ⟨146, true, (6497/20000)⟩⟩, ⟨.polynomial 85, [87, 29, 86], ⟨189, true, (363303/1000000)⟩⟩, ⟨.polynomial 86, [59, 104, 8, 105, 7], ⟨56, true, (166599/1000000)⟩⟩, ⟨.polynomial 87, [106, 19, 105, 23, 8], ⟨69, true, (36663/200000)⟩⟩, ⟨.polynomial 9, [21, 91, 51, 5, 49], ⟨59, true, (2559/20000)⟩⟩, ⟨.polynomial 126, [8, 72, 55, 102, 80], ⟨139, true, (287341/1000000)⟩⟩]
def state92 : List Endpoint := [⟨139, true, (287341/1000000)⟩, ⟨59, true, (2559/20000)⟩, ⟨69, true, (36663/200000)⟩, ⟨56, true, (166599/1000000)⟩, ⟨189, true, (363303/1000000)⟩, ⟨146, true, (6497/20000)⟩, ⟨456, true, (3387/10000)⟩, ⟨359, true, (303141/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 13, [21, 93, 56, 69, 80], ⟨149, true, (162827/1000000)⟩⟩, ⟨.polynomial 119, [4, 32, 109, 51, 39], ⟨36, true, (54467/500000)⟩⟩, ⟨.polynomial 105, [19, 93, 63, 100, 62], ⟨378, true, (93007/500000)⟩⟩, ⟨.polynomial 106, [66, 94, 64, 33, 63], ⟨578, true, (40303/250000)⟩⟩, ⟨.polynomial 106, [64, 46, 67, 95, 65], ⟨579, false, (249967/1000000)⟩⟩, ⟨.polynomial 131, [48, 39, 34, 103, 40], ⟨137, true, (116377/500000)⟩⟩, ⟨.polynomial 127, [112, 40, 35, 36, 41], ⟨157, true, (181777/1000000)⟩⟩, ⟨.polynomial 14, [74, 61, 29, 114, 84], ⟨38, true, (31279/200000)⟩⟩]
def state93 : List Endpoint := [⟨38, true, (31279/200000)⟩, ⟨157, true, (181777/1000000)⟩, ⟨137, true, (116377/500000)⟩, ⟨579, false, (249967/1000000)⟩, ⟨578, true, (40303/250000)⟩, ⟨378, true, (93007/500000)⟩, ⟨36, true, (54467/500000)⟩, ⟨149, true, (162827/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 19, [113, 21, 112, 70, 64, 120, 98], ⟨169, true, (20653/125000)⟩⟩, ⟨.polynomial 128, [108, 31, 40, 119, 73, 11, 95], ⟨168, true, (19809/125000)⟩⟩, ⟨.polynomial 23, [72, 116, 105, 29, 121, 18, 92], ⟨17, true, (91441/500000)⟩⟩, ⟨.polynomial 107, [3, 115, 65, 124, 33, 55, 97], ⟨268, true, (175003/1000000)⟩⟩, ⟨.polynomial 28, [113, 116, 105, 56, 19, 117, 87], ⟨256, true, (33419/250000)⟩⟩, ⟨.polynomial 29, [20, 31, 14, 56, 29, 119, 100], ⟨279, true, (194167/1000000)⟩⟩, ⟨.polynomial 129, [65, 49, 107, 57, 14, 120, 43], ⟨359, false, (314329/500000)⟩⟩, ⟨.polynomial 108, [108, 83, 14, 121, 111, 44, 50], ⟨145, true, (97423/500000)⟩⟩]
def state94 : List Endpoint := [⟨145, true, (97423/500000)⟩, ⟨359, false, (314329/500000)⟩, ⟨279, true, (194167/1000000)⟩, ⟨256, true, (33419/250000)⟩, ⟨268, true, (175003/1000000)⟩, ⟨17, true, (91441/500000)⟩, ⟨168, true, (19809/125000)⟩, ⟨169, true, (20653/125000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨145, true, (97423/500000)⟩, ⟨359, false, (314329/500000)⟩, ⟨279, true, (194167/1000000)⟩, ⟨256, true, (33419/250000)⟩, ⟨268, true, (175003/1000000)⟩, ⟨17, true, (91441/500000)⟩, ⟨168, true, (19809/125000)⟩, ⟨169, true, (20653/125000)⟩, ⟨157, true, (181777/1000000)⟩, ⟨137, true, (116377/500000)⟩, ⟨579, false, (249967/1000000)⟩, ⟨578, true, (40303/250000)⟩, ⟨378, true, (93007/500000)⟩, ⟨36, true, (54467/500000)⟩, ⟨59, true, (2559/20000)⟩, ⟨69, true, (36663/200000)⟩, ⟨56, true, (166599/1000000)⟩, ⟨189, true, (363303/1000000)⟩, ⟨146, true, (6497/20000)⟩, ⟨456, true, (3387/10000)⟩, ⟨359, true, (303141/1000000)⟩, ⟨123, true, (157093/500000)⟩, ⟨235, true, (424749/1000000)⟩, ⟨48, true, (55917/125000)⟩, ⟨45, true, (414223/1000000)⟩, ⟨37, true, (196811/500000)⟩, ⟨27, true, (149251/500000)⟩, ⟨25, true, (24509/62500)⟩, ⟨24, true, (384677/1000000)⟩, ⟨124, true, (22261/31250)⟩, ⟨89, true, (377863/500000)⟩, ⟨35, true, (89263/125000)⟩, ⟨357, false, (255489/1000000)⟩, ⟨579, true, (117141/1000000)⟩, ⟨679, true, (38969/250000)⟩, ⟨179, true, (177303/1000000)⟩, ⟨279, false, (529/1600)⟩, ⟨689, false, (592233/1000000)⟩, ⟨679, false, (14523/62500)⟩, ⟨568, false, (607777/1000000)⟩, ⟨356, false, (580851/1000000)⟩, ⟨237, true, (238749/1000000)⟩, ⟨569, true, (149781/1000000)⟩, ⟨567, true, (57127/500000)⟩, ⟨367, true, (194107/1000000)⟩, ⟨589, true, (4033/31250)⟩, ⟨289, true, (283817/500000)⟩, ⟨128, true, (105657/250000)⟩, ⟨258, true, (133263/250000)⟩, ⟨249, true, (120443/250000)⟩, ⟨78, true, (38523/100000)⟩, ⟨389, false, (146817209141/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 46, 49, 50, 51, 52, 53, 54, 55, 59, 61, 64, 65, 68, 71, 73, 74, 75, 77, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 30, [84, 46, 81, 49, 23, 77, 62], ⟨468, true, (263413/1000000)⟩⟩, ⟨.polynomial 31, [83, 47, 51, 78, 82, 3, 63], ⟨678, true, (201867/1000000)⟩⟩, ⟨.polynomial 89, [26, 14, 73, 27, 25, 76, 61], ⟨347, true, (44737/250000)⟩⟩, ⟨.polynomial 120, [53, 45, 68, 19, 33, 46, 42], ⟨79, true, (52499/200000)⟩⟩, ⟨.polynomial 130, [32, 15, 87, 52, 30, 75, 63], ⟨247, true, (160609/1000000)⟩⟩, ⟨.polynomial 91, [91, 47, 27, 20, 36, 82, 68], ⟨369, true, (232507/1000000)⟩⟩, ⟨.polynomial 92, [92, 17, 28, 56, 33, 18, 67], ⟨278, true, (288443/1000000)⟩⟩, ⟨.polynomial 93, [31, 72, 78, 3, 30, 40, 66], ⟨479, true, (132933/1000000)⟩⟩]
def state95 : List Endpoint := [⟨479, true, (132933/1000000)⟩, ⟨278, true, (288443/1000000)⟩, ⟨369, true, (232507/1000000)⟩, ⟨247, true, (160609/1000000)⟩, ⟨79, true, (52499/200000)⟩, ⟨347, true, (44737/250000)⟩, ⟨678, true, (201867/1000000)⟩, ⟨468, true, (263413/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 118, [29, 73, 55, 80, 88, 43, 44], ⟨138, true, (257127/1000000)⟩⟩, ⟨.polynomial 109, [25, 74, 52, 39, 91, 54, 46], ⟨57, true, (96111/500000)⟩⟩, ⟨.polynomial 39, [95, 25, 87], ⟨29, true, (73863/200000)⟩⟩, ⟨.polynomial 40, [72, 1, 85], ⟨37, false, (586919/1000000)⟩⟩, ⟨.polynomial 41, [25, 94, 56], ⟨37, true, (396041/1000000)⟩⟩, ⟨.polynomial 43, [96, 18, 82], ⟨14, true, (184441/500000)⟩⟩, ⟨.polynomial 44, [98, 95, 13], ⟨48, true, (449413/1000000)⟩⟩, ⟨.polynomial 45, [98, 11, 7], ⟨49, true, (122107/250000)⟩⟩]
def state96 : List Endpoint := [⟨49, true, (122107/250000)⟩, ⟨48, true, (449413/1000000)⟩, ⟨14, true, (184441/500000)⟩, ⟨37, true, (396041/1000000)⟩, ⟨37, false, (586919/1000000)⟩, ⟨29, true, (73863/200000)⟩, ⟨57, true, (96111/500000)⟩, ⟨138, true, (257127/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 121, [6, 66, 27], ⟨58, true, (92333/125000)⟩⟩, ⟨.polynomial 47, [99, 98, 15], ⟨78, true, (387867/1000000)⟩⟩, ⟨.polynomial 95, [14, 76, 83], ⟨78, false, (51213/100000)⟩⟩, ⟨.polynomial 95, [1, 77, 84], ⟨79, false, (193379/500000)⟩⟩, ⟨.polynomial 50, [15, 22, 12], ⟨249, true, (487709/1000000)⟩⟩, ⟨.polynomial 122, [100, 14, 32], ⟨258, true, (108531/200000)⟩⟩, ⟨.polynomial 111, [100, 26, 28], ⟨128, true, (17059/40000)⟩⟩, ⟨.polynomial 51, [101, 100, 30], ⟨129, true, (43903/125000)⟩⟩]
def state97 : List Endpoint := [⟨129, true, (43903/125000)⟩, ⟨128, true, (17059/40000)⟩, ⟨258, true, (108531/200000)⟩, ⟨249, true, (487709/1000000)⟩, ⟨79, false, (193379/500000)⟩, ⟨78, false, (51213/100000)⟩, ⟨78, true, (387867/1000000)⟩, ⟨58, true, (92333/125000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 96, [17, 26, 89], ⟨289, true, (57561/100000)⟩⟩, ⟨.polynomial 52, [37, 97, 90], ⟨389, true, (186007/500000)⟩⟩, ⟨.polynomial 55, [69, 37, 24], ⟨568, true, (477333/1000000)⟩⟩, ⟨.polynomial 115, [25, 61, 92], ⟨689, true, (450743/1000000)⟩⟩, ⟨.polynomial 58, [14, 88], ⟨15, true, (71271/500000)⟩⟩, ⟨.polynomial 132, [67, 39], ⟨569, false, (307507/1000000)⟩⟩, ⟨.polynomial 112, [49, 70], ⟨345, true, (36597/250000)⟩⟩, ⟨.polynomial 98, [5, 32], ⟨358, true, (71701/500000)⟩⟩]
def state98 : List Endpoint := [⟨358, true, (71701/500000)⟩, ⟨345, true, (36597/250000)⟩, ⟨569, false, (307507/1000000)⟩, ⟨15, true, (71271/500000)⟩, ⟨689, true, (450743/1000000)⟩, ⟨568, true, (477333/1000000)⟩, ⟨389, true, (186007/500000)⟩, ⟨289, true, (57561/100000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 99, [52, 83], ⟨589, true, (64559/500000)⟩⟩, ⟨.polynomial 101, [33], ⟨134, false, (402577/500000)⟩⟩, ⟨.polynomial 113, [3], ⟨135, false, (213403/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [97, 112, 50, 120, 66, 57, 55], ⟨356, true, (104413/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [98, 113, 51, 121, 23, 77, 108], ⟨367, true, (49223/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [99, 114, 52, 122, 27, 116, 70], ⟨567, true, (11471/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [99, 2, 54, 51, 23, 114, 109], ⟨468, true, (263679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [27, 2, 121, 52, 10, 114, 47], ⟨156, true, (43209/200000)⟩⟩]
def state99 : List Endpoint := [⟨156, true, (43209/200000)⟩, ⟨468, true, (263679/1000000)⟩, ⟨567, true, (11471/100000)⟩, ⟨367, true, (49223/250000)⟩, ⟨356, true, (104413/250000)⟩, ⟨135, false, (213403/250000)⟩, ⟨134, false, (402577/500000)⟩, ⟨589, true, (64559/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨156, true, (43209/200000)⟩, ⟨468, true, (263679/1000000)⟩, ⟨567, true, (11471/100000)⟩, ⟨367, true, (49223/250000)⟩, ⟨356, true, (104413/250000)⟩, ⟨135, false, (213403/250000)⟩, ⟨134, false, (402577/500000)⟩, ⟨589, true, (64559/500000)⟩, ⟨358, true, (71701/500000)⟩, ⟨569, false, (307507/1000000)⟩, ⟨15, true, (71271/500000)⟩, ⟨689, true, (450743/1000000)⟩, ⟨568, true, (477333/1000000)⟩, ⟨389, true, (186007/500000)⟩, ⟨289, true, (57561/100000)⟩, ⟨129, true, (43903/125000)⟩, ⟨128, true, (17059/40000)⟩, ⟨258, true, (108531/200000)⟩, ⟨249, true, (487709/1000000)⟩, ⟨79, false, (193379/500000)⟩, ⟨78, false, (51213/100000)⟩, ⟨78, true, (387867/1000000)⟩, ⟨58, true, (92333/125000)⟩, ⟨49, true, (122107/250000)⟩, ⟨14, true, (184441/500000)⟩, ⟨37, false, (586919/1000000)⟩, ⟨29, true, (73863/200000)⟩, ⟨57, true, (96111/500000)⟩, ⟨138, true, (257127/1000000)⟩, ⟨479, true, (132933/1000000)⟩, ⟨278, true, (288443/1000000)⟩, ⟨369, true, (232507/1000000)⟩, ⟨247, true, (160609/1000000)⟩, ⟨79, true, (52499/200000)⟩, ⟨347, true, (44737/250000)⟩, ⟨678, true, (201867/1000000)⟩, ⟨256, true, (33419/250000)⟩, ⟨169, true, (20653/125000)⟩, ⟨137, true, (116377/500000)⟩, ⟨578, true, (40303/250000)⟩, ⟨36, true, (54467/500000)⟩, ⟨59, true, (2559/20000)⟩, ⟨56, true, (166599/1000000)⟩, ⟨189, true, (363303/1000000)⟩, ⟨146, true, (6497/20000)⟩, ⟨456, true, (3387/10000)⟩, ⟨359, true, (303141/1000000)⟩, ⟨123, true, (157093/500000)⟩, ⟨235, true, (424749/1000000)⟩, ⟨124, true, (22261/31250)⟩, ⟨89, true, (377863/500000)⟩, ⟨357, false, (255489/1000000)⟩, ⟨579, true, (117141/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 43, 47, 49, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 69, 70, 72, 73, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [25, 3, 83, 40, 41, 46, 52], ⟨569, true, (150239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 13, 83, 43, 88, 49, 82], ⟨236, true, (128559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [62, 41, 23, 29, 89, 50, 83], ⟨237, true, (120653/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [63, 42, 24, 30, 63], ⟨578, false, (17971/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [24, 39, 86, 87, 31, 26], ⟨56, true, (169043/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [25, 40, 87, 88, 38, 55], ⟨69, true, (184903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [26, 41, 88, 89, 68, 57, 14], ⟨356, false, (8996/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [27, 42, 89, 90, 67, 3], ⟨568, false, (604729/1000000)⟩⟩]
def state100 : List Endpoint := [⟨568, false, (604729/1000000)⟩, ⟨356, false, (8996/15625)⟩, ⟨69, true, (184903/1000000)⟩, ⟨56, true, (169043/1000000)⟩, ⟨578, false, (17971/62500)⟩, ⟨237, true, (120653/500000)⟩, ⟨236, true, (128559/1000000)⟩, ⟨569, true, (150239/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [28, 43, 90, 91, 27, 74], ⟨679, false, (57351/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 8,9, true⟩, [68, 20, 3, 91, 68], ⟨689, false, (294861/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [69, 76, 43, 31, 36, 65], ⟨279, false, (327911/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [68, 50, 41, 91, 26, 79, 54], ⟨179, true, (178827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [69, 51, 42, 92, 90, 11, 23], ⟨679, true, (156991/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [69, 50, 91, 92, 62, 31], ⟨246, true, (199717/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [70, 51, 92, 93, 95, 42, 27], ⟨368, true, (41687/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 85, 53, 49, 61, 86, 83], ⟨579, true, (14659/125000)⟩⟩]
def state101 : List Endpoint := [⟨579, true, (14659/125000)⟩, ⟨368, true, (41687/250000)⟩, ⟨246, true, (199717/1000000)⟩, ⟨679, true, (156991/1000000)⟩, ⟨179, true, (178827/1000000)⟩, ⟨279, false, (327911/1000000)⟩, ⟨689, false, (294861/500000)⟩, ⟨679, false, (57351/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [70, 45, 89, 50, 63, 65, 31], ⟨127, true, (18653/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [71, 46, 90, 51, 15, 3, 95], ⟨267, true, (56379/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 47, 91, 52, 92, 62, 55], ⟨167, true, (139507/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [9, 85, 6, 54, 64, 91, 90], ⟨457, true, (131747/1000000)⟩⟩, ⟨.polynomial 62, [103, 22], ⟨35, true, (2233/3125)⟩⟩, ⟨.polynomial 64, [104, 8], ⟨89, true, (756841/1000000)⟩⟩, ⟨.polynomial 65, [4, 91], ⟨124, true, (22269/31250)⟩⟩, ⟨.polynomial 124, [109, 108, 9], ⟨24, true, (385717/1000000)⟩⟩]
def state102 : List Endpoint := [⟨24, true, (385717/1000000)⟩, ⟨124, true, (22269/31250)⟩, ⟨89, true, (756841/1000000)⟩, ⟨35, true, (2233/3125)⟩, ⟨457, true, (131747/1000000)⟩, ⟨167, true, (139507/1000000)⟩, ⟨267, true, (56379/500000)⟩, ⟨127, true, (18653/50000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 66, [110, 19, 60], ⟨25, true, (395719/1000000)⟩⟩, ⟨.polynomial 67, [111, 108, 7], ⟨27, true, (149379/500000)⟩⟩, ⟨.polynomial 68, [66, 109, 29], ⟨37, true, (199413/500000)⟩⟩, ⟨.polynomial 69, [67, 21, 58], ⟨39, true, (65793/125000)⟩⟩, ⟨.polynomial 70, [112, 55, 8], ⟨45, true, (416969/1000000)⟩⟩, ⟨.polynomial 72, [114, 111, 30], ⟨48, true, (449679/1000000)⟩⟩, ⟨.polynomial 125, [57, 51, 69], ⟨58, true, (741301/1000000)⟩⟩, ⟨.polynomial 76, [28, 111, 106], ⟨235, true, (213653/500000)⟩⟩]
def state103 : List Endpoint := [⟨235, true, (213653/500000)⟩, ⟨58, true, (741301/1000000)⟩, ⟨48, true, (449679/1000000)⟩, ⟨45, true, (416969/1000000)⟩, ⟨39, true, (65793/125000)⟩, ⟨37, true, (199413/500000)⟩, ⟨27, true, (149379/500000)⟩, ⟨25, true, (395719/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨235, true, (213653/500000)⟩, ⟨58, true, (741301/1000000)⟩, ⟨48, true, (449679/1000000)⟩, ⟨45, true, (416969/1000000)⟩, ⟨39, true, (65793/125000)⟩, ⟨37, true, (199413/500000)⟩, ⟨27, true, (149379/500000)⟩, ⟨25, true, (395719/1000000)⟩, ⟨24, true, (385717/1000000)⟩, ⟨124, true, (22269/31250)⟩, ⟨89, true, (756841/1000000)⟩, ⟨35, true, (2233/3125)⟩, ⟨457, true, (131747/1000000)⟩, ⟨167, true, (139507/1000000)⟩, ⟨127, true, (18653/50000)⟩, ⟨579, true, (14659/125000)⟩, ⟨368, true, (41687/250000)⟩, ⟨679, true, (156991/1000000)⟩, ⟨179, true, (178827/1000000)⟩, ⟨279, false, (327911/1000000)⟩, ⟨689, false, (294861/500000)⟩, ⟨679, false, (57351/250000)⟩, ⟨568, false, (604729/1000000)⟩, ⟨356, false, (8996/15625)⟩, ⟨578, false, (17971/62500)⟩, ⟨237, true, (120653/500000)⟩, ⟨236, true, (128559/1000000)⟩, ⟨569, true, (150239/1000000)⟩, ⟨156, true, (43209/200000)⟩, ⟨567, true, (11471/100000)⟩, ⟨367, true, (49223/250000)⟩, ⟨356, true, (104413/250000)⟩, ⟨135, false, (213403/250000)⟩, ⟨589, true, (64559/500000)⟩, ⟨569, false, (307507/1000000)⟩, ⟨15, true, (71271/500000)⟩, ⟨289, true, (57561/100000)⟩, ⟨129, true, (43903/125000)⟩, ⟨128, true, (17059/40000)⟩, ⟨258, true, (108531/200000)⟩, ⟨249, true, (487709/1000000)⟩, ⟨79, false, (193379/500000)⟩, ⟨78, false, (51213/100000)⟩, ⟨78, true, (387867/1000000)⟩, ⟨49, true, (122107/250000)⟩, ⟨14, true, (184441/500000)⟩, ⟨57, true, (96111/500000)⟩, ⟨479, true, (132933/1000000)⟩, ⟨247, true, (160609/1000000)⟩, ⟨79, true, (52499/200000)⟩, ⟨256, true, (33419/250000)⟩, ⟨169, true, (20653/125000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨245, false, (122191521163/200000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (112093/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 41, 42, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 59, 61, 64, 65, 68, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 77, [26, 78, 73], ⟨123, true, (314559/1000000)⟩⟩, ⟨.polynomial 79, [51, 79, 29], ⟨125, true, (442721/1000000)⟩⟩, ⟨.polynomial 81, [76, 74, 17], ⟨359, true, (37909/125000)⟩⟩, ⟨.polynomial 83, [15, 71, 32], ⟨456, true, (339457/1000000)⟩⟩, ⟨.polynomial 84, [73, 72, 17], ⟨146, true, (325507/1000000)⟩⟩, ⟨.polynomial 103, [73, 52, 22], ⟨469, true, (95731/250000)⟩⟩, ⟨.polynomial 85, [72, 24, 71], ⟨189, true, (364827/1000000)⟩⟩, ⟨.polynomial 86, [53, 88, 8, 89, 49], ⟨56, true, (84761/500000)⟩⟩]
def state104 : List Endpoint := [⟨56, true, (84761/500000)⟩, ⟨189, true, (364827/1000000)⟩, ⟨469, true, (95731/250000)⟩, ⟨146, true, (325507/1000000)⟩, ⟨456, true, (339457/1000000)⟩, ⟨359, true, (37909/125000)⟩, ⟨125, true, (442721/1000000)⟩, ⟨123, true, (314559/1000000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 87, [90, 18, 89, 57, 50], ⟨69, true, (37021/200000)⟩⟩, ⟨.polynomial 9, [20, 76, 44, 6, 41], ⟨59, true, (32123/250000)⟩⟩, ⟨.polynomial 119, [2, 26, 91, 41, 32], ⟨36, true, (110973/1000000)⟩⟩, ⟨.polynomial 105, [16, 76, 54, 83, 52], ⟨378, true, (11823/62500)⟩⟩, ⟨.polynomial 106, [58, 77, 55, 27, 53], ⟨578, true, (16383/100000)⟩⟩, ⟨.polynomial 106, [54, 37, 59, 78, 56], ⟨579, false, (77/320)⟩⟩, ⟨.polynomial 131, [39, 32, 28, 86, 33], ⟨137, true, (237401/1000000)⟩⟩, ⟨.polynomial 133, [85, 66, 9, 82, 49], ⟨149, true, (165777/1000000)⟩⟩]
def state105 : List Endpoint := [⟨149, true, (165777/1000000)⟩, ⟨137, true, (237401/1000000)⟩, ⟨579, false, (77/320)⟩, ⟨578, true, (16383/100000)⟩, ⟨378, true, (11823/62500)⟩, ⟨36, true, (110973/1000000)⟩, ⟨59, true, (32123/250000)⟩, ⟨69, true, (37021/200000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 19, [94, 60, 93, 61, 53, 100, 80], ⟨169, true, (166057/1000000)⟩⟩, ⟨.polynomial 23, [62, 96, 86, 24, 100, 15, 74], ⟨17, true, (91889/500000)⟩⟩, ⟨.polynomial 28, [93, 95, 85, 44, 15, 96, 70], ⟨256, true, (8359/62500)⟩⟩, ⟨.polynomial 29, [16, 25, 9, 44, 23, 98, 80], ⟨279, true, (39113/200000)⟩⟩, ⟨.polynomial 108, [87, 68, 4, 99, 90, 34, 39], ⟨145, true, (49593/250000)⟩⟩, ⟨.polynomial 30, [105, 57, 102, 61, 23, 98, 83], ⟨468, true, (266273/1000000)⟩⟩, ⟨.polynomial 31, [104, 58, 65, 99, 103, 2, 84], ⟨678, true, (10199/50000)⟩⟩, ⟨.polynomial 89, [26, 11, 94, 28, 25, 97, 82], ⟨347, true, (90931/500000)⟩⟩]
def state106 : List Endpoint := [⟨347, true, (90931/500000)⟩, ⟨678, true, (10199/50000)⟩, ⟨468, true, (266273/1000000)⟩, ⟨145, true, (49593/250000)⟩, ⟨279, true, (39113/200000)⟩, ⟨256, true, (8359/62500)⟩, ⟨17, true, (91889/500000)⟩, ⟨169, true, (166057/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨347, true, (90931/500000)⟩, ⟨678, true, (10199/50000)⟩, ⟨468, true, (266273/1000000)⟩, ⟨145, true, (49593/250000)⟩, ⟨279, true, (39113/200000)⟩, ⟨256, true, (8359/62500)⟩, ⟨17, true, (91889/500000)⟩, ⟨169, true, (166057/1000000)⟩, ⟨137, true, (237401/1000000)⟩, ⟨579, false, (77/320)⟩, ⟨578, true, (16383/100000)⟩, ⟨378, true, (11823/62500)⟩, ⟨36, true, (110973/1000000)⟩, ⟨59, true, (32123/250000)⟩, ⟨69, true, (37021/200000)⟩, ⟨56, true, (84761/500000)⟩, ⟨189, true, (364827/1000000)⟩, ⟨146, true, (325507/1000000)⟩, ⟨456, true, (339457/1000000)⟩, ⟨359, true, (37909/125000)⟩, ⟨123, true, (314559/1000000)⟩, ⟨235, true, (213653/500000)⟩, ⟨48, true, (449679/1000000)⟩, ⟨45, true, (416969/1000000)⟩, ⟨27, true, (149379/500000)⟩, ⟨25, true, (395719/1000000)⟩, ⟨24, true, (385717/1000000)⟩, ⟨124, true, (22269/31250)⟩, ⟨89, true, (756841/1000000)⟩, ⟨35, true, (2233/3125)⟩, ⟨579, true, (14659/125000)⟩, ⟨679, true, (156991/1000000)⟩, ⟨179, true, (178827/1000000)⟩, ⟨279, false, (327911/1000000)⟩, ⟨689, false, (294861/500000)⟩, ⟨679, false, (57351/250000)⟩, ⟨568, false, (604729/1000000)⟩, ⟨356, false, (8996/15625)⟩, ⟨237, true, (120653/500000)⟩, ⟨569, true, (150239/1000000)⟩, ⟨567, true, (11471/100000)⟩, ⟨367, true, (49223/250000)⟩, ⟨589, true, (64559/500000)⟩, ⟨128, true, (17059/40000)⟩, ⟨258, true, (108531/200000)⟩, ⟨78, true, (387867/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨25, false, (136085124449/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 30, 31, 32, 33, 34, 35, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 57, 62, 63, 67, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 120, [45, 39, 57, 15, 28, 40, 36], ⟨79, true, (66499/250000)⟩⟩, ⟨.polynomial 130, [27, 11, 74, 45, 25, 63, 52], ⟨247, true, (163023/1000000)⟩⟩, ⟨.polynomial 91, [78, 41, 23, 16, 31, 69, 57], ⟨369, true, (46889/200000)⟩⟩, ⟨.polynomial 92, [79, 13, 24, 48, 28, 14, 56], ⟨278, true, (293337/1000000)⟩⟩, ⟨.polynomial 93, [27, 61, 66, 3, 26, 34, 55], ⟨479, true, (133987/1000000)⟩⟩, ⟨.polynomial 118, [25, 62, 48, 68, 75, 37, 38], ⟨138, true, (52177/200000)⟩⟩, ⟨.polynomial 109, [21, 63, 46, 34, 78, 48, 40], ⟨57, true, (194313/1000000)⟩⟩, ⟨.polynomial 39, [82, 21, 74], ⟨29, true, (74221/200000)⟩⟩]
def state107 : List Endpoint := [⟨29, true, (74221/200000)⟩, ⟨57, true, (194313/1000000)⟩, ⟨138, true, (52177/200000)⟩, ⟨479, true, (133987/1000000)⟩, ⟨278, true, (293337/1000000)⟩, ⟨369, true, (46889/200000)⟩, ⟨247, true, (163023/1000000)⟩, ⟨79, true, (66499/250000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 40, [61, 1, 73], ⟨37, false, (146207/250000)⟩⟩, ⟨.polynomial 41, [21, 81, 50], ⟨37, true, (80173/200000)⟩⟩, ⟨.polynomial 43, [83, 16, 70], ⟨14, true, (184889/500000)⟩⟩, ⟨.polynomial 44, [85, 82, 13], ⟨48, true, (452273/1000000)⟩⟩, ⟨.polynomial 45, [85, 11, 7], ⟨49, true, (492983/1000000)⟩⟩, ⟨.polynomial 121, [6, 58, 23], ⟨58, true, (74601/100000)⟩⟩, ⟨.polynomial 47, [86, 85, 15], ⟨78, true, (19499/50000)⟩⟩, ⟨.polynomial 95, [14, 65, 72], ⟨78, false, (508629/1000000)⟩⟩]
def state108 : List Endpoint := [⟨78, false, (508629/1000000)⟩, ⟨78, true, (19499/50000)⟩, ⟨58, true, (74601/100000)⟩, ⟨49, true, (492983/1000000)⟩, ⟨48, true, (452273/1000000)⟩, ⟨14, true, (184889/500000)⟩, ⟨37, true, (80173/200000)⟩, ⟨37, false, (146207/250000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 95, [1, 66, 73], ⟨79, false, (76929/200000)⟩⟩, ⟨.polynomial 50, [15, 21, 12], ⟨249, true, (19703/40000)⟩⟩, ⟨.polynomial 51, [86, 85, 25], ⟨129, true, (352057/1000000)⟩⟩, ⟨.polynomial 96, [15, 23, 76], ⟨289, true, (290951/500000)⟩⟩, ⟨.polynomial 52, [31, 83, 77], ⟨389, true, (5862/15625)⟩⟩, ⟨.polynomial 55, [61, 31, 22], ⟨568, true, (12063/25000)⟩⟩, ⟨.polynomial 115, [23, 53, 79], ⟨689, true, (453971/1000000)⟩⟩, ⟨.polynomial 58, [12, 75], ⟨15, true, (17861/125000)⟩⟩]
def state109 : List Endpoint := [⟨15, true, (17861/125000)⟩, ⟨689, true, (453971/1000000)⟩, ⟨568, true, (12063/25000)⟩, ⟨389, true, (5862/15625)⟩, ⟨289, true, (290951/500000)⟩, ⟨129, true, (352057/1000000)⟩, ⟨249, true, (19703/40000)⟩, ⟨79, false, (76929/200000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 132, [59, 33], ⟨569, false, (299959/1000000)⟩⟩, ⟨.polynomial 112, [43, 62], ⟨345, true, (14841/100000)⟩⟩, ⟨.polynomial 101, [29], ⟨134, false, (200407/250000)⟩⟩, ⟨.polynomial 113, [1], ⟨135, false, (85159/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 95, 42, 103, 57, 49, 47], ⟨356, true, (209551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [83, 96, 43, 104, 19, 67, 92], ⟨367, true, (199131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [84, 97, 44, 105, 23, 99, 60], ⟨567, true, (115101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [22, 1, 103, 43, 44, 50, 61], ⟨569, true, (15067/100000)⟩⟩]
def state110 : List Endpoint := [⟨569, true, (15067/100000)⟩, ⟨567, true, (115101/1000000)⟩, ⟨367, true, (199131/1000000)⟩, ⟨356, true, (209551/500000)⟩, ⟨135, false, (85159/100000)⟩, ⟨134, false, (200407/250000)⟩, ⟨345, true, (14841/100000)⟩, ⟨569, false, (299959/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨569, true, (15067/100000)⟩, ⟨567, true, (115101/1000000)⟩, ⟨367, true, (199131/1000000)⟩, ⟨356, true, (209551/500000)⟩, ⟨135, false, (85159/100000)⟩, ⟨134, false, (200407/250000)⟩, ⟨569, false, (299959/1000000)⟩, ⟨15, true, (17861/125000)⟩, ⟨689, true, (453971/1000000)⟩, ⟨568, true, (12063/25000)⟩, ⟨389, true, (5862/15625)⟩, ⟨289, true, (290951/500000)⟩, ⟨129, true, (352057/1000000)⟩, ⟨249, true, (19703/40000)⟩, ⟨79, false, (76929/200000)⟩, ⟨78, false, (508629/1000000)⟩, ⟨78, true, (19499/50000)⟩, ⟨58, true, (74601/100000)⟩, ⟨49, true, (492983/1000000)⟩, ⟨48, true, (452273/1000000)⟩, ⟨14, true, (184889/500000)⟩, ⟨29, true, (74221/200000)⟩, ⟨57, true, (194313/1000000)⟩, ⟨138, true, (52177/200000)⟩, ⟨479, true, (133987/1000000)⟩, ⟨278, true, (293337/1000000)⟩, ⟨369, true, (46889/200000)⟩, ⟨247, true, (163023/1000000)⟩, ⟨79, true, (66499/250000)⟩, ⟨347, true, (90931/500000)⟩, ⟨678, true, (10199/50000)⟩, ⟨256, true, (8359/62500)⟩, ⟨169, true, (166057/1000000)⟩, ⟨137, true, (237401/1000000)⟩, ⟨578, true, (16383/100000)⟩, ⟨36, true, (110973/1000000)⟩, ⟨56, true, (84761/500000)⟩, ⟨189, true, (364827/1000000)⟩, ⟨146, true, (325507/1000000)⟩, ⟨456, true, (339457/1000000)⟩, ⟨359, true, (37909/125000)⟩, ⟨123, true, (314559/1000000)⟩, ⟨235, true, (213653/500000)⟩, ⟨124, true, (22269/31250)⟩, ⟨89, true, (756841/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨289, false, (6595325281/8000000000)⟩, ⟨129, false, (558816663217/1000000000000)⟩, ⟨258, false, (6223332469/8000000000)⟩, ⟨89, false, (6941/8000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 39, 40, 42, 44, 47, 48, 49, 50, 51, 52, 53, 59, 60, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 9, 69, 36, 74, 42, 68], ⟨236, true, (128833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 35, 17, 23, 75, 43, 69], ⟨237, true, (243263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [52, 36, 18, 24, 52], ⟨578, false, (70833/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [18, 33, 72, 73, 25, 20], ⟨56, true, (42983/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [19, 34, 73, 74, 32, 48], ⟨69, true, (9351/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [20, 35, 74, 75, 55, 2], ⟨568, false, (12043/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,8, false⟩, [21, 36, 75, 76, 21], ⟨678, false, (322629/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 8,9, true⟩, [56, 15, 2, 76, 56], ⟨689, false, (117521/200000)⟩⟩]
def state111 : List Endpoint := [⟨689, false, (117521/200000)⟩, ⟨678, false, (322629/1000000)⟩, ⟨568, false, (12043/20000)⟩, ⟨69, true, (9351/50000)⟩, ⟨56, true, (42983/250000)⟩, ⟨578, false, (70833/250000)⟩, ⟨237, true, (243263/1000000)⟩, ⟨236, true, (128833/1000000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [57, 63, 36, 24, 29, 54], ⟨279, false, (325711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [57, 43, 34, 76, 21, 65, 46], ⟨179, true, (90027/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [58, 44, 35, 77, 75, 10, 18], ⟨679, true, (1579/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 43, 76, 77, 54, 24], ⟨246, true, (20057/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 44, 77, 78, 80, 35, 22], ⟨368, true, (167899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [18, 71, 46, 42, 53, 72, 69], ⟨579, true, (58697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [59, 38, 75, 43, 55, 57, 26], ⟨127, true, (373677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [60, 39, 76, 44, 14, 3, 80], ⟨267, true, (22593/200000)⟩⟩]
def state112 : List Endpoint := [⟨267, true, (22593/200000)⟩, ⟨127, true, (373677/1000000)⟩, ⟨579, true, (58697/500000)⟩, ⟨368, true, (167899/1000000)⟩, ⟨246, true, (20057/100000)⟩, ⟨679, true, (1579/10000)⟩, ⟨179, true, (90027/500000)⟩, ⟨279, false, (325711/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 40, 77, 45, 78, 54, 48], ⟨167, true, (140077/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [9, 72, 6, 47, 56, 77, 76], ⟨457, true, (66003/500000)⟩⟩, ⟨.polynomial 62, [88, 19], ⟨35, true, (714951/1000000)⟩⟩, ⟨.polynomial 64, [89, 8], ⟨89, true, (3031/4000)⟩⟩, ⟨.polynomial 65, [4, 77], ⟨124, true, (142563/200000)⟩⟩, ⟨.polynomial 66, [94, 17, 52], ⟨25, true, (99669/250000)⟩⟩, ⟨.polynomial 67, [95, 92, 6], ⟨27, true, (59793/200000)⟩⟩, ⟨.polynomial 68, [58, 93, 25], ⟨37, true, (12597/31250)⟩⟩]
def state113 : List Endpoint := [⟨37, true, (12597/31250)⟩, ⟨27, true, (59793/200000)⟩, ⟨25, true, (99669/250000)⟩, ⟨124, true, (142563/200000)⟩, ⟨89, true, (3031/4000)⟩, ⟨35, true, (714951/1000000)⟩, ⟨457, true, (66003/500000)⟩, ⟨167, true, (140077/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 69, [59, 19, 50], ⟨39, true, (266219/500000)⟩⟩, ⟨.polynomial 70, [96, 47, 7], ⟨45, true, (419319/1000000)⟩⟩, ⟨.polynomial 125, [48, 42, 60], ⟨58, true, (748123/1000000)⟩⟩, ⟨.polynomial 76, [25, 94, 90], ⟨235, true, (429263/1000000)⟩⟩, ⟨.polynomial 77, [27, 94, 90], ⟨123, true, (314833/1000000)⟩⟩, ⟨.polynomial 81, [92, 90, 15], ⟨359, true, (151697/500000)⟩⟩, ⟨.polynomial 84, [88, 87, 13], ⟨146, true, (326077/1000000)⟩⟩, ⟨.polynomial 103, [88, 55, 20], ⟨469, true, (384887/1000000)⟩⟩]
def state114 : List Endpoint := [⟨469, true, (384887/1000000)⟩, ⟨146, true, (326077/1000000)⟩, ⟨359, true, (151697/500000)⟩, ⟨123, true, (314833/1000000)⟩, ⟨235, true, (429263/1000000)⟩, ⟨58, true, (748123/1000000)⟩, ⟨45, true, (419319/1000000)⟩, ⟨39, true, (266219/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨469, true, (384887/1000000)⟩, ⟨146, true, (326077/1000000)⟩, ⟨359, true, (151697/500000)⟩, ⟨123, true, (314833/1000000)⟩, ⟨235, true, (429263/1000000)⟩, ⟨58, true, (748123/1000000)⟩, ⟨45, true, (419319/1000000)⟩, ⟨39, true, (266219/500000)⟩, ⟨37, true, (12597/31250)⟩, ⟨27, true, (59793/200000)⟩, ⟨25, true, (99669/250000)⟩, ⟨124, true, (142563/200000)⟩, ⟨89, true, (3031/4000)⟩, ⟨35, true, (714951/1000000)⟩, ⟨127, true, (373677/1000000)⟩, ⟨579, true, (58697/500000)⟩, ⟨368, true, (167899/1000000)⟩, ⟨179, true, (90027/500000)⟩, ⟨279, false, (325711/1000000)⟩, ⟨689, false, (117521/200000)⟩, ⟨678, false, (322629/1000000)⟩, ⟨568, false, (12043/20000)⟩, ⟨237, true, (243263/1000000)⟩, ⟨569, true, (15067/100000)⟩, ⟨567, true, (115101/1000000)⟩, ⟨367, true, (199131/1000000)⟩, ⟨356, true, (209551/500000)⟩, ⟨135, false, (85159/100000)⟩, ⟨569, false, (299959/1000000)⟩, ⟨15, true, (17861/125000)⟩, ⟨289, true, (290951/500000)⟩, ⟨129, true, (352057/1000000)⟩, ⟨249, true, (19703/40000)⟩, ⟨79, false, (76929/200000)⟩, ⟨78, false, (508629/1000000)⟩, ⟨78, true, (19499/50000)⟩, ⟨49, true, (492983/1000000)⟩, ⟨48, true, (452273/1000000)⟩, ⟨14, true, (184889/500000)⟩, ⟨57, true, (194313/1000000)⟩, ⟨247, true, (163023/1000000)⟩, ⟨79, true, (66499/250000)⟩, ⟨678, true, (10199/50000)⟩, ⟨169, true, (166057/1000000)⟩, ⟨578, true, (16383/100000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨45, false, (12553910763/20000000000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨29, false, (105687255379/200000000000)⟩, ⟨24, false, (33841815991/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 36, 38, 39, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 59, 60, 62, 64, 66, 77, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.polynomial 134, [24, 44, 42], ⟨568, true, (482911/1000000)⟩⟩, ⟨.polynomial 86, [40, 65, 6, 66, 35], ⟨56, true, (172319/1000000)⟩⟩, ⟨.polynomial 87, [67, 14, 66, 43, 36], ⟨69, true, (93593/500000)⟩⟩, ⟨.polynomial 9, [16, 55, 32, 5, 30], ⟨59, true, (16123/125000)⟩⟩, ⟨.polynomial 10, [9, 58, 0, 59, 51], ⟨589, true, (129953/1000000)⟩⟩, ⟨.polynomial 119, [3, 21, 69, 31, 26], ⟨36, true, (112777/1000000)⟩⟩, ⟨.polynomial 135, [71, 5, 70, 30, 26], ⟨56, true, (172381/1000000)⟩⟩, ⟨.polynomial 105, [15, 58, 42, 63, 40], ⟨378, true, (23969/125000)⟩⟩]
def state115 : List Endpoint := [⟨378, true, (23969/125000)⟩, ⟨56, true, (172381/1000000)⟩, ⟨36, true, (112777/1000000)⟩, ⟨589, true, (129953/1000000)⟩, ⟨59, true, (16123/125000)⟩, ⟨69, true, (93593/500000)⟩, ⟨56, true, (172319/1000000)⟩, ⟨568, true, (482911/1000000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 106, [47, 59, 43, 23, 41], ⟨578, true, (166003/1000000)⟩⟩, ⟨.polynomial 131, [31, 26, 23, 65, 27], ⟨137, true, (60293/250000)⟩⟩, ⟨.polynomial 133, [64, 53, 10, 62, 38], ⟨149, true, (34163/200000)⟩⟩, ⟨.polynomial 19, [72, 47, 71, 49, 42, 77, 61], ⟨169, true, (4173/25000)⟩⟩, ⟨.polynomial 29, [14, 21, 8, 34, 19, 74, 60], ⟨279, true, (98377/500000)⟩⟩, ⟨.polynomial 108, [65, 53, 2, 75, 67, 27, 31], ⟨145, true, (6313/31250)⟩⟩, ⟨.polynomial 30, [80, 44, 78, 46, 51, 74, 63], ⟨468, true, (134347/500000)⟩⟩, ⟨.polynomial 31, [80, 45, 50, 75, 79, 2, 64], ⟨678, true, (205669/1000000)⟩⟩]
def state116 : List Endpoint := [⟨678, true, (205669/1000000)⟩, ⟨468, true, (134347/500000)⟩, ⟨145, true, (6313/31250)⟩, ⟨279, true, (98377/500000)⟩, ⟨169, true, (4173/25000)⟩, ⟨149, true, (34163/200000)⟩, ⟨137, true, (60293/250000)⟩, ⟨578, true, (166003/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨678, true, (205669/1000000)⟩, ⟨468, true, (134347/500000)⟩, ⟨145, true, (6313/31250)⟩, ⟨169, true, (4173/25000)⟩, ⟨137, true, (60293/250000)⟩, ⟨578, true, (166003/1000000)⟩, ⟨378, true, (23969/125000)⟩, ⟨56, true, (172381/1000000)⟩, ⟨36, true, (112777/1000000)⟩, ⟨589, true, (129953/1000000)⟩, ⟨69, true, (93593/500000)⟩, ⟨146, true, (326077/1000000)⟩, ⟨359, true, (151697/500000)⟩, ⟨123, true, (314833/1000000)⟩, ⟨235, true, (429263/1000000)⟩, ⟨45, true, (419319/1000000)⟩, ⟨37, true, (12597/31250)⟩, ⟨25, true, (99669/250000)⟩, ⟨124, true, (142563/200000)⟩, ⟨89, true, (3031/4000)⟩, ⟨35, true, (714951/1000000)⟩, ⟨579, true, (58697/500000)⟩, ⟨689, false, (117521/200000)⟩, ⟨568, false, (12043/20000)⟩, ⟨569, true, (15067/100000)⟩, ⟨567, true, (115101/1000000)⟩, ⟨367, true, (199131/1000000)⟩, ⟨78, true, (19499/50000)⟩, ⟨48, true, (452273/1000000)⟩, ⟨349, false, (185381517789/250000000000)⟩, ⟨58, false, (6941/8000)⟩, ⟨35, false, (872141/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 22, 24, 26, 27, 28, 29, 31, 35, 37, 39, 40, 41, 51, 53, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 89, [15, 6, 36, 16, 28, 39, 30], ⟨347, true, (184359/1000000)⟩⟩, ⟨.polynomial 120, [28, 25, 33, 8, 20, 26, 24], ⟨79, true, (33631/125000)⟩⟩, ⟨.polynomial 92, [51, 7, 16, 29, 19, 8, 33], ⟨278, true, (297301/1000000)⟩⟩, ⟨.polynomial 93, [18, 35, 39, 1, 31, 24, 33], ⟨479, true, (6749/50000)⟩⟩, ⟨.polynomial 109, [11, 36, 29, 23, 50, 13, 26], ⟨57, true, (196279/1000000)⟩⟩, ⟨.polynomial 39, [53, 15, 46], ⟨29, true, (186593/500000)⟩⟩, ⟨.polynomial 41, [14, 52, 32], ⟨37, true, (101227/250000)⟩⟩, ⟨.polynomial 44, [54, 52, 8], ⟨48, true, (227347/500000)⟩⟩]
def state117 : List Endpoint := [⟨48, true, (227347/500000)⟩, ⟨37, true, (101227/250000)⟩, ⟨29, true, (186593/500000)⟩, ⟨57, true, (196279/1000000)⟩, ⟨479, true, (6749/50000)⟩, ⟨278, true, (297301/1000000)⟩, ⟨79, true, (33631/125000)⟩, ⟨347, true, (184359/1000000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 121, [3, 38, 13], ⟨78, false, (505343/1000000)⟩⟩, ⟨.polynomial 121, [4, 36, 14], ⟨58, true, (376131/500000)⟩⟩, ⟨.polynomial 47, [56, 55, 10], ⟨78, true, (391669/1000000)⟩⟩, ⟨.polynomial 122, [54, 8, 16], ⟨258, true, (34769/62500)⟩⟩, ⟨.polynomial 51, [54, 53, 15], ⟨129, true, (8823/25000)⟩⟩, ⟨.polynomial 52, [19, 50, 45], ⟨389, true, (47219/125000)⟩⟩, ⟨.polynomial 55, [39, 19, 14], ⟨568, true, (486773/1000000)⟩⟩, ⟨.polynomial 101, [17], ⟨134, false, (24937/31250)⟩⟩]
def state118 : List Endpoint := [⟨134, false, (24937/31250)⟩, ⟨568, true, (486773/1000000)⟩, ⟨389, true, (47219/125000)⟩, ⟨129, true, (8823/25000)⟩, ⟨258, true, (34769/62500)⟩, ⟨78, true, (391669/1000000)⟩, ⟨58, true, (376131/500000)⟩, ⟨78, false, (505343/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [46, 1, 61, 23, 65, 30, 60], ⟨236, true, (129043/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [8, 17, 62, 63, 12, 7], ⟨56, true, (174563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [9, 18, 63, 64, 16, 37], ⟨69, true, (37793/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [3, 53, 23, 18, 31, 54, 52], ⟨579, true, (1469/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [49, 16, 57, 19, 33, 38, 7], ⟨127, true, (74843/200000)⟩⟩]
def state119 : List Endpoint := [⟨127, true, (74843/200000)⟩, ⟨579, true, (1469/12500)⟩, ⟨69, true, (37793/200000)⟩, ⟨56, true, (174563/1000000)⟩, ⟨236, true, (129043/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-186593/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-227347/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-376131/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-3031/4000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-429263/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-34769/62500),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-142563/200000),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-8823/25000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-47219/125000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-151697/500000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-101227/250000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-391669/1000000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-74843/200000),[])]
def factor24 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-326077/1000000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-166003/1000000),[])]
def factor26 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[6]), (1,[1])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor37 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-714951/1000000),[])]
def factor38 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-129043/1000000),[])]
def factor39 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-174563/1000000),[])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-1469/12500),[])]
def factor41 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-37793/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state119, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (186593/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((186593/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (227347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((227347/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (376131/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((376131/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (3031/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((3031/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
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
  · have he := hb (⟨235, true, (429263/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((429263/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (34769/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((34769/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (142563/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((142563/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (8823/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((8823/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (47219/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((47219/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (151697/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((151697/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (101227/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((101227/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (391669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((391669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (74843/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((74843/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (326077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((326077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (166003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((166003/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨35, true, (714951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((714951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (129043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((129043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (174563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((174563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (1469/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((1469/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (37793/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((37793/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((191639/1000000),(138549/500000)), ((325023/1000000),(354969/1000000)), ((348881/500000),(93317/125000)), ((656313/1000000),(93317/125000)), ((323137/500000),(93317/125000)), ((673513/1000000),(30573/40000)), ((7141/31250),(315643/1000000)), ((265911/1000000),(395717/1000000)), ((573923/1000000),(339803/500000)), ((35659/62500),(138313/200000)), ((480811/500000),1), ((220633/1000000),(278443/1000000)), ((20333/50000),(230843/500000)), ((953447/1000000),1)]

def box0 : Box := [((66269/500000),(194191/500000)), ((34411/200000),(48531/100000)), ((112093/200000),(872141/1000000)), ((587069/1000000),(859717/1000000)), ((112093/200000),(872141/1000000)), ((282419/500000),(859717/1000000)), ((21307/125000),(219413/500000)), ((112681/500000),(543661/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(766829/1000000)), ((436709/500000),1), ((1059/8000),(169041/500000)), ((209197/1000000),(570811/1000000)), ((77583/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(66269/500000)⟩, ⟨1,1,true,(34411/200000)⟩, ⟨2,3,true,(587069/1000000)⟩, ⟨2,11,false,(405023/1000000)⟩, ⟨3,10,true,(863203/1000000)⟩, ⟨3,11,false,(169041/500000)⟩, ⟨4,0,false,(194191/500000)⟩, ⟨4,10,true,(436709/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((66269/500000),(194191/500000)), ((34411/200000),(425809/1000000)), ((300659/500000),(109007/125000)), ((587069/1000000),(859717/1000000)), ((112093/200000),(872141/1000000)), ((4831/8000),(859717/1000000)), ((21307/125000),(219413/500000)), ((112681/500000),(543661/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(766829/1000000)), ((436709/500000),1), ((3321/25000),(169041/500000)), ((152553/500000),(570811/1000000)), ((445097/500000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(445097/500000)⟩, ⟨5,11,true,(3321/25000)⟩, ⟨6,1,false,(221439/500000)⟩, ⟨6,2,true,(300659/500000)⟩, ⟨7,1,false,(425809/1000000)⟩, ⟨8,5,true,(4831/8000)⟩, ⟨9,12,true,(152553/500000)⟩, ⟨10,2,false,(109007/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((66269/500000),(194191/500000)), ((34411/200000),(425809/1000000)), ((300659/500000),(98029/125000)), ((587069/1000000),(859717/1000000)), ((586823/1000000),(872141/1000000)), ((4831/8000),(835989/1000000)), ((21307/125000),(219413/500000)), ((225589/1000000),(535697/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(761479/1000000)), ((439463/500000),1), ((3321/25000),(169041/500000)), ((152553/500000),(568747/1000000)), ((445097/500000),1)]
def cutGroup2 : List Cut := [⟨11,2,false,(98029/125000)⟩, ⟨11,10,true,(439463/500000)⟩, ⟨12,4,true,(586823/1000000)⟩, ⟨12,12,false,(568747/1000000)⟩, ⟨13,5,false,(835989/1000000)⟩, ⟨14,7,false,(535697/1000000)⟩, ⟨15,9,false,(761479/1000000)⟩, ⟨16,7,true,(225589/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((66269/500000),(194191/500000)), ((34411/200000),(425809/1000000)), ((300659/500000),(98029/125000)), ((587069/1000000),(859717/1000000)), ((586823/1000000),(872141/1000000)), ((4831/8000),(835989/1000000)), ((21631/125000),(409381/1000000)), ((225589/1000000),(259813/500000)), ((231483/500000),(758173/1000000)), ((524343/1000000),(761479/1000000)), ((439463/500000),1), ((3321/25000),(169041/500000)), ((152553/500000),(568747/1000000)), ((445097/500000),1)]
def cutGroup3 : List Cut := [⟨17,6,true,(21631/125000)⟩, ⟨18,6,false,(409381/1000000)⟩, ⟨19,8,false,(758173/1000000)⟩, ⟨20,8,true,(452407/1000000)⟩, ⟨21,9,true,(104143/200000)⟩, ⟨22,9,true,(524343/1000000)⟩, ⟨23,8,true,(231483/500000)⟩, ⟨24,7,false,(259813/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((37979/250000),(194191/500000)), ((34411/200000),(425809/1000000)), ((300659/500000),(98029/125000)), ((587069/1000000),(805897/1000000)), ((586823/1000000),(98029/125000)), ((4831/8000),(835989/1000000)), ((21631/125000),(409381/1000000)), ((225589/1000000),(244169/500000)), ((96507/200000),(375421/500000)), ((524343/1000000),(761479/1000000)), ((439463/500000),1), ((37979/250000),(169041/500000)), ((152553/500000),(568747/1000000)), ((445097/500000),1)]
def cutGroup4 : List Cut := [⟨25,8,false,(375421/500000)⟩, ⟨26,7,false,(244169/500000)⟩, ⟨27,8,true,(96507/200000)⟩, ⟨28,3,false,(835989/1000000)⟩, ⟨29,4,false,(98029/125000)⟩, ⟨30,0,true,(37979/250000)⟩, ⟨31,11,true,(37979/250000)⟩, ⟨32,3,false,(805897/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((152163/1000000),(194191/500000)), ((21631/125000),(425809/1000000)), ((300659/500000),(98029/125000)), ((587069/1000000),(98029/125000)), ((587069/1000000),(98029/125000)), ((75757/125000),(805897/1000000)), ((21631/125000),(409381/1000000)), ((225589/1000000),(244169/500000)), ((96507/200000),(375421/500000)), ((524343/1000000),(761479/1000000)), ((439463/500000),1), ((37979/250000),(169041/500000)), ((152553/500000),(274729/500000)), ((445097/500000),1)]
def cutGroup5 : List Cut := [⟨32,12,false,(559013/1000000)⟩, ⟨33,5,false,(805897/1000000)⟩, ⟨33,12,false,(274729/500000)⟩, ⟨34,1,true,(21631/125000)⟩, ⟨35,3,false,(98029/125000)⟩, ⟨35,4,true,(587069/1000000)⟩, ⟨36,5,true,(75757/125000)⟩, ⟨0,0,true,(152163/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((152163/1000000),(352417/1000000)), ((261251/1000000),(425809/1000000)), ((670957/1000000),(98029/125000)), ((60661/100000),(98029/125000)), ((587069/1000000),(98029/125000)), ((75757/125000),(805897/1000000)), ((21631/125000),(409381/1000000)), ((225589/1000000),(244169/500000)), ((96507/200000),(375421/500000)), ((524343/1000000),(761479/1000000)), ((55849/62500),1), ((37979/250000),(78741/250000)), ((152553/500000),(274729/500000)), ((445097/500000),1)]
def cutGroup6 : List Cut := [⟨1,1,true,(261251/1000000)⟩, ⟨37,2,true,(670957/1000000)⟩, ⟨2,3,true,(60661/100000)⟩, ⟨2,11,false,(164769/500000)⟩, ⟨3,10,true,(887043/1000000)⟩, ⟨3,11,false,(78741/250000)⟩, ⟨4,0,false,(352417/1000000)⟩, ⟨4,10,true,(55849/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((152163/1000000),(352417/1000000)), ((261251/1000000),(354969/1000000)), ((345257/500000),(93317/125000)), ((60661/100000),(98029/125000)), ((587069/1000000),(98029/125000)), ((673513/1000000),(805897/1000000)), ((21631/125000),(409381/1000000)), ((225589/1000000),(244169/500000)), ((96507/200000),(375421/500000)), ((524343/1000000),(761479/1000000)), ((480811/500000),1), ((88913/500000),(78741/250000)), ((175963/500000),(274729/500000)), ((909777/1000000),1)]
def cutGroup7 : List Cut := [⟨4,13,true,(909777/1000000)⟩, ⟨5,11,true,(88913/500000)⟩, ⟨6,1,false,(354969/1000000)⟩, ⟨6,2,true,(345257/500000)⟩, ⟨8,5,true,(673513/1000000)⟩, ⟨9,12,true,(175963/500000)⟩, ⟨11,2,false,(93317/125000)⟩, ⟨11,10,true,(480811/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((152163/1000000),(352417/1000000)), ((261251/1000000),(354969/1000000)), ((345257/500000),(93317/125000)), ((60661/100000),(98029/125000)), ((323137/500000),(98029/125000)), ((673513/1000000),(6279/8000)), ((21631/125000),(93781/250000)), ((265911/1000000),(95673/200000)), ((96507/200000),(375421/500000)), ((524343/1000000),(761479/1000000)), ((480811/500000),1), ((201619/1000000),(78741/250000)), ((175963/500000),(118443/250000)), ((234653/250000),1)]
def cutGroup8 : List Cut := [⟨11,11,true,(201619/1000000)⟩, ⟨11,12,false,(118443/250000)⟩, ⟨12,4,true,(323137/500000)⟩, ⟨13,5,false,(6279/8000)⟩, ⟨13,13,true,(234653/250000)⟩, ⟨38,7,true,(265911/1000000)⟩, ⟨14,6,false,(93781/250000)⟩, ⟨14,7,false,(95673/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((152163/1000000),(352417/1000000)), ((261251/1000000),(354969/1000000)), ((345257/500000),(93317/125000)), ((60661/100000),(98029/125000)), ((323137/500000),(98029/125000)), ((673513/1000000),(6279/8000)), ((28011/125000),(315643/1000000)), ((265911/1000000),(225893/500000)), ((270063/500000),(339803/500000)), ((524343/1000000),(138313/200000)), ((480811/500000),1), ((201619/1000000),(78741/250000)), ((175963/500000),(118443/250000)), ((234653/250000),1)]
def cutGroup9 : List Cut := [⟨39,7,false,(91639/200000)⟩, ⟨40,9,false,(182039/250000)⟩, ⟨41,7,false,(225893/500000)⟩, ⟨15,9,false,(138313/200000)⟩, ⟨17,6,true,(28011/125000)⟩, ⟨18,6,false,(315643/1000000)⟩, ⟨19,8,false,(339803/500000)⟩, ⟨20,8,true,(270063/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((81371/500000),(352417/1000000)), ((261251/1000000),(354969/1000000)), ((345257/500000),(93317/125000)), ((60661/100000),(98029/125000)), ((323137/500000),(93317/125000)), ((673513/1000000),(6279/8000)), ((7141/31250),(315643/1000000)), ((265911/1000000),(395717/1000000)), ((573923/1000000),(339803/500000)), ((35659/62500),(138313/200000)), ((480811/500000),1), ((201619/1000000),(78741/250000)), ((175963/500000),(118443/250000)), ((234653/250000),1)]
def cutGroup10 : List Cut := [⟨21,9,true,(69503/125000)⟩, ⟨22,9,true,(35659/62500)⟩, ⟨42,6,true,(7141/31250)⟩, ⟨42,7,false,(39629/100000)⟩, ⟨26,0,true,(81371/500000)⟩, ⟨26,7,false,(395717/1000000)⟩, ⟨27,8,true,(573923/1000000)⟩, ⟨29,4,false,(93317/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((191639/1000000),(352417/1000000)), ((325023/1000000),(354969/1000000)), ((345257/500000),(93317/125000)), ((60661/100000),(93317/125000)), ((323137/500000),(93317/125000)), ((673513/1000000),(30573/40000)), ((7141/31250),(315643/1000000)), ((265911/1000000),(395717/1000000)), ((573923/1000000),(339803/500000)), ((35659/62500),(138313/200000)), ((480811/500000),1), ((201619/1000000),(78741/250000)), ((20333/50000),(230843/500000)), ((94537/100000),1)]
def cutGroup11 : List Cut := [⟨30,0,true,(191639/1000000)⟩, ⟨32,3,false,(30573/40000)⟩, ⟨33,5,false,(30573/40000)⟩, ⟨33,12,false,(230843/500000)⟩, ⟨35,3,false,(93317/125000)⟩, ⟨1,1,true,(325023/1000000)⟩, ⟨1,12,true,(20333/50000)⟩, ⟨1,13,true,(94537/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨37,2,true,(348881/500000)⟩, ⟨2,3,true,(656313/1000000)⟩, ⟨2,11,false,(145921/500000)⟩, ⟨3,11,false,(278443/1000000)⟩, ⟨4,0,false,(138549/500000)⟩, ⟨4,13,true,(953447/1000000)⟩, ⟨5,11,true,(220633/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state119, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state119, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor6.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor6 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  exact coordinate_false p hbox hs hstate119


end Stage0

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmppm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmppmp
