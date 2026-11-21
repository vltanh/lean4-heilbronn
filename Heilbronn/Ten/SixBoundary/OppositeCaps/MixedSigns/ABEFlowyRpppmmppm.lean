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

/-! The scalar contradiction of the AB/EF route Rpppmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmmppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,8) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,8) true) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨359, false, (133867/250000)⟩, ⟨135, false, (841757/1000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (26181911293/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (101102777083/1000000000000)⟩, ⟨139, true, (281238265301/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (1961415863/10000000000)⟩, ⟨134, true, (97776811119/200000000000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨289, true, (32652608350149/121000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (73755098521/200000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (409059920733/1000000000000)⟩, ⟨249, true, (1047382027709/2750000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (94342356793/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (5886328041/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (3950427036099/15125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (115591076043/343750000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (372673259669/1000000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (32671176557/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((32671176557/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (698016301657/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((698016301657/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (3950484057/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((3950484057/6875000000))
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
    cap_seed hs (3,5,9) true (133867/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((133867/250000))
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
    cap_seed hs (3,4,9) true (20155477599/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20155477599/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (826321/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((826321/1000000))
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
    cap_seed hs (2,5,1) true (380005057819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((380005057819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (387769360353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((387769360353/500000000000))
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
    cap_seed hs (2,3,5) true (687619/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((687619/1000000))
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
    cap_seed hs (0,3,1) true (99829854929/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((99829854929/200000000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (26181911293/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-26181911293/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (173679/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-173679/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,8) false (101102777083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-101102777083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,9) false (281238265301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-281238265301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8800073817/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8800073817/15625000000))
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
    floor_seed hs (2,8,9) true (32652608350149/121000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-32652608350149/121000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (73755098521/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-73755098521/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,3,9) true (94342356793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-94342356793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (5886328041/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-5886328041/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (3950427036099/15125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-3950427036099/15125000000000))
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
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (372673259669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-372673259669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(-1,[236, 59]), (1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [[(1,[14, 378]), (-1,[147, 38]), (-1,[17, 348]), (-1,[47, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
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
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [[(-1,[235, 129]), (-1,[123, 259]), (1,[239, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(-1,[145, 467]), (-1,[456, 147]), (1,[457, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(-1,[356, 78]), (-1,[567, 38]), (1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 4 3 1 7 9
def clause : Clause := [[(1,[137, 49]), (-1,[179, 34]), (-1,[379, 14]), (-1,[139, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 9 0 4 1 7
def clause : Clause := [[(-1,[14, 279]), (-1,[147, 29]), (1,[17, 249]), (-1,[47, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 0 8 2 3 5 7
def clause : Clause := [[(-1,[235, 78]), (-1,[357, 28]), (-1,[257, 38]), (1,[237, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C95.terms (by
      have h := p.upper_area.2
      norm_num [C95.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C120.terms (by
      have h := p.upper_area.1
      norm_num [C120.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 79, 51], ⟨34, true, (382141/1000000)⟩⟩, ⟨.polynomial 1, [84, 72, 45], ⟨38, true, (143551/500000)⟩⟩, ⟨.polynomial 2, [69, 62, 50], ⟨235, true, (280181/1000000)⟩⟩, ⟨.polynomial 3, [15, 61, 41], ⟨247, false, (454321/1000000)⟩⟩, ⟨.polynomial 4, [63, 59, 33], ⟨129, true, (290727/1000000)⟩⟩, ⟨.polynomial 4, [13, 64, 60], ⟨169, false, (22129/62500)⟩⟩, ⟨.polynomial 5, [91, 79, 90, 81, 25], ⟨15, true, (116063/1000000)⟩⟩, ⟨.polynomial 6, [92, 78, 90, 83, 27], ⟨56, true, (6799/40000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (6799/40000)⟩, ⟨15, true, (116063/1000000)⟩, ⟨169, false, (22129/62500)⟩, ⟨129, true, (290727/1000000)⟩, ⟨247, false, (454321/1000000)⟩, ⟨235, true, (280181/1000000)⟩, ⟨38, true, (143551/500000)⟩, ⟨34, true, (382141/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [77, 71, 74, 72, 17], ⟨234, true, (114881/1000000)⟩⟩, ⟨.polynomial 8, [73, 64, 71, 68, 17], ⟨246, true, (185093/1000000)⟩⟩, ⟨.polynomial 9, [69, 64, 67, 65, 18], ⟨268, true, (109973/1000000)⟩⟩, ⟨.polynomial 10, [96, 61, 9, 64, 34], ⟨358, true, (70973/500000)⟩⟩, ⟨.polynomial 11, [96, 0, 10, 61, 34], ⟨138, true, (119571/500000)⟩⟩, ⟨.polynomial 12, [104, 51, 91, 77, 30], ⟨247, true, (152599/1000000)⟩⟩, ⟨.polynomial 13, [13, 51, 94, 64, 21], ⟨48, true, (160427/1000000)⟩⟩, ⟨.polynomial 14, [6, 52, 79, 65, 22], ⟨248, true, (3653/31250)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (3653/31250)⟩, ⟨48, true, (160427/1000000)⟩, ⟨247, true, (152599/1000000)⟩, ⟨138, true, (119571/500000)⟩, ⟨358, true, (70973/500000)⟩, ⟨268, true, (109973/1000000)⟩, ⟨246, true, (185093/1000000)⟩, ⟨234, true, (114881/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [106, 64, 101, 76, 30], ⟨57, true, (131597/1000000)⟩⟩, ⟨.polynomial 16, [102, 50, 10, 64, 22], ⟨59, true, (14393/125000)⟩⟩, ⟨.polynomial 17, [15, 51, 79, 65, 23], ⟨259, true, (83269/500000)⟩⟩, ⟨.polynomial 18, [103, 56, 99, 6, 26], ⟨18, true, (87473/500000)⟩⟩, ⟨.polynomial 19, [104, 53, 93, 69, 23], ⟨15, true, (116237/1000000)⟩⟩, ⟨.polynomial 20, [85, 54, 16, 63, 31], ⟨149, true, (473/3125)⟩⟩, ⟨.polynomial 21, [109, 60, 100, 80, 18], ⟨17, true, (114223/1000000)⟩⟩, ⟨.polynomial 22, [20, 101, 71, 114, 83, 22, 41], ⟨237, true, (137019/1000000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (137019/1000000)⟩, ⟨17, true, (114223/1000000)⟩, ⟨149, true, (473/3125)⟩, ⟨15, true, (116237/1000000)⟩, ⟨18, true, (87473/500000)⟩, ⟨259, true, (83269/500000)⟩, ⟨59, true, (14393/125000)⟩, ⟨57, true, (131597/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [92, 6, 79, 109, 89, 16, 50], ⟨369, true, (176911/1000000)⟩⟩, ⟨.polynomial 24, [89, 96, 62, 113, 9, 99, 34], ⟨46, true, (128683/1000000)⟩⟩, ⟨.polynomial 25, [63, 113, 83, 104, 10, 3, 38], ⟨78, true, (30373/200000)⟩⟩, ⟨.polynomial 26, [86, 97, 82, 7, 22, 98, 52], ⟨169, true, (63971/500000)⟩⟩, ⟨.polynomial 27, [108, 88, 66, 118, 106, 89, 41], ⟨17, true, (68227/500000)⟩⟩, ⟨.polynomial 28, [3, 24, 65, 118, 106, 88, 41], ⟨69, true, (27019/250000)⟩⟩, ⟨.polynomial 29, [115, 85, 77, 118, 12, 98, 49], ⟨256, true, (64899/500000)⟩⟩, ⟨.polynomial 30, [78, 118, 13, 7, 112, 91, 53], ⟨279, true, (152391/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (152391/1000000)⟩, ⟨256, true, (64899/500000)⟩, ⟨69, true, (27019/250000)⟩, ⟨17, true, (68227/500000)⟩, ⟨169, true, (63971/500000)⟩, ⟨78, true, (30373/200000)⟩, ⟨46, true, (128683/1000000)⟩, ⟨369, true, (176911/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [31, 87, 6, 97, 115, 94, 56], ⟨346, true, (201171/1000000)⟩⟩, ⟨.polynomial 32, [116, 1, 105, 98, 115, 88, 57], ⟨367, true, (121807/1000000)⟩⟩, ⟨.polynomial 33, [117, 88, 105, 99, 32, 89, 58], ⟨368, true, (146473/1000000)⟩⟩, ⟨.polynomial 34, [109, 3, 107, 30, 6, 90, 59], ⟨167, true, (2277/20000)⟩⟩, ⟨.polynomial 35, [74, 34, 7, 86, 114, 23, 53], ⟨378, true, (103933/1000000)⟩⟩, ⟨.polynomial 36, [124, 15, 5, 117, 123, 75, 49], ⟨79, true, (133959/1000000)⟩⟩, ⟨.polynomial 37, [123, 73, 26, 116, 36, 79, 53], ⟨347, true, (136911/1000000)⟩⟩, ⟨.polynomial 38, [103, 69, 17, 99, 34, 80, 50], ⟨157, true, (27247/200000)⟩⟩]
def state4 : List Endpoint := [⟨157, true, (27247/200000)⟩, ⟨347, true, (136911/1000000)⟩, ⟨79, true, (133959/1000000)⟩, ⟨378, true, (103933/1000000)⟩, ⟨167, true, (2277/20000)⟩, ⟨368, true, (146473/1000000)⟩, ⟨367, true, (121807/1000000)⟩, ⟨346, true, (201171/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨157, true, (27247/200000)⟩, ⟨347, true, (136911/1000000)⟩, ⟨79, true, (133959/1000000)⟩, ⟨378, true, (103933/1000000)⟩, ⟨167, true, (2277/20000)⟩, ⟨368, true, (146473/1000000)⟩, ⟨367, true, (121807/1000000)⟩, ⟨346, true, (201171/1000000)⟩, ⟨279, true, (152391/1000000)⟩, ⟨256, true, (64899/500000)⟩, ⟨69, true, (27019/250000)⟩, ⟨17, true, (68227/500000)⟩, ⟨169, true, (63971/500000)⟩, ⟨78, true, (30373/200000)⟩, ⟨46, true, (128683/1000000)⟩, ⟨369, true, (176911/1000000)⟩, ⟨237, true, (137019/1000000)⟩, ⟨149, true, (473/3125)⟩, ⟨15, true, (116237/1000000)⟩, ⟨259, true, (83269/500000)⟩, ⟨59, true, (14393/125000)⟩, ⟨57, true, (131597/1000000)⟩, ⟨248, true, (3653/31250)⟩, ⟨48, true, (160427/1000000)⟩, ⟨247, true, (152599/1000000)⟩, ⟨358, true, (70973/500000)⟩, ⟨268, true, (109973/1000000)⟩, ⟨246, true, (185093/1000000)⟩, ⟨234, true, (114881/1000000)⟩, ⟨56, true, (6799/40000)⟩, ⟨169, false, (22129/62500)⟩, ⟨38, true, (143551/500000)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨359, false, (133867/250000)⟩, ⟨135, false, (841757/1000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (281238265301/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (97776811119/200000000000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 99, 100, 104, 106, 108, 109, 111, 112, 113, 114, 118, 123, 124, 125, 128, 129, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [96, 59, 25, 11, 31, 0, 46], ⟨137, true, (40317/250000)⟩⟩, ⟨.polynomial 40, [78, 90, 19, 6, 96, 62, 54], ⟨168, true, (6997/40000)⟩⟩, ⟨.polynomial 41, [30, 61, 87, 5, 90, 66, 40], ⟨278, true, (6581/50000)⟩⟩, ⟨.polynomial 42, [100, 17, 30], ⟨24, true, (50847/125000)⟩⟩, ⟨.polynomial 43, [101, 93, 30], ⟨28, true, (295973/1000000)⟩⟩, ⟨.polynomial 44, [102, 15, 86], ⟨29, true, (73519/250000)⟩⟩, ⟨.polynomial 45, [100, 20, 13], ⟨34, true, (211427/500000)⟩⟩, ⟨.polynomial 46, [101, 97, 13], ⟨37, true, (307807/1000000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (307807/1000000)⟩, ⟨34, true, (211427/500000)⟩, ⟨29, true, (73519/250000)⟩, ⟨28, true, (295973/1000000)⟩, ⟨24, true, (50847/125000)⟩, ⟨278, true, (6581/50000)⟩, ⟨168, true, (6997/40000)⟩, ⟨137, true, (40317/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [102, 97, 13], ⟨38, true, (332473/1000000)⟩⟩, ⟨.polynomial 48, [103, 19, 24], ⟨39, true, (377987/1000000)⟩⟩, ⟨.polynomial 49, [103, 21, 77], ⟨14, true, (161227/500000)⟩⟩, ⟨.polynomial 50, [104, 13, 74], ⟨49, true, (319959/1000000)⟩⟩, ⟨.polynomial 51, [33, 25, 72], ⟨58, true, (188231/500000)⟩⟩, ⟨.polynomial 52, [29, 97, 89], ⟨235, true, (323019/1000000)⟩⟩, ⟨.polynomial 53, [38, 22, 77], ⟨249, true, (39799/100000)⟩⟩, ⟨.polynomial 54, [99, 12, 75], ⟨258, true, (15881/50000)⟩⟩]
def state6 : List Endpoint := [⟨258, true, (15881/50000)⟩, ⟨249, true, (39799/100000)⟩, ⟨235, true, (323019/1000000)⟩, ⟨58, true, (188231/500000)⟩, ⟨49, true, (319959/1000000)⟩, ⟨14, true, (161227/500000)⟩, ⟨39, true, (377987/1000000)⟩, ⟨38, true, (332473/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [99, 98, 20], ⟨127, true, (5997/20000)⟩⟩, ⟨.polynomial 56, [100, 43, 15], ⟨128, true, (188949/500000)⟩⟩, ⟨.polynomial 57, [101, 99, 30], ⟨129, true, (156971/500000)⟩⟩, ⟨.polynomial 58, [20, 91, 82], ⟨349, true, (322911/1000000)⟩⟩, ⟨.polynomial 59, [20, 80, 79], ⟨158, true, (64447/200000)⟩⟩, ⟨.polynomial 60, [10, 70], ⟨15, true, (60533/500000)⟩⟩, ⟨.polynomial 61, [8, 66], ⟨234, true, (22981/200000)⟩⟩, ⟨.polynomial 62, [98, 57], ⟨589, true, (61143/500000)⟩⟩]
def state7 : List Endpoint := [⟨589, true, (61143/500000)⟩, ⟨234, true, (22981/200000)⟩, ⟨15, true, (60533/500000)⟩, ⟨158, true, (64447/200000)⟩, ⟨349, true, (322911/1000000)⟩, ⟨129, true, (156971/500000)⟩, ⟨128, true, (188949/500000)⟩, ⟨127, true, (5997/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [90, 56], ⟨489, true, (58497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [83, 52, 39, 122, 19, 13], ⟨69, true, (54393/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 53, 40, 123, 17, 112, 104], ⟨368, true, (164331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [84, 36, 56, 124, 22, 11], ⟨268, true, (56009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [85, 37, 57, 125, 119, 9, 90], ⟨169, true, (30981/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 1, 118, 126, 18, 114, 95], ⟨146, true, (361261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 2, 119, 127, 123, 54, 94], ⟨467, true, (10349/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,5, false⟩, [86, 112, 5, 128, 88, 51], ⟨56, false, (172843/500000)⟩⟩]
def state8 : List Endpoint := [⟨56, false, (172843/500000)⟩, ⟨467, true, (10349/100000)⟩, ⟨146, true, (361261/1000000)⟩, ⟨169, true, (30981/200000)⟩, ⟨268, true, (56009/500000)⟩, ⟨368, true, (164331/1000000)⟩, ⟨69, true, (54393/500000)⟩, ⟨489, true, (58497/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [87, 113, 6, 129, 25, 9, 12], ⟨346, true, (216259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [88, 114, 7, 130, 129, 19, 108], ⟨356, true, (370637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [89, 115, 8, 131, 26, 50, 106], ⟨367, true, (145311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 109, 127, 129, 58, 113, 101], ⟨468, true, (140217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [87, 9, 125, 130, 132, 23], ⟨56, true, (176607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [88, 10, 126, 131, 91, 115], ⟨346, false, (125943/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [89, 11, 127, 132, 91, 63], ⟨356, false, (540589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [90, 12, 128, 133, 17, 116, 18], ⟨156, true, (142/625)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (142/625)⟩, ⟨356, false, (540589/1000000)⟩, ⟨346, false, (125943/250000)⟩, ⟨56, true, (176607/1000000)⟩, ⟨468, true, (140217/1000000)⟩, ⟨367, true, (145311/1000000)⟩, ⟨356, true, (370637/1000000)⟩, ⟨346, true, (216259/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨156, true, (142/625)⟩, ⟨356, false, (540589/1000000)⟩, ⟨346, false, (125943/250000)⟩, ⟨56, true, (176607/1000000)⟩, ⟨468, true, (140217/1000000)⟩, ⟨367, true, (145311/1000000)⟩, ⟨356, true, (370637/1000000)⟩, ⟨346, true, (216259/1000000)⟩, ⟨56, false, (172843/500000)⟩, ⟨467, true, (10349/100000)⟩, ⟨146, true, (361261/1000000)⟩, ⟨169, true, (30981/200000)⟩, ⟨368, true, (164331/1000000)⟩, ⟨489, true, (58497/500000)⟩, ⟨589, true, (61143/500000)⟩, ⟨129, true, (156971/500000)⟩, ⟨128, true, (188949/500000)⟩, ⟨127, true, (5997/20000)⟩, ⟨249, true, (39799/100000)⟩, ⟨235, true, (323019/1000000)⟩, ⟨14, true, (161227/500000)⟩, ⟨39, true, (377987/1000000)⟩, ⟨38, true, (332473/1000000)⟩, ⟨34, true, (211427/500000)⟩, ⟨29, true, (73519/250000)⟩, ⟨28, true, (295973/1000000)⟩, ⟨24, true, (50847/125000)⟩, ⟨137, true, (40317/250000)⟩, ⟨157, true, (27247/200000)⟩, ⟨279, true, (152391/1000000)⟩, ⟨256, true, (64899/500000)⟩, ⟨17, true, (68227/500000)⟩, ⟨78, true, (30373/200000)⟩, ⟨46, true, (128683/1000000)⟩, ⟨149, true, (473/3125)⟩, ⟨259, true, (83269/500000)⟩, ⟨59, true, (14393/125000)⟩, ⟨57, true, (131597/1000000)⟩, ⟨248, true, (3653/31250)⟩, ⟨169, false, (22129/62500)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨359, false, (133867/250000)⟩, ⟨135, false, (841757/1000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (281238265301/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (97776811119/200000000000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 21, 22, 23, 25, 26, 29, 30, 31, 33, 34, 35, 36, 39, 40, 48, 49, 51, 53, 54, 57, 59, 60, 61, 62, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [59, 12, 95, 99, 36, 82, 14], ⟨569, true, (28671/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [58, 78, 38, 99, 96, 5, 70], ⟨678, true, (129799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [58, 76, 33, 100, 28, 93], ⟨247, true, (86319/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [59, 77, 34, 101, 106, 54], ⟨127, false, (276273/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [60, 78, 35, 102, 29, 42, 20], ⟨278, true, (37183/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [61, 79, 36, 103, 28, 91], ⟨347, true, (142991/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 74, 38, 43, 110, 25, 98], ⟨237, true, (13879/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [60, 90, 97, 0, 31, 28, 43], ⟨79, true, (174893/1000000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (174893/1000000)⟩, ⟨237, true, (13879/100000)⟩, ⟨347, true, (142991/1000000)⟩, ⟨278, true, (37183/200000)⟩, ⟨127, false, (276273/500000)⟩, ⟨247, true, (86319/500000)⟩, ⟨678, true, (129799/1000000)⟩, ⟨569, true, (28671/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [60, 85, 98, 5, 96, 80, 7], ⟨679, true, (66217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 83, 26, 6, 44, 84, 79], ⟨579, true, (25319/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [57, 21, 98, 99, 101, 28], ⟨246, true, (94021/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [58, 22, 99, 100, 62, 45], ⟨146, false, (515669/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [59, 23, 100, 101, 50, 85, 25], ⟨468, true, (144827/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [60, 24, 101, 102, 62, 83], ⟨156, false, (241123/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [61, 25, 102, 103, 104, 42, 4], ⟨567, true, (10187/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 89, 42, 9, 97, 90, 85], ⟨579, true, (113933/1000000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (113933/1000000)⟩, ⟨567, true, (10187/100000)⟩, ⟨156, false, (241123/500000)⟩, ⟨468, true, (144827/1000000)⟩, ⟨146, false, (515669/1000000)⟩, ⟨246, true, (94021/500000)⟩, ⟨579, true, (25319/250000)⟩, ⟨679, true, (66217/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 87, 95, 10, 116, 36, 112], ⟨17, true, (19113/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 88, 96, 11, 111, 108, 32], ⟨127, true, (173293/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [63, 89, 97, 12, 111, 7, 106], ⟨267, true, (6669/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 90, 98, 13, 100, 29, 30], ⟨167, true, (29081/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 48, 47, 103, 105, 96, 93], ⟨478, true, (113549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [22, 6, 26, 104, 122, 24], ⟨57, true, (161161/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [23, 7, 27, 105, 106, 22], ⟨157, true, (72609/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [11, 3, 32, 97, 114, 12], ⟨247, true, (21649/125000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (21649/125000)⟩, ⟨157, true, (72609/500000)⟩, ⟨57, true, (161161/1000000)⟩, ⟨478, true, (113549/1000000)⟩, ⟨167, true, (29081/200000)⟩, ⟨267, true, (6669/62500)⟩, ⟨127, true, (173293/500000)⟩, ⟨17, true, (19113/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨247, true, (21649/125000)⟩, ⟨157, true, (72609/500000)⟩, ⟨57, true, (161161/1000000)⟩, ⟨478, true, (113549/1000000)⟩, ⟨267, true, (6669/62500)⟩, ⟨127, true, (173293/500000)⟩, ⟨17, true, (19113/125000)⟩, ⟨579, true, (113933/1000000)⟩, ⟨567, true, (10187/100000)⟩, ⟨156, false, (241123/500000)⟩, ⟨468, true, (144827/1000000)⟩, ⟨146, false, (515669/1000000)⟩, ⟨246, true, (94021/500000)⟩, ⟨679, true, (66217/500000)⟩, ⟨79, true, (174893/1000000)⟩, ⟨278, true, (37183/200000)⟩, ⟨127, false, (276273/500000)⟩, ⟨678, true, (129799/1000000)⟩, ⟨569, true, (28671/200000)⟩, ⟨156, true, (142/625)⟩, ⟨356, false, (540589/1000000)⟩, ⟨346, false, (125943/250000)⟩, ⟨56, true, (176607/1000000)⟩, ⟨356, true, (370637/1000000)⟩, ⟨346, true, (216259/1000000)⟩, ⟨56, false, (172843/500000)⟩, ⟨467, true, (10349/100000)⟩, ⟨169, true, (30981/200000)⟩, ⟨368, true, (164331/1000000)⟩, ⟨235, true, (323019/1000000)⟩, ⟨38, true, (332473/1000000)⟩, ⟨279, true, (152391/1000000)⟩, ⟨256, true, (64899/500000)⟩, ⟨78, true, (30373/200000)⟩, ⟨46, true, (128683/1000000)⟩, ⟨59, true, (14393/125000)⟩, ⟨248, true, (3653/31250)⟩, ⟨169, false, (22129/62500)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨359, false, (133867/250000)⟩, ⟨135, false, (841757/1000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (281238265301/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (158243/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 35, 36, 43, 46, 53, 54, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 65, 66, 1, 92, 91, 30], ⟨37, true, (345417/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [40, 66, 67, 2, 23, 89, 87], ⟨67, true, (104139/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [41, 67, 68, 3, 31, 87, 86], ⟨237, true, (37107/250000)⟩⟩, ⟨.polynomial 64, [95, 44], ⟨39, true, (406037/1000000)⟩⟩, ⟨.polynomial 65, [2, 12], ⟨35, true, (712859/1000000)⟩⟩, ⟨.polynomial 66, [9, 31], ⟨124, true, (179261/250000)⟩⟩, ⟨.polynomial 67, [99, 40, 18], ⟨24, true, (16389/40000)⟩⟩, ⟨.polynomial 68, [100, 29, 39], ⟨25, true, (79881/200000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (79881/200000)⟩, ⟨24, true, (16389/40000)⟩, ⟨124, true, (179261/250000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨39, true, (406037/1000000)⟩, ⟨237, true, (37107/250000)⟩, ⟨67, true, (104139/1000000)⟩, ⟨37, true, (345417/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [101, 6, 12], ⟨27, true, (303843/1000000)⟩⟩, ⟨.polynomial 0, [99, 43, 33], ⟨34, true, (218971/500000)⟩⟩, ⟨.polynomial 1, [100, 96, 38], ⟨38, true, (350331/1000000)⟩⟩, ⟨.polynomial 70, [100, 13, 83], ⟨45, true, (347161/1000000)⟩⟩, ⟨.polynomial 71, [101, 18, 81], ⟨14, true, (42363/125000)⟩⟩, ⟨.polynomial 72, [102, 27, 81], ⟨49, true, (360893/1000000)⟩⟩, ⟨.polynomial 73, [16, 47, 80], ⟨58, true, (203013/500000)⟩⟩, ⟨.polynomial 2, [12, 98, 92], ⟨235, true, (83607/250000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (83607/250000)⟩, ⟨58, true, (203013/500000)⟩, ⟨49, true, (360893/1000000)⟩, ⟨14, true, (42363/125000)⟩, ⟨45, true, (347161/1000000)⟩, ⟨38, true, (350331/1000000)⟩, ⟨34, true, (218971/500000)⟩, ⟨27, true, (303843/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [65, 21, 85], ⟨247, false, (77347/200000)⟩⟩, ⟨.polynomial 74, [17, 48, 85], ⟨249, true, (418583/1000000)⟩⟩, ⟨.polynomial 75, [50, 100, 37], ⟨125, true, (224999/500000)⟩⟩, ⟨.polynomial 76, [102, 34, 85], ⟨258, true, (74383/200000)⟩⟩, ⟨.polynomial 4, [102, 101, 47], ⟨129, true, (68181/200000)⟩⟩, ⟨.polynomial 77, [98, 95, 28], ⟨359, true, (299933/1000000)⟩⟩, ⟨.polynomial 78, [91, 25, 87], ⟨148, true, (299549/1000000)⟩⟩, ⟨.polynomial 79, [49, 91, 36], ⟨469, true, (82231/250000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (82231/250000)⟩, ⟨148, true, (299549/1000000)⟩, ⟨359, true, (299933/1000000)⟩, ⟨129, true, (68181/200000)⟩, ⟨258, true, (74383/200000)⟩, ⟨125, true, (224999/500000)⟩, ⟨249, true, (418583/1000000)⟩, ⟨247, false, (77347/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [32, 90, 41], ⟨568, true, (324669/1000000)⟩⟩, ⟨.polynomial 5, [20, 112, 116, 60, 81], ⟨15, true, (126237/1000000)⟩⟩, ⟨.polynomial 6, [21, 112, 116, 11, 83], ⟨56, true, (46149/250000)⟩⟩, ⟨.polynomial 7, [112, 63, 111, 21, 73], ⟨234, true, (63033/500000)⟩⟩, ⟨.polynomial 8, [22, 109, 10, 110, 73], ⟨246, true, (195557/1000000)⟩⟩, ⟨.polynomial 10, [24, 108, 18, 109, 89], ⟨358, true, (39281/250000)⟩⟩, ⟨.polynomial 11, [121, 0, 19, 108, 89], ⟨138, true, (143239/500000)⟩⟩, ⟨.polynomial 81, [15, 106, 116, 9, 73], ⟨239, true, (211147/1000000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (211147/1000000)⟩, ⟨138, true, (143239/500000)⟩, ⟨358, true, (39281/250000)⟩, ⟨246, true, (195557/1000000)⟩, ⟨234, true, (63033/500000)⟩, ⟨56, true, (46149/250000)⟩, ⟨15, true, (126237/1000000)⟩, ⟨568, true, (324669/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [22, 9, 19, 111, 76], ⟨48, true, (1969/10000)⟩⟩, ⟨.polynomial 14, [5, 10, 27, 112, 77], ⟨248, true, (126401/1000000)⟩⟩, ⟨.polynomial 82, [28, 60, 5, 103, 45], ⟨247, true, (44793/250000)⟩⟩, ⟨.polynomial 83, [30, 106, 23, 5, 87], ⟨345, true, (19801/125000)⟩⟩, ⟨.polynomial 16, [31, 103, 10, 14, 78], ⟨59, true, (123739/1000000)⟩⟩, ⟨.polynomial 84, [32, 45, 10, 114, 57], ⟨57, true, (166089/1000000)⟩⟩, ⟨.polynomial 17, [22, 105, 19, 16, 80], ⟨259, true, (19729/100000)⟩⟩, ⟨.polynomial 20, [33, 106, 18, 112, 86], ⟨149, true, (82823/500000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (82823/500000)⟩, ⟨259, true, (19729/100000)⟩, ⟨57, true, (166089/1000000)⟩, ⟨59, true, (123739/1000000)⟩, ⟨345, true, (19801/125000)⟩, ⟨247, true, (44793/250000)⟩, ⟨248, true, (126401/1000000)⟩, ⟨48, true, (1969/10000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨149, true, (82823/500000)⟩, ⟨259, true, (19729/100000)⟩, ⟨57, true, (166089/1000000)⟩, ⟨59, true, (123739/1000000)⟩, ⟨345, true, (19801/125000)⟩, ⟨247, true, (44793/250000)⟩, ⟨248, true, (126401/1000000)⟩, ⟨48, true, (1969/10000)⟩, ⟨239, true, (211147/1000000)⟩, ⟨138, true, (143239/500000)⟩, ⟨358, true, (39281/250000)⟩, ⟨246, true, (195557/1000000)⟩, ⟨56, true, (46149/250000)⟩, ⟨568, true, (324669/1000000)⟩, ⟨469, true, (82231/250000)⟩, ⟨148, true, (299549/1000000)⟩, ⟨359, true, (299933/1000000)⟩, ⟨129, true, (68181/200000)⟩, ⟨258, true, (74383/200000)⟩, ⟨125, true, (224999/500000)⟩, ⟨249, true, (418583/1000000)⟩, ⟨247, false, (77347/200000)⟩, ⟨235, true, (83607/250000)⟩, ⟨49, true, (360893/1000000)⟩, ⟨14, true, (42363/125000)⟩, ⟨38, true, (350331/1000000)⟩, ⟨34, true, (218971/500000)⟩, ⟨27, true, (303843/1000000)⟩, ⟨25, true, (79881/200000)⟩, ⟨24, true, (16389/40000)⟩, ⟨124, true, (179261/250000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨39, true, (406037/1000000)⟩, ⟨67, true, (104139/1000000)⟩, ⟨37, true, (345417/1000000)⟩, ⟨478, true, (113549/1000000)⟩, ⟨127, true, (173293/500000)⟩, ⟨579, true, (113933/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨468, true, (144827/1000000)⟩, ⟨127, false, (276273/500000)⟩, ⟨569, true, (28671/200000)⟩, ⟨346, false, (125943/250000)⟩, ⟨356, true, (370637/1000000)⟩, ⟨56, false, (172843/500000)⟩, ⟨256, true, (64899/500000)⟩, ⟨46, true, (128683/1000000)⟩, ⟨169, false, (22129/62500)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 43, 45, 47, 49, 50, 56, 58, 61, 63, 65, 72, 74, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 128, 129, 130, 131, 133, 134, 135] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 85, [94, 13, 91, 43, 44], ⟨368, true, (93529/500000)⟩⟩, ⟨.polynomial 86, [46, 84, 89, 44, 39], ⟨236, true, (96507/1000000)⟩⟩, ⟨.polynomial 21, [29, 79, 95, 38, 23], ⟨17, true, (156411/1000000)⟩⟩, ⟨.polynomial 87, [33, 28, 18, 101, 9, 98, 71], ⟨128, true, (405709/1000000)⟩⟩, ⟨.polynomial 88, [49, 29, 17, 102, 22, 98, 71], ⟨268, true, (130981/1000000)⟩⟩, ⟨.polynomial 22, [27, 98, 89, 34, 94, 31, 68], ⟨237, true, (86033/500000)⟩⟩, ⟨.polynomial 89, [94, 29, 93, 30, 23, 52, 78], ⟨169, true, (43833/250000)⟩⟩, ⟨.polynomial 24, [37, 98, 22, 103, 13, 99, 61], ⟨46, true, (16869/125000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (16869/125000)⟩, ⟨169, true, (43833/250000)⟩, ⟨237, true, (86033/500000)⟩, ⟨268, true, (130981/1000000)⟩, ⟨128, true, (405709/1000000)⟩, ⟨17, true, (156411/1000000)⟩, ⟨236, true, (96507/1000000)⟩, ⟨368, true, (93529/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [23, 35, 4, 101, 14, 5, 65], ⟨78, true, (179733/1000000)⟩⟩, ⟨.polynomial 27, [33, 98, 86, 37, 102, 28, 67], ⟨17, true, (167673/1000000)⟩⟩, ⟨.polynomial 28, [2, 27, 24, 107, 33, 98, 67], ⟨69, true, (2083/15625)⟩⟩, ⟨.polynomial 29, [42, 98, 27, 107, 14, 9, 75], ⟨256, true, (136127/1000000)⟩⟩, ⟨.polynomial 30, [28, 39, 15, 6, 44, 101, 79], ⟨279, true, (89209/500000)⟩⟩, ⟨.polynomial 31, [39, 100, 5, 21, 107, 33, 82], ⟨346, true, (228443/1000000)⟩⟩, ⟨.polynomial 32, [108, 1, 47, 22, 48, 101, 83], ⟨367, true, (149347/1000000)⟩⟩, ⟨.polynomial 37, [46, 50, 25, 108, 40, 95, 75], ⟨347, true, (167971/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (167971/1000000)⟩, ⟨367, true, (149347/1000000)⟩, ⟨346, true, (228443/1000000)⟩, ⟨279, true, (89209/500000)⟩, ⟨256, true, (136127/1000000)⟩, ⟨69, true, (2083/15625)⟩, ⟨17, true, (167673/1000000)⟩, ⟨78, true, (179733/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [46, 53, 16, 105, 33, 96, 72], ⟨157, true, (166083/1000000)⟩⟩, ⟨.polynomial 39, [48, 90, 27, 7, 42, 0, 77], ⟨137, true, (197711/1000000)⟩⟩, ⟨.polynomial 90, [48, 109, 42, 13, 115, 57, 90], ⟨168, true, (50107/250000)⟩⟩, ⟨.polynomial 91, [117, 60, 41, 8, 50, 106, 90], ⟨369, true, (12797/62500)⟩⟩, ⟨.polynomial 43, [116, 111, 15], ⟨28, true, (316981/1000000)⟩⟩, ⟨.polynomial 44, [117, 10, 108], ⟨29, true, (19957/62500)⟩⟩, ⟨.polynomial 45, [116, 14, 8], ⟨34, true, (91279/200000)⟩⟩, ⟨.polynomial 46, [117, 56, 8], ⟨37, true, (173243/500000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (173243/500000)⟩, ⟨34, true, (91279/200000)⟩, ⟨29, true, (19957/62500)⟩, ⟨28, true, (316981/1000000)⟩, ⟨369, true, (12797/62500)⟩, ⟨168, true, (50107/250000)⟩, ⟨137, true, (197711/1000000)⟩, ⟨157, true, (166083/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 47, [118, 115, 23], ⟨38, true, (186529/500000)⟩⟩, ⟨.polynomial 48, [119, 14, 5], ⟨39, true, (53883/125000)⟩⟩, ⟨.polynomial 49, [119, 16, 103], ⟨14, true, (353673/1000000)⟩⟩, ⟨.polynomial 51, [29, 18, 101], ⟨58, true, (219411/500000)⟩⟩, ⟨.polynomial 52, [22, 117, 112], ⟨235, true, (179033/500000)⟩⟩, ⟨.polynomial 92, [27, 117, 112], ⟨123, true, (282507/1000000)⟩⟩, ⟨.polynomial 93, [35, 119, 110], ⟨245, true, (91293/250000)⟩⟩, ⟨.polynomial 53, [36, 18, 107], ⟨249, true, (45059/100000)⟩⟩]
def state21 : List Endpoint := [⟨249, true, (45059/100000)⟩, ⟨245, true, (91293/250000)⟩, ⟨123, true, (282507/1000000)⟩, ⟨235, true, (179033/500000)⟩, ⟨58, true, (219411/500000)⟩, ⟨14, true, (353673/1000000)⟩, ⟨39, true, (53883/125000)⟩, ⟨38, true, (186529/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [120, 27, 13], ⟨128, true, (424409/1000000)⟩⟩, ⟨.polynomial 57, [121, 120, 26], ⟨129, true, (90333/250000)⟩⟩, ⟨.polynomial 58, [18, 116, 110], ⟨349, true, (353971/1000000)⟩⟩, ⟨.polynomial 59, [18, 109, 108], ⟨158, true, (352083/1000000)⟩⟩, ⟨.polynomial 60, [9, 99], ⟨15, true, (33197/250000)⟩⟩, ⟨.polynomial 61, [8, 95], ⟨234, true, (31843/250000)⟩⟩, ⟨.polynomial 94, [4, 78], ⟨179, true, (20771/125000)⟩⟩, ⟨.polynomial 62, [55, 89], ⟨589, true, (131461/1000000)⟩⟩]
def state22 : List Endpoint := [⟨589, true, (131461/1000000)⟩, ⟨179, true, (20771/125000)⟩, ⟨234, true, (31843/250000)⟩, ⟨15, true, (33197/250000)⟩, ⟨158, true, (352083/1000000)⟩, ⟨349, true, (353971/1000000)⟩, ⟨129, true, (90333/250000)⟩, ⟨128, true, (424409/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨589, true, (131461/1000000)⟩, ⟨179, true, (20771/125000)⟩, ⟨234, true, (31843/250000)⟩, ⟨15, true, (33197/250000)⟩, ⟨158, true, (352083/1000000)⟩, ⟨349, true, (353971/1000000)⟩, ⟨129, true, (90333/250000)⟩, ⟨128, true, (424409/1000000)⟩, ⟨249, true, (45059/100000)⟩, ⟨245, true, (91293/250000)⟩, ⟨123, true, (282507/1000000)⟩, ⟨235, true, (179033/500000)⟩, ⟨58, true, (219411/500000)⟩, ⟨14, true, (353673/1000000)⟩, ⟨39, true, (53883/125000)⟩, ⟨38, true, (186529/500000)⟩, ⟨37, true, (173243/500000)⟩, ⟨34, true, (91279/200000)⟩, ⟨29, true, (19957/62500)⟩, ⟨28, true, (316981/1000000)⟩, ⟨137, true, (197711/1000000)⟩, ⟨157, true, (166083/1000000)⟩, ⟨347, true, (167971/1000000)⟩, ⟨279, true, (89209/500000)⟩, ⟨256, true, (136127/1000000)⟩, ⟨69, true, (2083/15625)⟩, ⟨17, true, (167673/1000000)⟩, ⟨78, true, (179733/1000000)⟩, ⟨46, true, (16869/125000)⟩, ⟨237, true, (86033/500000)⟩, ⟨268, true, (130981/1000000)⟩, ⟨236, true, (96507/1000000)⟩, ⟨149, true, (82823/500000)⟩, ⟨259, true, (19729/100000)⟩, ⟨57, true, (166089/1000000)⟩, ⟨59, true, (123739/1000000)⟩, ⟨345, true, (19801/125000)⟩, ⟨247, true, (44793/250000)⟩, ⟨248, true, (126401/1000000)⟩, ⟨48, true, (1969/10000)⟩, ⟨138, true, (143239/500000)⟩, ⟨358, true, (39281/250000)⟩, ⟨246, true, (195557/1000000)⟩, ⟨56, true, (46149/250000)⟩, ⟨568, true, (324669/1000000)⟩, ⟨469, true, (82231/250000)⟩, ⟨148, true, (299549/1000000)⟩, ⟨359, true, (299933/1000000)⟩, ⟨124, true, (179261/250000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨478, true, (113549/1000000)⟩, ⟨579, true, (113933/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨235, false, (687619/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 27, 28, 29, 30, 31, 32, 34, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 70, 71, 75, 77, 78, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [46, 55], ⟨489, true, (125611/1000000)⟩⟩, ⟨.polynomial 95, [37], ⟨135, false, (105199/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 32, 99, 104, 15, 50, 48], ⟨146, true, (193227/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 33, 100, 105, 102, 40, 53], ⟨467, true, (22357/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,5, false⟩, [80, 97, 29, 106, 82, 39], ⟨56, false, (171999/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [81, 98, 30, 107, 22, 7, 10], ⟨346, true, (118259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 99, 31, 108, 55, 17, 53], ⟨356, true, (397417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [83, 100, 32, 109, 23, 36, 95], ⟨367, true, (82529/500000)⟩⟩]
def state23 : List Endpoint := [⟨367, true, (82529/500000)⟩, ⟨356, true, (397417/1000000)⟩, ⟨346, true, (118259/500000)⟩, ⟨56, false, (171999/500000)⟩, ⟨467, true, (22357/200000)⟩, ⟨146, true, (193227/500000)⟩, ⟨135, false, (105199/125000)⟩, ⟨489, true, (125611/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [84, 101, 33, 110, 42, 103, 59], ⟨567, true, (111469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [83, 2, 52, 109, 24, 50], ⟨368, true, (19349/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [83, 99, 108, 110, 49, 102, 56], ⟨468, true, (150841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 1, 108, 111, 60, 23], ⟨56, true, (190007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 2, 109, 112, 86, 53], ⟨356, false, (107617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [85, 3, 110, 113, 16, 104, 17], ⟨156, true, (119989/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [86, 4, 111, 114, 49, 61, 14], ⟨569, true, (154081/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [85, 101, 49, 114, 112, 4, 59], ⟨678, true, (70879/500000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (70879/500000)⟩, ⟨569, true, (154081/1000000)⟩, ⟨156, true, (119989/500000)⟩, ⟨356, false, (107617/200000)⟩, ⟨56, true, (190007/1000000)⟩, ⟨468, true, (150841/1000000)⟩, ⟨368, true, (19349/100000)⟩, ⟨567, true, (111469/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [85, 99, 42, 115, 35, 54, 23], ⟨278, true, (50757/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [86, 100, 43, 116, 32, 109, 57], ⟨378, true, (83633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [84, 108, 113, 47, 36, 32, 53], ⟨79, true, (38351/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [84, 105, 114, 56, 112, 64, 4], ⟨679, true, (71447/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [84, 17, 114, 62, 84], ⟨246, false, (346867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [85, 18, 115, 63, 30, 83], ⟨256, false, (277933/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [86, 19, 116, 64, 28, 54], ⟨169, true, (18763/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [83, 0, 116, 117, 71, 31], ⟨246, true, (50267/250000)⟩⟩]
def state25 : List Endpoint := [⟨246, true, (50267/250000)⟩, ⟨169, true, (18763/100000)⟩, ⟨256, false, (277933/1000000)⟩, ⟨246, false, (346867/1000000)⟩, ⟨679, true, (71447/500000)⟩, ⟨79, true, (38351/200000)⟩, ⟨378, true, (83633/500000)⟩, ⟨278, true, (50757/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨246, true, (50267/250000)⟩, ⟨169, true, (18763/100000)⟩, ⟨256, false, (277933/1000000)⟩, ⟨246, false, (346867/1000000)⟩, ⟨679, true, (71447/500000)⟩, ⟨79, true, (38351/200000)⟩, ⟨378, true, (83633/500000)⟩, ⟨278, true, (50757/250000)⟩, ⟨678, true, (70879/500000)⟩, ⟨156, true, (119989/500000)⟩, ⟨356, false, (107617/200000)⟩, ⟨56, true, (190007/1000000)⟩, ⟨368, true, (19349/100000)⟩, ⟨567, true, (111469/1000000)⟩, ⟨367, true, (82529/500000)⟩, ⟨356, true, (397417/1000000)⟩, ⟨346, true, (118259/500000)⟩, ⟨56, false, (171999/500000)⟩, ⟨467, true, (22357/200000)⟩, ⟨146, true, (193227/500000)⟩, ⟨135, false, (105199/125000)⟩, ⟨489, true, (125611/1000000)⟩, ⟨179, true, (20771/125000)⟩, ⟨15, true, (33197/250000)⟩, ⟨129, true, (90333/250000)⟩, ⟨123, true, (282507/1000000)⟩, ⟨235, true, (179033/500000)⟩, ⟨14, true, (353673/1000000)⟩, ⟨38, true, (186529/500000)⟩, ⟨137, true, (197711/1000000)⟩, ⟨157, true, (166083/1000000)⟩, ⟨347, true, (167971/1000000)⟩, ⟨279, true, (89209/500000)⟩, ⟨256, true, (136127/1000000)⟩, ⟨78, true, (179733/1000000)⟩, ⟨46, true, (16869/125000)⟩, ⟨236, true, (96507/1000000)⟩, ⟨149, true, (82823/500000)⟩, ⟨259, true, (19729/100000)⟩, ⟨345, true, (19801/125000)⟩, ⟨248, true, (126401/1000000)⟩, ⟨469, true, (82231/250000)⟩, ⟨148, true, (299549/1000000)⟩, ⟨359, true, (299933/1000000)⟩, ⟨124, true, (179261/250000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 34, 35, 37, 39, 44, 45, 46, 47, 48, 51, 52, 55, 56, 57, 60, 62, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [54, 1, 85, 86, 58, 37], ⟨146, false, (513209/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [55, 2, 86, 87, 41, 43, 22], ⟨468, true, (155837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 77, 31, 33, 45, 78, 75], ⟨579, true, (116289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 77, 83, 34, 28, 47, 27], ⟨127, true, (365691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [56, 78, 84, 35, 40, 4, 89], ⟨267, true, (3409/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 79, 85, 36, 86, 24, 6], ⟨167, true, (79979/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [26, 36, 35, 88, 90, 83, 48], ⟨478, true, (7239/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 20, 21, 89, 52, 18], ⟨57, true, (90257/500000)⟩⟩]
def state26 : List Endpoint := [⟨57, true, (90257/500000)⟩, ⟨478, true, (7239/62500)⟩, ⟨167, true, (79979/500000)⟩, ⟨267, true, (3409/31250)⟩, ⟨127, true, (365691/1000000)⟩, ⟨579, true, (116289/1000000)⟩, ⟨468, true, (155837/1000000)⟩, ⟨146, false, (513209/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [18, 21, 22, 90, 36, 68, 97], ⟨78, false, (18981/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [19, 22, 23, 91, 19], ⟨367, false, (20851/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 4, 28, 85, 54, 10], ⟨247, true, (192619/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 5, 29, 86, 68, 35, 96], ⟨279, false, (370521/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [11, 6, 30, 87, 49, 53], ⟨479, true, (19137/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 7, 31, 88, 12], ⟨167, false, (38553/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 85, 86, 44, 25, 104, 103], ⟨67, true, (26481/250000)⟩⟩, ⟨.polynomial 65, [0, 28], ⟨35, true, (724243/1000000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (724243/1000000)⟩, ⟨67, true, (26481/250000)⟩, ⟨167, false, (38553/125000)⟩, ⟨479, true, (19137/200000)⟩, ⟨279, false, (370521/1000000)⟩, ⟨247, true, (192619/1000000)⟩, ⟨367, false, (20851/62500)⟩, ⟨78, false, (18981/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 66, [11, 34], ⟨124, true, (727723/1000000)⟩⟩, ⟨.polynomial 67, [111, 52, 17], ⟨24, true, (21451/50000)⟩⟩, ⟨.polynomial 68, [112, 29, 51], ⟨25, true, (209567/500000)⟩⟩, ⟨.polynomial 69, [113, 4, 14], ⟨27, true, (77003/250000)⟩⟩, ⟨.polynomial 0, [112, 55, 36], ⟨34, true, (46447/100000)⟩⟩, ⟨.polynomial 96, [113, 6, 35], ⟨37, true, (181991/500000)⟩⟩, ⟨.polynomial 1, [114, 111, 34], ⟨38, true, (37949/100000)⟩⟩, ⟨.polynomial 72, [114, 28, 10], ⟨49, true, (9511/25000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (9511/25000)⟩, ⟨38, true, (37949/100000)⟩, ⟨37, true, (181991/500000)⟩, ⟨34, true, (46447/100000)⟩, ⟨27, true, (77003/250000)⟩, ⟨25, true, (209567/500000)⟩, ⟨24, true, (21451/50000)⟩, ⟨124, true, (727723/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 73, [16, 58, 96], ⟨58, true, (453247/1000000)⟩⟩, ⟨.polynomial 3, [83, 21, 100], ⟨247, false, (36763/100000)⟩⟩, ⟨.polynomial 74, [15, 58, 13], ⟨249, true, (233361/500000)⟩⟩, ⟨.polynomial 75, [60, 113, 36], ⟨125, true, (93821/200000)⟩⟩, ⟨.polynomial 76, [115, 35, 100], ⟨258, true, (97257/250000)⟩⟩, ⟨.polynomial 4, [115, 114, 30], ⟨129, true, (37363/100000)⟩⟩, ⟨.polynomial 77, [112, 110, 27], ⟨359, true, (302289/1000000)⟩⟩, ⟨.polynomial 97, [109, 49, 44], ⟨456, true, (158127/500000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (158127/500000)⟩, ⟨359, true, (302289/1000000)⟩, ⟨129, true, (37363/100000)⟩, ⟨258, true, (97257/250000)⟩, ⟨125, true, (93821/200000)⟩, ⟨249, true, (233361/500000)⟩, ⟨247, false, (36763/100000)⟩, ⟨58, true, (453247/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [107, 25, 103], ⟨148, true, (4716/15625)⟩⟩, ⟨.polynomial 79, [51, 20, 37], ⟨469, true, (87591/250000)⟩⟩, ⟨.polynomial 80, [47, 106, 42], ⟨568, true, (346227/1000000)⟩⟩, ⟨.polynomial 6, [19, 124, 127, 10, 100], ⟨56, true, (38853/200000)⟩⟩, ⟨.polynomial 7, [61, 76, 124, 19, 91], ⟨234, true, (16407/125000)⟩⟩, ⟨.polynomial 98, [63, 7, 62, 75, 93], ⟨239, true, (49873/200000)⟩⟩, ⟨.polynomial 8, [21, 123, 11, 124, 92], ⟨246, true, (41137/200000)⟩⟩, ⟨.polynomial 10, [23, 123, 16, 78, 106], ⟨358, true, (164527/1000000)⟩⟩]
def state30 : List Endpoint := [⟨358, true, (164527/1000000)⟩, ⟨246, true, (41137/200000)⟩, ⟨239, true, (49873/200000)⟩, ⟨234, true, (16407/125000)⟩, ⟨56, true, (38853/200000)⟩, ⟨568, true, (346227/1000000)⟩, ⟨469, true, (87591/250000)⟩, ⟨148, true, (4716/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨358, true, (164527/1000000)⟩, ⟨246, true, (41137/200000)⟩, ⟨239, true, (49873/200000)⟩, ⟨234, true, (16407/125000)⟩, ⟨56, true, (38853/200000)⟩, ⟨568, true, (346227/1000000)⟩, ⟨469, true, (87591/250000)⟩, ⟨148, true, (4716/15625)⟩, ⟨456, true, (158127/500000)⟩, ⟨359, true, (302289/1000000)⟩, ⟨129, true, (37363/100000)⟩, ⟨258, true, (97257/250000)⟩, ⟨125, true, (93821/200000)⟩, ⟨249, true, (233361/500000)⟩, ⟨247, false, (36763/100000)⟩, ⟨49, true, (9511/25000)⟩, ⟨38, true, (37949/100000)⟩, ⟨37, true, (181991/500000)⟩, ⟨34, true, (46447/100000)⟩, ⟨27, true, (77003/250000)⟩, ⟨25, true, (209567/500000)⟩, ⟨24, true, (21451/50000)⟩, ⟨124, true, (727723/1000000)⟩, ⟨35, true, (724243/1000000)⟩, ⟨67, true, (26481/250000)⟩, ⟨167, false, (38553/125000)⟩, ⟨279, false, (370521/1000000)⟩, ⟨367, false, (20851/62500)⟩, ⟨78, false, (18981/50000)⟩, ⟨478, true, (7239/62500)⟩, ⟨127, true, (365691/1000000)⟩, ⟨579, true, (116289/1000000)⟩, ⟨468, true, (155837/1000000)⟩, ⟨146, false, (513209/1000000)⟩, ⟨256, false, (277933/1000000)⟩, ⟨246, false, (346867/1000000)⟩, ⟨679, true, (71447/500000)⟩, ⟨378, true, (83633/500000)⟩, ⟨678, true, (70879/500000)⟩, ⟨156, true, (119989/500000)⟩, ⟨356, false, (107617/200000)⟩, ⟨567, true, (111469/1000000)⟩, ⟨356, true, (397417/1000000)⟩, ⟨56, false, (171999/500000)⟩, ⟨467, true, (22357/200000)⟩, ⟨146, true, (193227/500000)⟩, ⟨135, false, (105199/125000)⟩, ⟨179, true, (20771/125000)⟩, ⟨15, true, (33197/250000)⟩, ⟨235, true, (179033/500000)⟩, ⟨14, true, (353673/1000000)⟩, ⟨256, true, (136127/1000000)⟩, ⟨46, true, (16869/125000)⟩, ⟨248, true, (126401/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 33, 36, 37, 38, 39, 42, 43, 44, 46, 48, 49, 50, 53, 55, 57, 58, 59, 60, 62, 63, 66, 67, 73, 75, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 99, [21, 7, 50, 53, 66], ⟨48, true, (42161/200000)⟩⟩, ⟨.polynomial 14, [4, 8, 23, 90, 62], ⟨248, true, (25969/200000)⟩⟩, ⟨.polynomial 82, [24, 46, 3, 83, 35], ⟨247, true, (97891/500000)⟩⟩, ⟨.polynomial 100, [87, 47, 11, 84, 36], ⟨457, true, (95139/1000000)⟩⟩, ⟨.polynomial 16, [27, 84, 52, 13, 50], ⟨59, true, (7983/62500)⟩⟩, ⟨.polynomial 84, [28, 46, 9, 92, 45], ⟨57, true, (183609/1000000)⟩⟩, ⟨.polynomial 17, [55, 86, 18, 15, 52], ⟨259, true, (3251/15625)⟩⟩, ⟨.polynomial 20, [29, 87, 17, 91, 71], ⟨149, true, (174431/1000000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (174431/1000000)⟩, ⟨259, true, (3251/15625)⟩, ⟨57, true, (183609/1000000)⟩, ⟨59, true, (7983/62500)⟩, ⟨457, true, (95139/1000000)⟩, ⟨247, true, (97891/500000)⟩, ⟨248, true, (25969/200000)⟩, ⟨48, true, (42161/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 101, [104, 53, 60, 94, 63], ⟨16, true, (19251/200000)⟩⟩, ⟨.polynomial 85, [105, 14, 103, 51, 52], ⟨368, true, (50261/250000)⟩⟩, ⟨.polynomial 86, [61, 96, 101, 52, 64], ⟨236, true, (25723/250000)⟩⟩, ⟨.polynomial 102, [102, 17, 101, 56, 46], ⟨169, true, (197551/1000000)⟩⟩, ⟨.polynomial 21, [31, 93, 107, 42, 26], ⟨17, true, (170427/1000000)⟩⟩, ⟨.polynomial 103, [100, 51, 50, 54, 40], ⟨578, true, (23851/250000)⟩⟩, ⟨.polynomial 104, [95, 50, 58, 61, 39], ⟨479, true, (103313/1000000)⟩⟩, ⟨.polynomial 87, [37, 31, 22, 115, 13, 112, 90], ⟨128, true, (5493/12500)⟩⟩]
def state32 : List Endpoint := [⟨128, true, (5493/12500)⟩, ⟨479, true, (103313/1000000)⟩, ⟨578, true, (23851/250000)⟩, ⟨17, true, (170427/1000000)⟩, ⟨169, true, (197551/1000000)⟩, ⟨236, true, (25723/250000)⟩, ⟨368, true, (50261/250000)⟩, ⟨16, true, (19251/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 88, [67, 32, 21, 116, 27, 112, 90], ⟨268, true, (142603/1000000)⟩⟩, ⟨.polynomial 22, [66, 112, 104, 38, 109, 35, 88], ⟨237, true, (182177/1000000)⟩⟩, ⟨.polynomial 24, [40, 112, 25, 116, 16, 9, 81], ⟨46, true, (5497/40000)⟩⟩, ⟨.polynomial 25, [26, 38, 3, 114, 17, 6, 85], ⟨78, true, (188743/1000000)⟩⟩, ⟨.polynomial 105, [103, 37, 20, 115, 109, 14, 48], ⟨345, true, (34891/200000)⟩⟩, ⟨.polynomial 106, [63, 1, 62, 37, 108, 115, 89], ⟨367, true, (41279/250000)⟩⟩, ⟨.polynomial 27, [72, 114, 103, 42, 117, 34, 89], ⟨17, true, (43809/250000)⟩⟩, ⟨.polynomial 28, [4, 33, 29, 122, 38, 114, 89], ⟨69, true, (36097/250000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (36097/250000)⟩, ⟨17, true, (43809/250000)⟩, ⟨367, true, (41279/250000)⟩, ⟨345, true, (34891/200000)⟩, ⟨78, true, (188743/1000000)⟩, ⟨46, true, (5497/40000)⟩, ⟨237, true, (182177/1000000)⟩, ⟨268, true, (142603/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨69, true, (36097/250000)⟩, ⟨17, true, (43809/250000)⟩, ⟨367, true, (41279/250000)⟩, ⟨345, true, (34891/200000)⟩, ⟨78, true, (188743/1000000)⟩, ⟨46, true, (5497/40000)⟩, ⟨237, true, (182177/1000000)⟩, ⟨268, true, (142603/1000000)⟩, ⟨479, true, (103313/1000000)⟩, ⟨578, true, (23851/250000)⟩, ⟨169, true, (197551/1000000)⟩, ⟨236, true, (25723/250000)⟩, ⟨368, true, (50261/250000)⟩, ⟨16, true, (19251/200000)⟩, ⟨149, true, (174431/1000000)⟩, ⟨259, true, (3251/15625)⟩, ⟨57, true, (183609/1000000)⟩, ⟨59, true, (7983/62500)⟩, ⟨457, true, (95139/1000000)⟩, ⟨247, true, (97891/500000)⟩, ⟨248, true, (25969/200000)⟩, ⟨48, true, (42161/200000)⟩, ⟨358, true, (164527/1000000)⟩, ⟨246, true, (41137/200000)⟩, ⟨239, true, (49873/200000)⟩, ⟨56, true, (38853/200000)⟩, ⟨148, true, (4716/15625)⟩, ⟨359, true, (302289/1000000)⟩, ⟨129, true, (37363/100000)⟩, ⟨249, true, (233361/500000)⟩, ⟨38, true, (37949/100000)⟩, ⟨34, true, (46447/100000)⟩, ⟨124, true, (727723/1000000)⟩, ⟨35, true, (724243/1000000)⟩, ⟨67, true, (26481/250000)⟩, ⟨279, false, (370521/1000000)⟩, ⟨478, true, (7239/62500)⟩, ⟨127, true, (365691/1000000)⟩, ⟨579, true, (116289/1000000)⟩, ⟨468, true, (155837/1000000)⟩, ⟨256, false, (277933/1000000)⟩, ⟨679, true, (71447/500000)⟩, ⟨678, true, (70879/500000)⟩, ⟨156, true, (119989/500000)⟩, ⟨567, true, (111469/1000000)⟩, ⟨356, true, (397417/1000000)⟩, ⟨467, true, (22357/200000)⟩, ⟨146, true, (193227/500000)⟩, ⟨135, false, (105199/125000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨189, false, (32671176557/55000000000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 33, 34, 37, 40, 42, 46, 47, 48, 50, 53, 54, 55, 56, 58, 60, 62, 63, 65, 66, 68, 69, 70, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 29, [33, 83, 27, 90, 17, 11, 66], ⟨256, true, (27861/200000)⟩⟩, ⟨.polynomial 107, [82, 84, 75, 12, 28, 85, 41], ⟨139, true, (162017/500000)⟩⟩, ⟨.polynomial 108, [76, 8, 0, 87, 29, 39, 50], ⟨279, true, (18729/100000)⟩⟩, ⟨.polynomial 109, [77, 22, 17, 88, 79, 40, 38], ⟨145, true, (18471/100000)⟩⟩, ⟨.polynomial 31, [35, 87, 9, 28, 93, 33, 74], ⟨346, true, (63827/250000)⟩⟩, ⟨.polynomial 110, [79, 16, 33, 50, 20, 84, 63], ⟨369, true, (9337/40000)⟩⟩, ⟨.polynomial 37, [39, 42, 28, 94, 36, 24, 68], ⟨347, true, (88673/500000)⟩⟩, ⟨.polynomial 38, [39, 45, 21, 92, 35, 25, 66], ⟨157, true, (175871/1000000)⟩⟩]
def state34 : List Endpoint := [⟨157, true, (175871/1000000)⟩, ⟨347, true, (88673/500000)⟩, ⟨369, true, (9337/40000)⟩, ⟨346, true, (63827/250000)⟩, ⟨145, true, (18471/100000)⟩, ⟨279, true, (18729/100000)⟩, ⟨139, true, (162017/500000)⟩, ⟨256, true, (27861/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 111, [90, 21, 29, 87, 38, 55, 77], ⟨168, true, (4523/20000)⟩⟩, ⟨.polynomial 39, [42, 82, 31, 10, 39, 1, 71], ⟨137, true, (8543/40000)⟩⟩, ⟨.polynomial 43, [100, 97, 17], ⟨28, true, (328603/1000000)⟩⟩, ⟨.polynomial 45, [100, 16, 6], ⟨34, true, (485733/1000000)⟩⟩, ⟨.polynomial 112, [80, 28, 92], ⟨37, false, (141287/250000)⟩⟩, ⟨.polynomial 113, [102, 26, 92], ⟨13, true, (56451/200000)⟩⟩, ⟨.polynomial 46, [103, 48, 16], ⟨37, true, (9101/25000)⟩⟩, ⟨.polynomial 47, [104, 102, 27], ⟨38, true, (96761/250000)⟩⟩]
def state35 : List Endpoint := [⟨38, true, (96761/250000)⟩, ⟨37, true, (9101/25000)⟩, ⟨13, true, (56451/200000)⟩, ⟨37, false, (141287/250000)⟩, ⟨34, true, (485733/1000000)⟩, ⟨28, true, (328603/1000000)⟩, ⟨137, true, (8543/40000)⟩, ⟨168, true, (4523/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [105, 16, 10], ⟨39, true, (470813/1000000)⟩⟩, ⟨.polynomial 49, [105, 18, 92], ⟨14, true, (90309/250000)⟩⟩, ⟨.polynomial 51, [34, 22, 27], ⟨58, true, (116939/250000)⟩⟩, ⟨.polynomial 52, [25, 104, 99], ⟨235, true, (368177/1000000)⟩⟩, ⟨.polynomial 92, [31, 104, 99], ⟨123, true, (72223/250000)⟩⟩, ⟨.polynomial 93, [40, 106, 39], ⟨245, true, (383921/1000000)⟩⟩, ⟨.polynomial 114, [82, 41, 97], ⟨127, false, (537539/1000000)⟩⟩, ⟨.polynomial 53, [42, 20, 31], ⟨249, true, (97277/200000)⟩⟩]
def state36 : List Endpoint := [⟨249, true, (97277/200000)⟩, ⟨127, false, (537539/1000000)⟩, ⟨245, true, (383921/1000000)⟩, ⟨123, true, (72223/250000)⟩, ⟨235, true, (368177/1000000)⟩, ⟨58, true, (116939/250000)⟩, ⟨14, true, (90309/250000)⟩, ⟨39, true, (470813/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 115, [23, 108, 67], ⟨125, true, (472283/1000000)⟩⟩, ⟨.polynomial 56, [109, 32, 16], ⟨128, true, (461753/1000000)⟩⟩, ⟨.polynomial 57, [110, 109, 36], ⟨129, true, (383551/1000000)⟩⟩, ⟨.polynomial 116, [45, 73, 71], ⟨456, true, (318393/1000000)⟩⟩, ⟨.polynomial 117, [74, 36, 69], ⟨469, true, (44749/125000)⟩⟩, ⟨.polynomial 118, [73, 38, 71], ⟨568, true, (348631/1000000)⟩⟩, ⟨.polynomial 119, [14, 17], ⟨378, true, (21653/125000)⟩⟩, ⟨.polynomial 60, [13, 96], ⟨15, true, (135627/1000000)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (135627/1000000)⟩, ⟨378, true, (21653/125000)⟩, ⟨568, true, (348631/1000000)⟩, ⟨469, true, (44749/125000)⟩, ⟨456, true, (318393/1000000)⟩, ⟨129, true, (383551/1000000)⟩, ⟨128, true, (461753/1000000)⟩, ⟨125, true, (472283/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 94, [5, 9], ⟨179, true, (45503/250000)⟩⟩, ⟨.polynomial 62, [60, 87], ⟨589, true, (66247/500000)⟩⟩, ⟨.polynomial 63, [60, 86], ⟨489, true, (25313/200000)⟩⟩, ⟨.polynomial 120, [31], ⟨134, false, (81529/100000)⟩⟩, ⟨.polynomial 95, [39], ⟨135, false, (165109/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [108, 44, 124, 127, 19, 69, 63], ⟨146, true, (196413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [109, 45, 125, 128, 126, 57, 74], ⟨467, true, (115109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [109, 122, 39, 129, 72, 19, 66], ⟨356, true, (50659/125000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (50659/125000)⟩, ⟨467, true, (115109/1000000)⟩, ⟨146, true, (196413/500000)⟩, ⟨135, false, (165109/200000)⟩, ⟨134, false, (81529/100000)⟩, ⟨489, true, (25313/200000)⟩, ⟨589, true, (66247/500000)⟩, ⟨179, true, (45503/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨356, true, (50659/125000)⟩, ⟨467, true, (115109/1000000)⟩, ⟨146, true, (196413/500000)⟩, ⟨135, false, (165109/200000)⟩, ⟨134, false, (81529/100000)⟩, ⟨489, true, (25313/200000)⟩, ⟨589, true, (66247/500000)⟩, ⟨179, true, (45503/250000)⟩, ⟨15, true, (135627/1000000)⟩, ⟨378, true, (21653/125000)⟩, ⟨568, true, (348631/1000000)⟩, ⟨469, true, (44749/125000)⟩, ⟨456, true, (318393/1000000)⟩, ⟨129, true, (383551/1000000)⟩, ⟨128, true, (461753/1000000)⟩, ⟨125, true, (472283/1000000)⟩, ⟨249, true, (97277/200000)⟩, ⟨245, true, (383921/1000000)⟩, ⟨123, true, (72223/250000)⟩, ⟨235, true, (368177/1000000)⟩, ⟨58, true, (116939/250000)⟩, ⟨39, true, (470813/1000000)⟩, ⟨38, true, (96761/250000)⟩, ⟨37, true, (9101/25000)⟩, ⟨13, true, (56451/200000)⟩, ⟨34, true, (485733/1000000)⟩, ⟨28, true, (328603/1000000)⟩, ⟨137, true, (8543/40000)⟩, ⟨157, true, (175871/1000000)⟩, ⟨347, true, (88673/500000)⟩, ⟨145, true, (18471/100000)⟩, ⟨279, true, (18729/100000)⟩, ⟨256, true, (27861/200000)⟩, ⟨69, true, (36097/250000)⟩, ⟨17, true, (43809/250000)⟩, ⟨345, true, (34891/200000)⟩, ⟨78, true, (188743/1000000)⟩, ⟨46, true, (5497/40000)⟩, ⟨237, true, (182177/1000000)⟩, ⟨479, true, (103313/1000000)⟩, ⟨236, true, (25723/250000)⟩, ⟨16, true, (19251/200000)⟩, ⟨149, true, (174431/1000000)⟩, ⟨259, true, (3251/15625)⟩, ⟨57, true, (183609/1000000)⟩, ⟨59, true, (7983/62500)⟩, ⟨457, true, (95139/1000000)⟩, ⟨247, true, (97891/500000)⟩, ⟨248, true, (25969/200000)⟩, ⟨358, true, (164527/1000000)⟩, ⟨246, true, (41137/200000)⟩, ⟨56, true, (38853/200000)⟩, ⟨148, true, (4716/15625)⟩, ⟨359, true, (302289/1000000)⟩, ⟨124, true, (727723/1000000)⟩, ⟨35, true, (724243/1000000)⟩, ⟨579, true, (116289/1000000)⟩, ⟨468, true, (155837/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 32, 33, 36, 37, 39, 40, 41, 43, 44, 45, 46, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 72, 73, 78, 79, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 91, 33, 98, 23, 38, 86], ⟨367, true, (542/3125)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 92, 34, 99, 45, 94, 57], ⟨567, true, (57687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [78, 2, 53, 99, 78], ⟨36, false, (12111/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [79, 3, 54, 100, 25, 52], ⟨368, true, (204523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 0, 99, 101, 59, 24], ⟨56, true, (98329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [80, 1, 100, 102, 81, 54], ⟨356, false, (536863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [81, 2, 101, 103, 51, 59, 12], ⟨569, true, (157313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [80, 53, 51, 103, 102, 64, 17], ⟨678, true, (148267/1000000)⟩⟩]
def state39 : List Endpoint := [⟨678, true, (148267/1000000)⟩, ⟨569, true, (157313/1000000)⟩, ⟨356, false, (536863/1000000)⟩, ⟨56, true, (98329/500000)⟩, ⟨368, true, (204523/1000000)⟩, ⟨36, false, (12111/50000)⟩, ⟨567, true, (57687/500000)⟩, ⟨367, true, (542/3125)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [80, 91, 42, 104, 34, 56, 22], ⟨278, true, (213071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [78, 55, 102, 56, 100, 20, 2], ⟨679, true, (74747/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [78, 12, 102, 60, 78], ⟨246, false, (68099/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [79, 13, 103, 61, 28, 77], ⟨256, false, (134981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [80, 14, 104, 62, 27, 42], ⟨156, true, (245307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [81, 15, 105, 63, 26, 55], ⟨169, true, (12623/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [78, 0, 105, 106, 68, 30], ⟨246, true, (209071/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [79, 1, 106, 107, 83, 57], ⟨146, false, (31981/62500)⟩⟩]
def state40 : List Endpoint := [⟨146, false, (31981/62500)⟩, ⟨246, true, (209071/1000000)⟩, ⟨169, true, (12623/62500)⟩, ⟨156, true, (245307/1000000)⟩, ⟨256, false, (134981/500000)⟩, ⟨246, false, (68099/200000)⟩, ⟨679, true, (74747/500000)⟩, ⟨278, true, (213071/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [80, 2, 107, 108, 64, 68, 21], ⟨468, true, (157971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 100, 44, 46, 70, 101, 99], ⟨579, true, (116873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [81, 57, 104, 47, 36, 72, 31], ⟨127, true, (75639/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [82, 58, 105, 48, 59, 4, 110], ⟨267, true, (2783/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [83, 59, 106, 49, 107, 22, 6], ⟨167, true, (83097/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [24, 49, 48, 109, 111, 106, 73], ⟨478, true, (29131/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [16, 20, 21, 110, 98, 19], ⟨37, false, (139251/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 21, 22, 111, 78, 18], ⟨57, true, (189709/1000000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (189709/1000000)⟩, ⟨37, false, (139251/250000)⟩, ⟨478, true, (29131/250000)⟩, ⟨167, true, (83097/500000)⟩, ⟨267, true, (2783/25000)⟩, ⟨127, true, (75639/200000)⟩, ⟨579, true, (116873/1000000)⟩, ⟨468, true, (157971/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [18, 22, 23, 112, 46, 94, 119], ⟨78, false, (9187/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [19, 23, 24, 113, 46, 70, 58], ⟨79, true, (25543/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [20, 24, 25, 114, 20], ⟨367, false, (328489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [21, 25, 26, 115, 76, 37], ⟨578, true, (383/4000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [12, 7, 29, 111, 82, 13], ⟨247, true, (201703/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [13, 8, 30, 112, 96, 42, 120], ⟨279, false, (17847/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [14, 9, 31, 113, 60, 42], ⟨457, true, (99419/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [15, 10, 32, 114, 73, 42], ⟨479, true, (104303/1000000)⟩⟩]
def state42 : List Endpoint := [⟨479, true, (104303/1000000)⟩, ⟨457, true, (99419/1000000)⟩, ⟨279, false, (17847/50000)⟩, ⟨247, true, (201703/1000000)⟩, ⟨578, true, (383/4000)⟩, ⟨367, false, (328489/1000000)⟩, ⟨79, true, (25543/125000)⟩, ⟨78, false, (9187/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨479, true, (104303/1000000)⟩, ⟨457, true, (99419/1000000)⟩, ⟨279, false, (17847/50000)⟩, ⟨247, true, (201703/1000000)⟩, ⟨578, true, (383/4000)⟩, ⟨367, false, (328489/1000000)⟩, ⟨79, true, (25543/125000)⟩, ⟨78, false, (9187/25000)⟩, ⟨57, true, (189709/1000000)⟩, ⟨37, false, (139251/250000)⟩, ⟨478, true, (29131/250000)⟩, ⟨167, true, (83097/500000)⟩, ⟨267, true, (2783/25000)⟩, ⟨127, true, (75639/200000)⟩, ⟨579, true, (116873/1000000)⟩, ⟨468, true, (157971/1000000)⟩, ⟨146, false, (31981/62500)⟩, ⟨246, true, (209071/1000000)⟩, ⟨169, true, (12623/62500)⟩, ⟨156, true, (245307/1000000)⟩, ⟨256, false, (134981/500000)⟩, ⟨246, false, (68099/200000)⟩, ⟨679, true, (74747/500000)⟩, ⟨278, true, (213071/1000000)⟩, ⟨678, true, (148267/1000000)⟩, ⟨356, false, (536863/1000000)⟩, ⟨56, true, (98329/500000)⟩, ⟨368, true, (204523/1000000)⟩, ⟨567, true, (57687/500000)⟩, ⟨367, true, (542/3125)⟩, ⟨356, true, (50659/125000)⟩, ⟨467, true, (115109/1000000)⟩, ⟨146, true, (196413/500000)⟩, ⟨135, false, (165109/200000)⟩, ⟨134, false, (81529/100000)⟩, ⟨179, true, (45503/250000)⟩, ⟨15, true, (135627/1000000)⟩, ⟨378, true, (21653/125000)⟩, ⟨123, true, (72223/250000)⟩, ⟨235, true, (368177/1000000)⟩, ⟨13, true, (56451/200000)⟩, ⟨34, true, (485733/1000000)⟩, ⟨157, true, (175871/1000000)⟩, ⟨145, true, (18471/100000)⟩, ⟨279, true, (18729/100000)⟩, ⟨256, true, (27861/200000)⟩, ⟨345, true, (34891/200000)⟩, ⟨78, true, (188743/1000000)⟩, ⟨46, true, (5497/40000)⟩, ⟨16, true, (19251/200000)⟩, ⟨259, true, (3251/15625)⟩, ⟨248, true, (25969/200000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 50, 51, 56, 57, 60, 62, 63, 64, 67, 68, 69, 73, 75, 80, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [16, 11, 31, 76, 16], ⟨167, false, (303587/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [56, 75, 5, 43, 27, 50, 89], ⟨67, true, (107257/1000000)⟩⟩, ⟨.polynomial 65, [0, 30], ⟨35, true, (729481/1000000)⟩⟩, ⟨.polynomial 66, [15, 34], ⟨124, true, (733279/1000000)⟩⟩, ⟨.polynomial 67, [95, 52, 21], ⟨24, true, (54937/125000)⟩⟩, ⟨.polynomial 69, [96, 3, 17], ⟨27, true, (311577/1000000)⟩⟩, ⟨.polynomial 96, [96, 4, 35], ⟨37, true, (373697/1000000)⟩⟩, ⟨.polynomial 1, [97, 95, 34], ⟨38, true, (390523/1000000)⟩⟩]
def state43 : List Endpoint := [⟨38, true, (390523/1000000)⟩, ⟨37, true, (373697/1000000)⟩, ⟨27, true, (311577/1000000)⟩, ⟨24, true, (54937/125000)⟩, ⟨124, true, (733279/1000000)⟩, ⟨35, true, (729481/1000000)⟩, ⟨67, true, (107257/1000000)⟩, ⟨167, false, (303587/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [97, 14, 8], ⟨49, true, (401647/1000000)⟩⟩, ⟨.polynomial 73, [17, 56, 13], ⟨58, true, (237101/500000)⟩⟩, ⟨.polynomial 3, [72, 23, 86], ⟨247, false, (177563/500000)⟩⟩, ⟨.polynomial 74, [14, 55, 11], ⟨249, true, (30831/62500)⟩⟩, ⟨.polynomial 75, [57, 97, 31], ⟨125, true, (119403/250000)⟩⟩, ⟨.polynomial 76, [99, 36, 17], ⟨258, true, (401821/1000000)⟩⟩, ⟨.polynomial 4, [99, 98, 32], ⟨129, true, (6062/15625)⟩⟩, ⟨.polynomial 77, [96, 94, 29], ⟨359, true, (302873/1000000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (302873/1000000)⟩, ⟨129, true, (6062/15625)⟩, ⟨258, true, (401821/1000000)⟩, ⟨125, true, (119403/250000)⟩, ⟨249, true, (30831/62500)⟩, ⟨247, false, (177563/500000)⟩, ⟨58, true, (237101/500000)⟩, ⟨49, true, (401647/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 97, [17, 47, 44], ⟨456, true, (164951/500000)⟩⟩, ⟨.polynomial 78, [93, 27, 91], ⟨148, true, (75631/250000)⟩⟩, ⟨.polynomial 79, [49, 18, 40], ⟨469, true, (184453/500000)⟩⟩, ⟨.polynomial 80, [47, 23, 43], ⟨568, true, (359391/1000000)⟩⟩, ⟨.polynomial 6, [17, 108, 110, 10, 88], ⟨56, true, (99293/500000)⟩⟩, ⟨.polynomial 7, [59, 72, 108, 17, 80], ⟨234, true, (671/5000)⟩⟩, ⟨.polynomial 98, [61, 7, 60, 72, 82], ⟨239, true, (133517/500000)⟩⟩, ⟨.polynomial 8, [19, 107, 11, 108, 81], ⟨246, true, (105609/500000)⟩⟩]
def state45 : List Endpoint := [⟨246, true, (105609/500000)⟩, ⟨239, true, (133517/500000)⟩, ⟨234, true, (671/5000)⟩, ⟨56, true, (99293/500000)⟩, ⟨568, true, (359391/1000000)⟩, ⟨469, true, (184453/500000)⟩, ⟨148, true, (75631/250000)⟩, ⟨456, true, (164951/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 10, [21, 107, 16, 70, 94], ⟨358, true, (351/2000)⟩⟩, ⟨.polynomial 11, [65, 0, 17, 107, 94], ⟨138, true, (16007/50000)⟩⟩, ⟨.polynomial 14, [4, 8, 22, 109, 60], ⟨248, true, (133441/1000000)⟩⟩, ⟨.polynomial 82, [23, 58, 3, 103, 43], ⟨247, true, (203343/1000000)⟩⟩, ⟨.polynomial 16, [25, 103, 64, 12, 61], ⟨59, true, (4123/31250)⟩⟩, ⟨.polynomial 84, [26, 57, 8, 110, 54], ⟨57, true, (191169/1000000)⟩⟩, ⟨.polynomial 17, [69, 105, 17, 14, 63], ⟨259, true, (2167/10000)⟩⟩, ⟨.polynomial 20, [27, 106, 16, 74, 91], ⟨149, true, (184019/1000000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (184019/1000000)⟩, ⟨259, true, (2167/10000)⟩, ⟨57, true, (191169/1000000)⟩, ⟨59, true, (4123/31250)⟩, ⟨247, true, (203343/1000000)⟩, ⟨248, true, (133441/1000000)⟩, ⟨138, true, (16007/50000)⟩, ⟨358, true, (351/2000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 101, [122, 64, 80, 112, 85], ⟨16, true, (3059/31250)⟩⟩, ⟨.polynomial 86, [78, 113, 118, 63, 85], ⟨236, true, (5251/50000)⟩⟩, ⟨.polynomial 121, [79, 66, 119, 17, 55], ⟨156, true, (250821/1000000)⟩⟩, ⟨.polynomial 102, [120, 16, 119, 67, 56], ⟨169, true, (208053/1000000)⟩⟩, ⟨.polynomial 21, [30, 112, 125, 49, 25], ⟨17, true, (45159/250000)⟩⟩, ⟨.polynomial 103, [118, 61, 74, 65, 42], ⟨578, true, (102817/1000000)⟩⟩, ⟨.polynomial 122, [114, 66, 69, 80, 37], ⟨457, true, (102027/1000000)⟩⟩, ⟨.polynomial 104, [115, 61, 70, 74, 38], ⟨479, true, (114807/1000000)⟩⟩]
def state47 : List Endpoint := [⟨479, true, (114807/1000000)⟩, ⟨457, true, (102027/1000000)⟩, ⟨578, true, (102817/1000000)⟩, ⟨17, true, (45159/250000)⟩, ⟨169, true, (208053/1000000)⟩, ⟨156, true, (250821/1000000)⟩, ⟨236, true, (5251/50000)⟩, ⟨16, true, (3059/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨479, true, (114807/1000000)⟩, ⟨457, true, (102027/1000000)⟩, ⟨578, true, (102817/1000000)⟩, ⟨17, true, (45159/250000)⟩, ⟨169, true, (208053/1000000)⟩, ⟨156, true, (250821/1000000)⟩, ⟨236, true, (5251/50000)⟩, ⟨16, true, (3059/31250)⟩, ⟨149, true, (184019/1000000)⟩, ⟨259, true, (2167/10000)⟩, ⟨57, true, (191169/1000000)⟩, ⟨59, true, (4123/31250)⟩, ⟨247, true, (203343/1000000)⟩, ⟨248, true, (133441/1000000)⟩, ⟨138, true, (16007/50000)⟩, ⟨358, true, (351/2000)⟩, ⟨246, true, (105609/500000)⟩, ⟨239, true, (133517/500000)⟩, ⟨56, true, (99293/500000)⟩, ⟨568, true, (359391/1000000)⟩, ⟨469, true, (184453/500000)⟩, ⟨148, true, (75631/250000)⟩, ⟨359, true, (302873/1000000)⟩, ⟨129, true, (6062/15625)⟩, ⟨258, true, (401821/1000000)⟩, ⟨249, true, (30831/62500)⟩, ⟨49, true, (401647/1000000)⟩, ⟨38, true, (390523/1000000)⟩, ⟨37, true, (373697/1000000)⟩, ⟨24, true, (54937/125000)⟩, ⟨124, true, (733279/1000000)⟩, ⟨35, true, (729481/1000000)⟩, ⟨67, true, (107257/1000000)⟩, ⟨279, false, (17847/50000)⟩, ⟨78, false, (9187/25000)⟩, ⟨37, false, (139251/250000)⟩, ⟨478, true, (29131/250000)⟩, ⟨127, true, (75639/200000)⟩, ⟨579, true, (116873/1000000)⟩, ⟨468, true, (157971/1000000)⟩, ⟨256, false, (134981/500000)⟩, ⟨679, true, (74747/500000)⟩, ⟨678, true, (148267/1000000)⟩, ⟨567, true, (57687/500000)⟩, ⟨356, true, (50659/125000)⟩, ⟨467, true, (115109/1000000)⟩, ⟨135, false, (165109/200000)⟩, ⟨134, false, (81529/100000)⟩, ⟨179, true, (45503/250000)⟩, ⟨15, true, (135627/1000000)⟩, ⟨235, true, (368177/1000000)⟩, ⟨13, true, (56451/200000)⟩, ⟨34, true, (485733/1000000)⟩, ⟨256, true, (27861/200000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 31, 32, 33, 35, 36, 37, 38, 42, 47, 49, 50, 53, 54, 55, 60, 62, 64, 68, 70, 71, 73, 74, 75, 76, 79, 80, 81, 85, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 88, [53, 27, 19, 95, 24, 92, 71], ⟨268, true, (14873/100000)⟩⟩, ⟨.polynomial 22, [51, 92, 84, 30, 89, 53, 69], ⟨237, true, (47067/250000)⟩⟩, ⟨.polynomial 24, [32, 92, 23, 95, 15, 9, 63], ⟨46, true, (138879/1000000)⟩⟩, ⟨.polynomial 105, [83, 31, 18, 94, 88, 13, 37], ⟨345, true, (23421/125000)⟩⟩, ⟨.polynomial 123, [25, 32, 18, 95, 89, 7, 51], ⟨78, true, (48947/250000)⟩⟩, ⟨.polynomial 106, [49, 0, 48, 32, 88, 95, 71], ⟨367, true, (174413/1000000)⟩⟩, ⟨.polynomial 124, [98, 30, 96, 56, 33, 59, 81], ⟨368, true, (5193/25000)⟩⟩, ⟨.polynomial 28, [4, 30, 27, 101, 33, 94, 71], ⟨69, true, (18991/125000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (18991/125000)⟩, ⟨368, true, (5193/25000)⟩, ⟨367, true, (174413/1000000)⟩, ⟨78, true, (48947/250000)⟩, ⟨345, true, (23421/125000)⟩, ⟨46, true, (138879/1000000)⟩, ⟨237, true, (47067/250000)⟩, ⟨268, true, (14873/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 29, [39, 94, 30, 101, 19, 14, 77], ⟨256, true, (28183/200000)⟩⟩, ⟨.polynomial 107, [93, 95, 86, 15, 31, 96, 49], ⟨139, true, (41817/125000)⟩⟩, ⟨.polynomial 108, [87, 8, 0, 98, 32, 47, 56], ⟨279, true, (98823/500000)⟩⟩, ⟨.polynomial 109, [88, 23, 19, 99, 90, 48, 44], ⟨145, true, (24933/125000)⟩⟩, ⟨.polynomial 31, [64, 98, 9, 29, 104, 37, 85], ⟨346, true, (135327/500000)⟩⟩, ⟨.polynomial 37, [44, 49, 28, 104, 40, 14, 79], ⟨347, true, (185051/1000000)⟩⟩, ⟨.polynomial 38, [44, 52, 22, 102, 37, 15, 77], ⟨157, true, (183611/1000000)⟩⟩, ⟨.polynomial 39, [46, 91, 30, 18, 42, 0, 81], ⟨137, true, (112241/500000)⟩⟩]
def state49 : List Endpoint := [⟨137, true, (112241/500000)⟩, ⟨157, true, (183611/1000000)⟩, ⟨347, true, (185051/1000000)⟩, ⟨346, true, (135327/500000)⟩, ⟨145, true, (24933/125000)⟩, ⟨279, true, (98823/500000)⟩, ⟨139, true, (41817/125000)⟩, ⟨256, true, (28183/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 125, [47, 64, 65, 97, 67, 54, 62], ⟨79, true, (21607/100000)⟩⟩, ⟨.polynomial 45, [109, 14, 4], ⟨34, true, (502533/1000000)⟩⟩, ⟨.polynomial 113, [110, 25, 100], ⟨13, true, (17743/62500)⟩⟩, ⟨.polynomial 46, [111, 51, 13], ⟨37, true, (37467/100000)⟩⟩, ⟨.polynomial 47, [112, 110, 13], ⟨38, true, (9843/25000)⟩⟩, ⟨.polynomial 49, [112, 24, 99], ⟨14, true, (91659/250000)⟩⟩, ⟨.polynomial 50, [113, 5, 22], ⟨49, true, (423877/1000000)⟩⟩, ⟨.polynomial 51, [33, 18, 25], ⟨58, true, (244887/500000)⟩⟩]
def state50 : List Endpoint := [⟨58, true, (244887/500000)⟩, ⟨49, true, (423877/1000000)⟩, ⟨14, true, (91659/250000)⟩, ⟨38, true, (9843/25000)⟩, ⟨37, true, (37467/100000)⟩, ⟨13, true, (17743/62500)⟩, ⟨34, true, (502533/1000000)⟩, ⟨79, true, (21607/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨58, true, (244887/500000)⟩, ⟨49, true, (423877/1000000)⟩, ⟨14, true, (91659/250000)⟩, ⟨38, true, (9843/25000)⟩, ⟨37, true, (37467/100000)⟩, ⟨13, true, (17743/62500)⟩, ⟨34, true, (502533/1000000)⟩, ⟨137, true, (112241/500000)⟩, ⟨157, true, (183611/1000000)⟩, ⟨347, true, (185051/1000000)⟩, ⟨145, true, (24933/125000)⟩, ⟨279, true, (98823/500000)⟩, ⟨256, true, (28183/200000)⟩, ⟨69, true, (18991/125000)⟩, ⟨78, true, (48947/250000)⟩, ⟨345, true, (23421/125000)⟩, ⟨46, true, (138879/1000000)⟩, ⟨237, true, (47067/250000)⟩, ⟨268, true, (14873/100000)⟩, ⟨479, true, (114807/1000000)⟩, ⟨457, true, (102027/1000000)⟩, ⟨578, true, (102817/1000000)⟩, ⟨169, true, (208053/1000000)⟩, ⟨156, true, (250821/1000000)⟩, ⟨236, true, (5251/50000)⟩, ⟨16, true, (3059/31250)⟩, ⟨149, true, (184019/1000000)⟩, ⟨259, true, (2167/10000)⟩, ⟨57, true, (191169/1000000)⟩, ⟨59, true, (4123/31250)⟩, ⟨247, true, (203343/1000000)⟩, ⟨248, true, (133441/1000000)⟩, ⟨358, true, (351/2000)⟩, ⟨246, true, (105609/500000)⟩, ⟨56, true, (99293/500000)⟩, ⟨148, true, (75631/250000)⟩, ⟨359, true, (302873/1000000)⟩, ⟨124, true, (733279/1000000)⟩, ⟨35, true, (729481/1000000)⟩, ⟨37, false, (139251/250000)⟩, ⟨478, true, (29131/250000)⟩, ⟨579, true, (116873/1000000)⟩, ⟨468, true, (157971/1000000)⟩, ⟨679, true, (74747/500000)⟩, ⟨678, true, (148267/1000000)⟩, ⟨567, true, (57687/500000)⟩, ⟨467, true, (115109/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 45, 46, 54, 55, 59, 60, 62, 63, 65, 66, 67, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [17, 80, 75], ⟨235, true, (93567/250000)⟩⟩, ⟨.polynomial 92, [25, 80, 75], ⟨123, true, (14551/50000)⟩⟩, ⟨.polynomial 93, [32, 82, 22], ⟨245, true, (39837/100000)⟩⟩, ⟨.polynomial 114, [60, 33, 73], ⟨127, false, (264989/500000)⟩⟩, ⟨.polynomial 53, [34, 15, 23], ⟨249, true, (128949/250000)⟩⟩, ⟨.polynomial 115, [17, 84, 28], ⟨125, true, (7574/15625)⟩⟩, ⟨.polynomial 57, [85, 84, 28], ⟨129, true, (394053/1000000)⟩⟩, ⟨.polynomial 116, [27, 53, 52], ⟨456, true, (33251/100000)⟩⟩]
def state51 : List Endpoint := [⟨456, true, (33251/100000)⟩, ⟨129, true, (394053/1000000)⟩, ⟨125, true, (7574/15625)⟩, ⟨249, true, (128949/250000)⟩, ⟨127, false, (264989/500000)⟩, ⟨245, true, (39837/100000)⟩, ⟨123, true, (14551/50000)⟩, ⟨235, true, (93567/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 117, [54, 27, 51], ⟨469, true, (37941/100000)⟩⟩, ⟨.polynomial 118, [54, 30, 53], ⟨568, true, (183229/500000)⟩⟩, ⟨.polynomial 119, [13, 49], ⟨378, true, (89673/500000)⟩⟩, ⟨.polynomial 60, [13, 72], ⟨15, true, (27531/200000)⟩⟩, ⟨.polynomial 94, [5, 8], ⟨179, true, (47477/250000)⟩⟩, ⟨.polynomial 62, [49, 64], ⟨589, true, (531/4000)⟩⟩, ⟨.polynomial 120, [24], ⟨134, false, (100067/125000)⟩⟩, ⟨.polynomial 95, [30], ⟨135, false, (101579/125000)⟩⟩]
def state52 : List Endpoint := [⟨135, false, (101579/125000)⟩, ⟨134, false, (100067/125000)⟩, ⟨589, true, (531/4000)⟩, ⟨179, true, (47477/250000)⟩, ⟨15, true, (27531/200000)⟩, ⟨378, true, (89673/500000)⟩, ⟨568, true, (183229/500000)⟩, ⟨469, true, (37941/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 34, 98, 101, 18, 53, 51], ⟨146, true, (396393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 35, 99, 102, 100, 47, 57], ⟨467, true, (116563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 96, 31, 103, 56, 17, 54], ⟨356, true, (409587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [85, 97, 32, 104, 23, 36, 92], ⟨367, true, (178903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 98, 33, 105, 48, 100, 61], ⟨567, true, (116973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [85, 2, 55, 105, 85], ⟨36, false, (14599/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [86, 3, 56, 106, 86], ⟨56, false, (33917/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [87, 4, 57, 107, 26, 55], ⟨368, true, (26371/125000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (26371/125000)⟩, ⟨56, false, (33917/100000)⟩, ⟨36, false, (14599/62500)⟩, ⟨567, true, (116973/1000000)⟩, ⟨367, true, (178903/1000000)⟩, ⟨356, true, (409587/1000000)⟩, ⟨467, true, (116563/1000000)⟩, ⟨146, true, (396393/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [87, 0, 106, 108, 62, 24], ⟨56, true, (40231/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [88, 1, 107, 109, 89, 57], ⟨356, false, (535053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [89, 2, 108, 110, 55, 62, 12], ⟨569, true, (160271/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [88, 47, 55, 110, 109, 69, 17], ⟨678, true, (38061/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [86, 48, 108, 58, 106, 19, 1], ⟨679, true, (154167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [86, 12, 108, 62, 86], ⟨246, false, (10529/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [87, 13, 109, 63, 27, 85], ⟨256, false, (53011/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [88, 14, 110, 64, 25, 41], ⟨156, true, (12749/50000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (12749/50000)⟩, ⟨256, false, (53011/200000)⟩, ⟨246, false, (10529/31250)⟩, ⟨679, true, (154167/1000000)⟩, ⟨678, true, (38061/250000)⟩, ⟨569, true, (160271/1000000)⟩, ⟨356, false, (535053/1000000)⟩, ⟨56, true, (40231/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [89, 15, 111, 65, 25, 58], ⟨169, true, (209741/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [86, 0, 111, 112, 70, 28], ⟨246, true, (53773/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [87, 1, 112, 113, 91, 60], ⟨146, false, (102009/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 105, 42, 44, 71, 106, 104], ⟨579, true, (117381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [88, 55, 109, 45, 34, 73, 29], ⟨127, true, (384351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [89, 56, 110, 46, 61, 3, 115], ⟨267, true, (14093/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [90, 57, 111, 47, 112, 21, 5], ⟨167, true, (170241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 47, 46, 114, 116, 111, 74], ⟨478, true, (58489/500000)⟩⟩]
def state55 : List Endpoint := [⟨478, true, (58489/500000)⟩, ⟨167, true, (170241/1000000)⟩, ⟨267, true, (14093/125000)⟩, ⟨127, true, (384351/1000000)⟩, ⟨579, true, (117381/1000000)⟩, ⟨146, false, (102009/200000)⟩, ⟨246, true, (53773/250000)⟩, ⟨169, true, (209741/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨478, true, (58489/500000)⟩, ⟨167, true, (170241/1000000)⟩, ⟨267, true, (14093/125000)⟩, ⟨127, true, (384351/1000000)⟩, ⟨579, true, (117381/1000000)⟩, ⟨146, false, (102009/200000)⟩, ⟨246, true, (53773/250000)⟩, ⟨169, true, (209741/1000000)⟩, ⟨156, true, (12749/50000)⟩, ⟨256, false, (53011/200000)⟩, ⟨246, false, (10529/31250)⟩, ⟨679, true, (154167/1000000)⟩, ⟨678, true, (38061/250000)⟩, ⟨356, false, (535053/1000000)⟩, ⟨56, true, (40231/200000)⟩, ⟨368, true, (26371/125000)⟩, ⟨56, false, (33917/100000)⟩, ⟨36, false, (14599/62500)⟩, ⟨567, true, (116973/1000000)⟩, ⟨367, true, (178903/1000000)⟩, ⟨356, true, (409587/1000000)⟩, ⟨467, true, (116563/1000000)⟩, ⟨146, true, (396393/1000000)⟩, ⟨135, false, (101579/125000)⟩, ⟨134, false, (100067/125000)⟩, ⟨179, true, (47477/250000)⟩, ⟨15, true, (27531/200000)⟩, ⟨378, true, (89673/500000)⟩, ⟨456, true, (33251/100000)⟩, ⟨129, true, (394053/1000000)⟩, ⟨123, true, (14551/50000)⟩, ⟨235, true, (93567/250000)⟩, ⟨49, true, (423877/1000000)⟩, ⟨14, true, (91659/250000)⟩, ⟨38, true, (9843/25000)⟩, ⟨13, true, (17743/62500)⟩, ⟨34, true, (502533/1000000)⟩, ⟨157, true, (183611/1000000)⟩, ⟨145, true, (24933/125000)⟩, ⟨279, true, (98823/500000)⟩, ⟨256, true, (28183/200000)⟩, ⟨78, true, (48947/250000)⟩, ⟨345, true, (23421/125000)⟩, ⟨46, true, (138879/1000000)⟩, ⟨479, true, (114807/1000000)⟩, ⟨578, true, (102817/1000000)⟩, ⟨16, true, (3059/31250)⟩, ⟨259, true, (2167/10000)⟩, ⟨248, true, (133441/1000000)⟩, ⟨124, true, (733279/1000000)⟩, ⟨35, true, (729481/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 38, 39, 41, 42, 43, 45, 46, 48, 50, 51, 52, 54, 55, 56, 59, 61, 65, 67, 71, 77, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [13, 18, 19, 79, 68, 17], ⟨37, false, (69003/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 19, 20, 80, 51, 15], ⟨57, true, (97221/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 20, 21, 81, 36, 65, 88], ⟨78, false, (180623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [16, 21, 22, 82, 16], ⟨367, false, (8127/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 5, 25, 78, 53, 10], ⟨247, true, (103399/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 6, 26, 79, 65, 34, 87], ⟨279, false, (8747/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [11, 7, 27, 80, 44, 34], ⟨457, true, (106213/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 8, 28, 81, 12], ⟨167, false, (150241/500000)⟩⟩]
def state56 : List Endpoint := [⟨167, false, (150241/500000)⟩, ⟨457, true, (106213/1000000)⟩, ⟨279, false, (8747/25000)⟩, ⟨247, true, (103399/500000)⟩, ⟨367, false, (8127/25000)⟩, ⟨78, false, (180623/500000)⟩, ⟨57, true, (97221/500000)⟩, ⟨37, false, (69003/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 80, 53, 45, 22, 54, 94], ⟨67, true, (108129/1000000)⟩⟩, ⟨.polynomial 65, [0, 27], ⟨35, true, (45747/62500)⟩⟩, ⟨.polynomial 66, [12, 31], ⟨124, true, (736157/1000000)⟩⟩, ⟨.polynomial 67, [100, 54, 17], ⟨24, true, (446971/1000000)⟩⟩, ⟨.polynomial 69, [101, 3, 14], ⟨27, true, (313873/1000000)⟩⟩, ⟨.polynomial 96, [101, 4, 32], ⟨37, true, (5938/15625)⟩⟩, ⟨.polynomial 1, [102, 100, 29], ⟨38, true, (49621/125000)⟩⟩, ⟨.polynomial 73, [13, 56, 60], ⟨58, true, (493047/1000000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (493047/1000000)⟩, ⟨38, true, (49621/125000)⟩, ⟨37, true, (5938/15625)⟩, ⟨27, true, (313873/1000000)⟩, ⟨24, true, (446971/1000000)⟩, ⟨124, true, (736157/1000000)⟩, ⟨35, true, (45747/62500)⟩, ⟨67, true, (108129/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 3, [77, 19, 90], ⟨247, false, (34897/100000)⟩⟩, ⟨.polynomial 74, [12, 56, 61], ⟨249, true, (519251/1000000)⟩⟩, ⟨.polynomial 75, [58, 101, 26], ⟨125, true, (97779/200000)⟩⟩, ⟨.polynomial 4, [102, 101, 26], ⟨129, true, (395741/1000000)⟩⟩, ⟨.polynomial 77, [99, 97, 24], ⟨359, true, (303381/1000000)⟩⟩, ⟨.polynomial 97, [14, 42, 39], ⟨456, true, (339749/1000000)⟩⟩, ⟨.polynomial 78, [96, 22, 94], ⟨148, true, (151489/500000)⟩⟩, ⟨.polynomial 79, [44, 67, 34], ⟨469, true, (385537/1000000)⟩⟩]
def state58 : List Endpoint := [⟨469, true, (385537/1000000)⟩, ⟨148, true, (151489/500000)⟩, ⟨456, true, (339749/1000000)⟩, ⟨359, true, (303381/1000000)⟩, ⟨129, true, (395741/1000000)⟩, ⟨125, true, (97779/200000)⟩, ⟨249, true, (519251/1000000)⟩, ⟨247, false, (34897/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 80, [42, 69, 36], ⟨568, true, (186017/500000)⟩⟩, ⟨.polynomial 6, [15, 111, 113, 9, 92], ⟨56, true, (202103/1000000)⟩⟩, ⟨.polynomial 7, [56, 74, 111, 15, 84], ⟨234, true, (136219/1000000)⟩⟩, ⟨.polynomial 98, [58, 7, 57, 74, 86], ⟨239, true, (277861/1000000)⟩⟩, ⟨.polynomial 8, [17, 110, 10, 111, 85], ⟨246, true, (216183/1000000)⟩⟩, ⟨.polynomial 10, [19, 110, 14, 71, 98], ⟨358, true, (22983/125000)⟩⟩, ⟨.polynomial 11, [65, 0, 15, 110, 98], ⟨138, true, (327613/1000000)⟩⟩, ⟨.polynomial 13, [67, 8, 64, 112, 55], ⟨48, true, (116393/500000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (116393/500000)⟩, ⟨138, true, (327613/1000000)⟩, ⟨358, true, (22983/125000)⟩, ⟨246, true, (216183/1000000)⟩, ⟨239, true, (277861/1000000)⟩, ⟨234, true, (136219/1000000)⟩, ⟨56, true, (202103/1000000)⟩, ⟨568, true, (186017/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 14, [5, 9, 21, 113, 56], ⟨248, true, (5483/40000)⟩⟩, ⟨.polynomial 82, [22, 54, 4, 107, 38], ⟨247, true, (41531/200000)⟩⟩, ⟨.polynomial 100, [72, 55, 12, 108, 39], ⟨457, true, (107533/1000000)⟩⟩, ⟨.polynomial 16, [25, 108, 61, 14, 58], ⟨59, true, (135157/1000000)⟩⟩, ⟨.polynomial 84, [26, 54, 10, 115, 49], ⟨57, true, (195147/1000000)⟩⟩, ⟨.polynomial 17, [68, 110, 18, 16, 60], ⟨259, true, (28169/125000)⟩⟩, ⟨.polynomial 20, [27, 111, 18, 76, 97], ⟨149, true, (193943/1000000)⟩⟩, ⟨.polynomial 101, [127, 61, 82, 117, 91], ⟨16, true, (19763/200000)⟩⟩]
def state60 : List Endpoint := [⟨16, true, (19763/200000)⟩, ⟨149, true, (193943/1000000)⟩, ⟨259, true, (28169/125000)⟩, ⟨57, true, (195147/1000000)⟩, ⟨59, true, (135157/1000000)⟩, ⟨457, true, (107533/1000000)⟩, ⟨247, true, (41531/200000)⟩, ⟨248, true, (5483/40000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨16, true, (19763/200000)⟩, ⟨149, true, (193943/1000000)⟩, ⟨259, true, (28169/125000)⟩, ⟨57, true, (195147/1000000)⟩, ⟨59, true, (135157/1000000)⟩, ⟨457, true, (107533/1000000)⟩, ⟨247, true, (41531/200000)⟩, ⟨248, true, (5483/40000)⟩, ⟨48, true, (116393/500000)⟩, ⟨138, true, (327613/1000000)⟩, ⟨358, true, (22983/125000)⟩, ⟨246, true, (216183/1000000)⟩, ⟨239, true, (277861/1000000)⟩, ⟨56, true, (202103/1000000)⟩, ⟨568, true, (186017/500000)⟩, ⟨469, true, (385537/1000000)⟩, ⟨148, true, (151489/500000)⟩, ⟨456, true, (339749/1000000)⟩, ⟨359, true, (303381/1000000)⟩, ⟨129, true, (395741/1000000)⟩, ⟨249, true, (519251/1000000)⟩, ⟨247, false, (34897/100000)⟩, ⟨38, true, (49621/125000)⟩, ⟨37, true, (5938/15625)⟩, ⟨27, true, (313873/1000000)⟩, ⟨24, true, (446971/1000000)⟩, ⟨124, true, (736157/1000000)⟩, ⟨35, true, (45747/62500)⟩, ⟨67, true, (108129/1000000)⟩, ⟨167, false, (150241/500000)⟩, ⟨279, false, (8747/25000)⟩, ⟨367, false, (8127/25000)⟩, ⟨78, false, (180623/500000)⟩, ⟨37, false, (69003/125000)⟩, ⟨478, true, (58489/500000)⟩, ⟨127, true, (384351/1000000)⟩, ⟨579, true, (117381/1000000)⟩, ⟨256, false, (53011/200000)⟩, ⟨246, false, (10529/31250)⟩, ⟨679, true, (154167/1000000)⟩, ⟨678, true, (38061/250000)⟩, ⟨56, false, (33917/100000)⟩, ⟨567, true, (116973/1000000)⟩, ⟨356, true, (409587/1000000)⟩, ⟨467, true, (116563/1000000)⟩, ⟨146, true, (396393/1000000)⟩, ⟨135, false, (101579/125000)⟩, ⟨134, false, (100067/125000)⟩, ⟨179, true, (47477/250000)⟩, ⟨15, true, (27531/200000)⟩, ⟨378, true, (89673/500000)⟩, ⟨235, true, (93567/250000)⟩, ⟨49, true, (423877/1000000)⟩, ⟨13, true, (17743/62500)⟩, ⟨34, true, (502533/1000000)⟩, ⟨256, true, (28183/200000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 40, 43, 44, 49, 50, 51, 52, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 71, 72, 75, 76, 80, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 85, [93, 14, 91, 43, 41], ⟨368, true, (214319/1000000)⟩⟩, ⟨.polynomial 86, [56, 84, 89, 44, 57], ⟨236, true, (106163/1000000)⟩⟩, ⟨.polynomial 121, [57, 47, 90, 19, 40], ⟨156, true, (259563/1000000)⟩⟩, ⟨.polynomial 102, [91, 18, 90, 48, 41], ⟨169, true, (21583/100000)⟩⟩, ⟨.polynomial 21, [28, 83, 96, 39, 25], ⟨17, true, (7443/40000)⟩⟩, ⟨.polynomial 103, [89, 45, 55, 47, 36], ⟨578, true, (13511/125000)⟩⟩, ⟨.polynomial 104, [85, 45, 50, 54, 35], ⟨479, true, (15173/125000)⟩⟩, ⟨.polynomial 22, [58, 99, 91, 32, 96, 61, 77], ⟨237, true, (12043/62500)⟩⟩]
def state61 : List Endpoint := [⟨237, true, (12043/62500)⟩, ⟨479, true, (15173/125000)⟩, ⟨578, true, (13511/125000)⟩, ⟨17, true, (7443/40000)⟩, ⟨169, true, (21583/100000)⟩, ⟨156, true, (259563/1000000)⟩, ⟨236, true, (106163/1000000)⟩, ⟨368, true, (214319/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 24, [34, 99, 24, 102, 15, 8, 71], ⟨46, true, (69943/500000)⟩⟩, ⟨.polynomial 105, [90, 32, 19, 101, 95, 12, 41], ⟨345, true, (195409/1000000)⟩⟩, ⟨.polynomial 123, [26, 33, 19, 102, 96, 5, 57], ⟨78, true, (101753/500000)⟩⟩, ⟨.polynomial 106, [54, 0, 53, 33, 95, 102, 79], ⟨367, true, (181471/1000000)⟩⟩, ⟨.polynomial 28, [3, 31, 27, 107, 64, 100, 78], ⟨69, true, (158091/1000000)⟩⟩, ⟨.polynomial 126, [99, 107, 21, 11, 35, 24, 87], ⟨268, true, (38457/250000)⟩⟩, ⟨.polynomial 29, [41, 101, 32, 108, 18, 12, 85], ⟨256, true, (141903/1000000)⟩⟩, ⟨.polynomial 107, [100, 102, 93, 13, 33, 103, 52], ⟨139, true, (85327/250000)⟩⟩]
def state62 : List Endpoint := [⟨139, true, (85327/250000)⟩, ⟨256, true, (141903/1000000)⟩, ⟨268, true, (38457/250000)⟩, ⟨69, true, (158091/1000000)⟩, ⟨367, true, (181471/1000000)⟩, ⟨78, true, (101753/500000)⟩, ⟨345, true, (195409/1000000)⟩, ⟨46, true, (69943/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 108, [94, 8, 0, 105, 34, 51, 62], ⟨279, true, (102301/500000)⟩⟩, ⟨.polynomial 109, [95, 23, 18, 106, 97, 52, 47], ⟨145, true, (208909/1000000)⟩⟩, ⟨.polynomial 31, [72, 105, 9, 30, 111, 38, 93], ⟨346, true, (282819/1000000)⟩⟩, ⟨.polynomial 127, [64, 2, 63, 38, 98, 106, 84], ⟨167, true, (175207/1000000)⟩⟩, ⟨.polynomial 37, [47, 54, 30, 112, 42, 25, 88], ⟨347, true, (190611/1000000)⟩⟩, ⟨.polynomial 38, [47, 57, 22, 110, 40, 26, 86], ⟨157, true, (189549/1000000)⟩⟩, ⟨.polynomial 39, [49, 99, 32, 17, 44, 0, 90], ⟨137, true, (58179/250000)⟩⟩, ⟨.polynomial 125, [50, 71, 72, 105, 76, 59, 69], ⟨79, true, (227813/1000000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (227813/1000000)⟩, ⟨137, true, (58179/250000)⟩, ⟨157, true, (189549/1000000)⟩, ⟨347, true, (190611/1000000)⟩, ⟨167, true, (175207/1000000)⟩, ⟨346, true, (282819/1000000)⟩, ⟨145, true, (208909/1000000)⟩, ⟨279, true, (102301/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨79, true, (227813/1000000)⟩, ⟨137, true, (58179/250000)⟩, ⟨157, true, (189549/1000000)⟩, ⟨347, true, (190611/1000000)⟩, ⟨167, true, (175207/1000000)⟩, ⟨346, true, (282819/1000000)⟩, ⟨145, true, (208909/1000000)⟩, ⟨279, true, (102301/500000)⟩, ⟨139, true, (85327/250000)⟩, ⟨256, true, (141903/1000000)⟩, ⟨268, true, (38457/250000)⟩, ⟨69, true, (158091/1000000)⟩, ⟨367, true, (181471/1000000)⟩, ⟨78, true, (101753/500000)⟩, ⟨345, true, (195409/1000000)⟩, ⟨46, true, (69943/500000)⟩, ⟨237, true, (12043/62500)⟩, ⟨479, true, (15173/125000)⟩, ⟨578, true, (13511/125000)⟩, ⟨17, true, (7443/40000)⟩, ⟨169, true, (21583/100000)⟩, ⟨156, true, (259563/1000000)⟩, ⟨236, true, (106163/1000000)⟩, ⟨368, true, (214319/1000000)⟩, ⟨16, true, (19763/200000)⟩, ⟨149, true, (193943/1000000)⟩, ⟨259, true, (28169/125000)⟩, ⟨57, true, (195147/1000000)⟩, ⟨59, true, (135157/1000000)⟩, ⟨457, true, (107533/1000000)⟩, ⟨247, true, (41531/200000)⟩, ⟨248, true, (5483/40000)⟩, ⟨48, true, (116393/500000)⟩, ⟨358, true, (22983/125000)⟩, ⟨246, true, (216183/1000000)⟩, ⟨56, true, (202103/1000000)⟩, ⟨148, true, (151489/500000)⟩, ⟨359, true, (303381/1000000)⟩, ⟨124, true, (736157/1000000)⟩, ⟨35, true, (45747/62500)⟩, ⟨67, true, (108129/1000000)⟩, ⟨37, false, (69003/125000)⟩, ⟨478, true, (58489/500000)⟩, ⟨579, true, (117381/1000000)⟩, ⟨679, true, (154167/1000000)⟩, ⟨678, true, (38061/250000)⟩, ⟨567, true, (116973/1000000)⟩, ⟨467, true, (116563/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 40, 42, 50, 51, 52, 57, 58, 60, 63, 64, 66, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 44, [86, 11, 79], ⟨29, true, (344091/1000000)⟩⟩, ⟨.polynomial 45, [86, 16, 6], ⟨34, true, (103141/200000)⟩⟩, ⟨.polynomial 113, [87, 26, 77], ⟨13, true, (56963/200000)⟩⟩, ⟨.polynomial 46, [88, 43, 15], ⟨37, true, (1913/5000)⟩⟩, ⟨.polynomial 47, [89, 87, 27], ⟨38, true, (400319/1000000)⟩⟩, ⟨.polynomial 49, [89, 24, 76], ⟨14, true, (14883/40000)⟩⟩, ⟨.polynomial 50, [90, 6, 23], ⟨49, true, (442197/1000000)⟩⟩, ⟨.polynomial 51, [34, 20, 25], ⟨58, true, (506741/1000000)⟩⟩]
def state64 : List Endpoint := [⟨58, true, (506741/1000000)⟩, ⟨49, true, (442197/1000000)⟩, ⟨14, true, (14883/40000)⟩, ⟨38, true, (400319/1000000)⟩, ⟨37, true, (1913/5000)⟩, ⟨13, true, (56963/200000)⟩, ⟨34, true, (103141/200000)⟩, ⟨29, true, (344091/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 52, [24, 89, 84], ⟨235, true, (5917/15625)⟩⟩, ⟨.polynomial 92, [31, 89, 84], ⟨123, true, (292163/1000000)⟩⟩, ⟨.polynomial 93, [40, 91, 39], ⟨245, true, (102047/250000)⟩⟩, ⟨.polynomial 114, [69, 41, 82], ⟨127, false, (262833/500000)⟩⟩, ⟨.polynomial 53, [42, 19, 29], ⟨249, true, (533641/1000000)⟩⟩, ⟨.polynomial 115, [22, 93, 34], ⟨125, true, (247233/500000)⟩⟩, ⟨.polynomial 57, [94, 93, 34], ⟨129, true, (40183/100000)⟩⟩, ⟨.polynomial 116, [44, 62, 61], ⟨456, true, (341069/1000000)⟩⟩]
def state65 : List Endpoint := [⟨456, true, (341069/1000000)⟩, ⟨129, true, (40183/100000)⟩, ⟨125, true, (247233/500000)⟩, ⟨249, true, (533641/1000000)⟩, ⟨127, false, (262833/500000)⟩, ⟨245, true, (102047/250000)⟩, ⟨123, true, (292163/1000000)⟩, ⟨235, true, (5917/15625)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 117, [63, 33, 60], ⟨469, true, (196057/500000)⟩⟩, ⟨.polynomial 118, [63, 35, 62], ⟨568, true, (75461/200000)⟩⟩, ⟨.polynomial 119, [13, 59], ⟨378, true, (184301/1000000)⟩⟩, ⟨.polynomial 60, [13, 81], ⟨15, true, (139697/1000000)⟩⟩, ⟨.polynomial 94, [5, 8], ⟨179, true, (3907/20000)⟩⟩, ⟨.polynomial 62, [58, 73], ⟨589, true, (33243/250000)⟩⟩, ⟨.polynomial 120, [28], ⟨134, false, (791091/1000000)⟩⟩, ⟨.polynomial 95, [37], ⟨135, false, (804591/1000000)⟩⟩]
def state66 : List Endpoint := [⟨135, false, (804591/1000000)⟩, ⟨134, false, (791091/1000000)⟩, ⟨589, true, (33243/250000)⟩, ⟨179, true, (3907/20000)⟩, ⟨15, true, (139697/1000000)⟩, ⟨378, true, (184301/1000000)⟩, ⟨568, true, (75461/200000)⟩, ⟨469, true, (196057/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 34, 107, 110, 18, 62, 60], ⟨146, true, (24959/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [93, 35, 108, 111, 109, 55, 67], ⟨467, true, (58701/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 105, 37, 112, 65, 17, 63], ⟨356, true, (103179/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [94, 106, 38, 113, 23, 43, 101], ⟨367, true, (183177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [95, 107, 39, 114, 55, 109, 71], ⟨567, true, (23571/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [94, 2, 64, 114, 94], ⟨36, false, (113469/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [95, 3, 65, 115, 95], ⟨56, false, (336041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [96, 4, 66, 116, 26, 64], ⟨368, true, (216591/1000000)⟩⟩]
def state67 : List Endpoint := [⟨368, true, (216591/1000000)⟩, ⟨56, false, (336041/1000000)⟩, ⟨36, false, (113469/500000)⟩, ⟨567, true, (23571/200000)⟩, ⟨367, true, (183177/1000000)⟩, ⟨356, true, (103179/250000)⟩, ⟨467, true, (58701/500000)⟩, ⟨146, true, (24959/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [97, 5, 67, 117, 64, 110, 105], ⟨468, true, (161537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [97, 1, 116, 118, 72, 25], ⟨56, true, (102181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [98, 2, 117, 119, 99, 67], ⟨356, false, (533673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [99, 3, 118, 120, 63, 72, 13], ⟨569, true, (80963/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [98, 65, 63, 120, 119, 3, 18], ⟨678, true, (155317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [96, 66, 118, 67, 116, 20, 1], ⟨679, true, (156921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [96, 13, 118, 72, 96], ⟨246, false, (333977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [97, 14, 119, 73, 28, 95], ⟨256, false, (65309/250000)⟩⟩]
def state68 : List Endpoint := [⟨256, false, (65309/250000)⟩, ⟨246, false, (333977/1000000)⟩, ⟨679, true, (156921/1000000)⟩, ⟨678, true, (155317/1000000)⟩, ⟨569, true, (80963/500000)⟩, ⟨356, false, (533673/1000000)⟩, ⟨56, true, (102181/500000)⟩, ⟨468, true, (161537/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨256, false, (65309/250000)⟩, ⟨246, false, (333977/1000000)⟩, ⟨679, true, (156921/1000000)⟩, ⟨678, true, (155317/1000000)⟩, ⟨356, false, (533673/1000000)⟩, ⟨56, true, (102181/500000)⟩, ⟨368, true, (216591/1000000)⟩, ⟨56, false, (336041/1000000)⟩, ⟨36, false, (113469/500000)⟩, ⟨567, true, (23571/200000)⟩, ⟨367, true, (183177/1000000)⟩, ⟨356, true, (103179/250000)⟩, ⟨467, true, (58701/500000)⟩, ⟨146, true, (24959/62500)⟩, ⟨135, false, (804591/1000000)⟩, ⟨134, false, (791091/1000000)⟩, ⟨179, true, (3907/20000)⟩, ⟨15, true, (139697/1000000)⟩, ⟨378, true, (184301/1000000)⟩, ⟨456, true, (341069/1000000)⟩, ⟨129, true, (40183/100000)⟩, ⟨125, true, (247233/500000)⟩, ⟨249, true, (533641/1000000)⟩, ⟨123, true, (292163/1000000)⟩, ⟨235, true, (5917/15625)⟩, ⟨49, true, (442197/1000000)⟩, ⟨14, true, (14883/40000)⟩, ⟨38, true, (400319/1000000)⟩, ⟨13, true, (56963/200000)⟩, ⟨34, true, (103141/200000)⟩, ⟨29, true, (344091/1000000)⟩, ⟨137, true, (58179/250000)⟩, ⟨157, true, (189549/1000000)⟩, ⟨347, true, (190611/1000000)⟩, ⟨167, true, (175207/1000000)⟩, ⟨145, true, (208909/1000000)⟩, ⟨279, true, (102301/500000)⟩, ⟨139, true, (85327/250000)⟩, ⟨256, true, (141903/1000000)⟩, ⟨78, true, (101753/500000)⟩, ⟨345, true, (195409/1000000)⟩, ⟨46, true, (69943/500000)⟩, ⟨479, true, (15173/125000)⟩, ⟨578, true, (13511/125000)⟩, ⟨236, true, (106163/1000000)⟩, ⟨16, true, (19763/200000)⟩, ⟨149, true, (193943/1000000)⟩, ⟨259, true, (28169/125000)⟩, ⟨248, true, (5483/40000)⟩, ⟨246, true, (216183/1000000)⟩, ⟨148, true, (151489/500000)⟩, ⟨359, true, (303381/1000000)⟩, ⟨124, true, (736157/1000000)⟩, ⟨35, true, (45747/62500)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 26, 27, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 53, 54, 55, 57, 58, 62, 64, 65, 66, 71, 74, 76, 77, 78, 79, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [64, 13, 86, 49, 21, 35], ⟨156, true, (262477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [65, 14, 87, 50, 21, 47], ⟨169, true, (216023/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [62, 0, 87, 88, 54, 24], ⟨246, true, (218661/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 1, 88, 89, 67, 49], ⟨146, false, (31771/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 81, 35, 37, 55, 82, 80], ⟨579, true, (29433/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 47, 85, 38, 28, 57, 25], ⟨127, true, (388593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [65, 48, 86, 39, 50, 3, 91], ⟨267, true, (28399/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 39, 38, 89, 91, 86, 57], ⟨478, true, (11727/100000)⟩⟩]
def state69 : List Endpoint := [⟨478, true, (11727/100000)⟩, ⟨267, true, (28399/250000)⟩, ⟨127, true, (388593/1000000)⟩, ⟨579, true, (29433/250000)⟩, ⟨146, false, (31771/62500)⟩, ⟨246, true, (218661/1000000)⟩, ⟨169, true, (216023/1000000)⟩, ⟨156, true, (262477/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 17, 18, 90, 79, 16], ⟨37, false, (21949/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 18, 19, 91, 62, 14], ⟨57, true, (39451/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 19, 20, 92, 37, 76, 99], ⟨78, false, (356839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 20, 21, 93, 15], ⟨367, false, (161409/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 46, 24, 89, 64, 9], ⟨247, true, (105011/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 47, 25, 90, 76, 33, 98], ⟨279, false, (344723/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [10, 48, 26, 91, 49, 33], ⟨457, true, (55323/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [11, 49, 27, 92, 11], ⟨167, false, (148967/500000)⟩⟩]
def state70 : List Endpoint := [⟨167, false, (148967/500000)⟩, ⟨457, true, (55323/500000)⟩, ⟨279, false, (344723/1000000)⟩, ⟨247, true, (105011/500000)⟩, ⟨367, false, (161409/500000)⟩, ⟨78, false, (356839/1000000)⟩, ⟨57, true, (39451/200000)⟩, ⟨37, false, (21949/40000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 91, 59, 48, 21, 61, 105], ⟨67, true, (108737/1000000)⟩⟩, ⟨.polynomial 65, [0, 26], ⟨35, true, (366721/500000)⟩⟩, ⟨.polynomial 66, [11, 30], ⟨124, true, (92231/125000)⟩⟩, ⟨.polynomial 67, [111, 60, 16], ⟨24, true, (451547/1000000)⟩⟩, ⟨.polynomial 69, [112, 3, 13], ⟨27, true, (315333/1000000)⟩⟩, ⟨.polynomial 96, [112, 4, 31], ⟨37, true, (192457/500000)⟩⟩, ⟨.polynomial 1, [113, 111, 28], ⟨38, true, (402591/1000000)⟩⟩, ⟨.polynomial 73, [13, 62, 66], ⟨58, true, (508849/1000000)⟩⟩]
def state71 : List Endpoint := [⟨58, true, (508849/1000000)⟩, ⟨38, true, (402591/1000000)⟩, ⟨37, true, (192457/500000)⟩, ⟨27, true, (315333/1000000)⟩, ⟨24, true, (451547/1000000)⟩, ⟨124, true, (92231/125000)⟩, ⟨35, true, (366721/500000)⟩, ⟨67, true, (108737/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 3, [88, 18, 101], ⟨247, false, (43091/125000)⟩⟩, ⟨.polynomial 74, [12, 61, 67], ⟨249, true, (67001/125000)⟩⟩, ⟨.polynomial 75, [64, 112, 25], ⟨125, true, (24869/50000)⟩⟩, ⟨.polynomial 4, [113, 112, 25], ⟨129, true, (402023/1000000)⟩⟩, ⟨.polynomial 77, [110, 108, 23], ⟨359, true, (75933/250000)⟩⟩, ⟨.polynomial 97, [14, 41, 38], ⟨456, true, (345903/1000000)⟩⟩, ⟨.polynomial 78, [107, 22, 105], ⟨148, true, (30327/100000)⟩⟩, ⟨.polynomial 79, [43, 73, 33], ⟨469, true, (395707/1000000)⟩⟩]
def state72 : List Endpoint := [⟨469, true, (395707/1000000)⟩, ⟨148, true, (30327/100000)⟩, ⟨456, true, (345903/1000000)⟩, ⟨359, true, (75933/250000)⟩, ⟨129, true, (402023/1000000)⟩, ⟨125, true, (24869/50000)⟩, ⟨249, true, (67001/125000)⟩, ⟨247, false, (43091/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨469, true, (395707/1000000)⟩, ⟨148, true, (30327/100000)⟩, ⟨456, true, (345903/1000000)⟩, ⟨359, true, (75933/250000)⟩, ⟨129, true, (402023/1000000)⟩, ⟨125, true, (24869/50000)⟩, ⟨249, true, (67001/125000)⟩, ⟨247, false, (43091/125000)⟩, ⟨58, true, (508849/1000000)⟩, ⟨38, true, (402591/1000000)⟩, ⟨37, true, (192457/500000)⟩, ⟨27, true, (315333/1000000)⟩, ⟨24, true, (451547/1000000)⟩, ⟨124, true, (92231/125000)⟩, ⟨35, true, (366721/500000)⟩, ⟨167, false, (148967/500000)⟩, ⟨279, false, (344723/1000000)⟩, ⟨367, false, (161409/500000)⟩, ⟨78, false, (356839/1000000)⟩, ⟨37, false, (21949/40000)⟩, ⟨478, true, (11727/100000)⟩, ⟨127, true, (388593/1000000)⟩, ⟨579, true, (29433/250000)⟩, ⟨146, false, (31771/62500)⟩, ⟨256, false, (65309/250000)⟩, ⟨246, false, (333977/1000000)⟩, ⟨679, true, (156921/1000000)⟩, ⟨678, true, (155317/1000000)⟩, ⟨356, false, (533673/1000000)⟩, ⟨56, false, (336041/1000000)⟩, ⟨567, true, (23571/200000)⟩, ⟨356, true, (103179/250000)⟩, ⟨467, true, (58701/500000)⟩, ⟨146, true, (24959/62500)⟩, ⟨135, false, (804591/1000000)⟩, ⟨134, false, (791091/1000000)⟩, ⟨179, true, (3907/20000)⟩, ⟨15, true, (139697/1000000)⟩, ⟨378, true, (184301/1000000)⟩, ⟨123, true, (292163/1000000)⟩, ⟨235, true, (5917/15625)⟩, ⟨49, true, (442197/1000000)⟩, ⟨14, true, (14883/40000)⟩, ⟨13, true, (56963/200000)⟩, ⟨34, true, (103141/200000)⟩, ⟨29, true, (344091/1000000)⟩, ⟨145, true, (208909/1000000)⟩, ⟨139, true, (85327/250000)⟩, ⟨256, true, (141903/1000000)⟩, ⟨345, true, (195409/1000000)⟩, ⟨46, true, (69943/500000)⟩, ⟨578, true, (13511/125000)⟩, ⟨259, true, (28169/125000)⟩, ⟨248, true, (5483/40000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 23, 24, 26, 27, 28, 32, 33, 34, 35, 36, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 55, 56, 57, 58, 60, 61, 62, 67, 69, 70, 72, 73, 75, 79, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 80, [30, 51, 27], ⟨568, true, (19063/50000)⟩⟩, ⟨.polynomial 6, [15, 90, 92, 9, 71], ⟨56, true, (51239/250000)⟩⟩, ⟨.polynomial 7, [41, 55, 90, 15, 63], ⟨234, true, (137961/1000000)⟩⟩, ⟨.polynomial 98, [43, 7, 42, 55, 65], ⟨239, true, (8967/31250)⟩⟩, ⟨.polynomial 8, [17, 89, 10, 90, 64], ⟨246, true, (1371/6250)⟩⟩, ⟨.polynomial 10, [19, 89, 14, 54, 77], ⟨358, true, (189581/1000000)⟩⟩, ⟨.polynomial 11, [49, 0, 15, 89, 77], ⟨138, true, (41689/125000)⟩⟩, ⟨.polynomial 13, [51, 8, 49, 91, 42], ⟨48, true, (241439/1000000)⟩⟩]
def state73 : List Endpoint := [⟨48, true, (241439/1000000)⟩, ⟨138, true, (41689/125000)⟩, ⟨358, true, (189581/1000000)⟩, ⟨246, true, (1371/6250)⟩, ⟨239, true, (8967/31250)⟩, ⟨234, true, (137961/1000000)⟩, ⟨56, true, (51239/250000)⟩, ⟨568, true, (19063/50000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 14, [5, 9, 21, 92, 43], ⟨248, true, (139629/1000000)⟩⟩, ⟨.polynomial 82, [22, 41, 4, 86, 32], ⟨247, true, (10527/50000)⟩⟩, ⟨.polynomial 100, [56, 42, 12, 87, 33], ⟨457, true, (111531/1000000)⟩⟩, ⟨.polynomial 16, [25, 87, 48, 14, 45], ⟨59, true, (137511/1000000)⟩⟩, ⟨.polynomial 84, [26, 42, 10, 94, 40], ⟨57, true, (197687/1000000)⟩⟩, ⟨.polynomial 17, [53, 89, 18, 16, 47], ⟨259, true, (231531/1000000)⟩⟩, ⟨.polynomial 20, [27, 90, 18, 60, 76], ⟨149, true, (100397/500000)⟩⟩, ⟨.polynomial 101, [106, 48, 65, 96, 70], ⟨16, true, (19909/200000)⟩⟩]
def state74 : List Endpoint := [⟨16, true, (19909/200000)⟩, ⟨149, true, (100397/500000)⟩, ⟨259, true, (231531/1000000)⟩, ⟨57, true, (197687/1000000)⟩, ⟨59, true, (137511/1000000)⟩, ⟨457, true, (111531/1000000)⟩, ⟨247, true, (10527/50000)⟩, ⟨248, true, (139629/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 85, [107, 15, 105, 47, 45], ⟨368, true, (109867/500000)⟩⟩, ⟨.polynomial 86, [65, 98, 103, 48, 71], ⟨236, true, (26739/250000)⟩⟩, ⟨.polynomial 121, [66, 51, 104, 20, 43], ⟨156, true, (265997/1000000)⟩⟩, ⟨.polynomial 102, [105, 19, 104, 52, 44], ⟨169, true, (221391/1000000)⟩⟩, ⟨.polynomial 102, [45, 76, 105, 53, 20], ⟨126, false, (12811/62500)⟩⟩, ⟨.polynomial 21, [32, 98, 111, 42, 28], ⟨17, true, (189903/1000000)⟩⟩, ⟨.polynomial 103, [104, 49, 60, 52, 39], ⟨578, true, (112029/1000000)⟩⟩, ⟨.polynomial 104, [100, 49, 55, 59, 38], ⟨479, true, (125961/1000000)⟩⟩]
def state75 : List Endpoint := [⟨479, true, (125961/1000000)⟩, ⟨578, true, (112029/1000000)⟩, ⟨17, true, (189903/1000000)⟩, ⟨126, false, (12811/62500)⟩, ⟨169, true, (221391/1000000)⟩, ⟨156, true, (265997/1000000)⟩, ⟨236, true, (26739/250000)⟩, ⟨368, true, (109867/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 22, [64, 114, 106, 36, 111, 68, 92], ⟨237, true, (39183/200000)⟩⟩, ⟨.polynomial 128, [61, 69, 105, 67, 72, 115, 92], ⟨137, true, (3748/15625)⟩⟩, ⟨.polynomial 24, [39, 115, 27, 118, 17, 10, 87], ⟨46, true, (14057/100000)⟩⟩, ⟨.polynomial 105, [106, 37, 21, 117, 111, 14, 45], ⟨345, true, (201247/1000000)⟩⟩, ⟨.polynomial 123, [29, 38, 21, 118, 112, 6, 63], ⟨78, true, (209091/1000000)⟩⟩, ⟨.polynomial 106, [60, 0, 59, 38, 111, 118, 95], ⟨367, true, (37331/200000)⟩⟩, ⟨.polynomial 28, [3, 34, 30, 123, 71, 116, 94], ⟨69, true, (162693/1000000)⟩⟩, ⟨.polynomial 126, [115, 123, 23, 13, 40, 26, 103], ⟨268, true, (158481/1000000)⟩⟩]
def state76 : List Endpoint := [⟨268, true, (158481/1000000)⟩, ⟨69, true, (162693/1000000)⟩, ⟨367, true, (37331/200000)⟩, ⟨78, true, (209091/1000000)⟩, ⟨345, true, (201247/1000000)⟩, ⟨46, true, (14057/100000)⟩, ⟨137, true, (3748/15625)⟩, ⟨237, true, (39183/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨268, true, (158481/1000000)⟩, ⟨69, true, (162693/1000000)⟩, ⟨367, true, (37331/200000)⟩, ⟨78, true, (209091/1000000)⟩, ⟨345, true, (201247/1000000)⟩, ⟨46, true, (14057/100000)⟩, ⟨137, true, (3748/15625)⟩, ⟨237, true, (39183/200000)⟩, ⟨479, true, (125961/1000000)⟩, ⟨578, true, (112029/1000000)⟩, ⟨126, false, (12811/62500)⟩, ⟨169, true, (221391/1000000)⟩, ⟨156, true, (265997/1000000)⟩, ⟨236, true, (26739/250000)⟩, ⟨368, true, (109867/500000)⟩, ⟨16, true, (19909/200000)⟩, ⟨149, true, (100397/500000)⟩, ⟨259, true, (231531/1000000)⟩, ⟨57, true, (197687/1000000)⟩, ⟨59, true, (137511/1000000)⟩, ⟨457, true, (111531/1000000)⟩, ⟨247, true, (10527/50000)⟩, ⟨248, true, (139629/1000000)⟩, ⟨48, true, (241439/1000000)⟩, ⟨358, true, (189581/1000000)⟩, ⟨246, true, (1371/6250)⟩, ⟨239, true, (8967/31250)⟩, ⟨56, true, (51239/250000)⟩, ⟨148, true, (30327/100000)⟩, ⟨359, true, (75933/250000)⟩, ⟨129, true, (402023/1000000)⟩, ⟨249, true, (67001/125000)⟩, ⟨38, true, (402591/1000000)⟩, ⟨124, true, (92231/125000)⟩, ⟨35, true, (366721/500000)⟩, ⟨279, false, (344723/1000000)⟩, ⟨37, false, (21949/40000)⟩, ⟨478, true, (11727/100000)⟩, ⟨127, true, (388593/1000000)⟩, ⟨579, true, (29433/250000)⟩, ⟨256, false, (65309/250000)⟩, ⟨679, true, (156921/1000000)⟩, ⟨678, true, (155317/1000000)⟩, ⟨567, true, (23571/200000)⟩, ⟨467, true, (58701/500000)⟩, ⟨146, true, (24959/62500)⟩, ⟨135, false, (804591/1000000)⟩, ⟨179, true, (3907/20000)⟩, ⟨15, true, (139697/1000000)⟩, ⟨14, true, (14883/40000)⟩, ⟨13, true, (56963/200000)⟩, ⟨34, true, (103141/200000)⟩, ⟨29, true, (344091/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 33, 35, 36, 38, 41, 45, 46, 48, 51, 52, 53, 54, 56, 58, 59, 62, 64, 65, 66, 68, 69, 74, 75, 76, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 29, [34, 84, 29, 91, 19, 13, 68], ⟨256, true, (142583/1000000)⟩⟩, ⟨.polynomial 107, [83, 85, 76, 14, 30, 86, 41], ⟨139, true, (69341/200000)⟩⟩, ⟨.polynomial 108, [77, 9, 0, 88, 31, 40, 48], ⟨279, true, (52353/250000)⟩⟩, ⟨.polynomial 109, [78, 24, 19, 89, 80, 41, 38], ⟨145, true, (43161/200000)⟩⟩, ⟨.polynomial 31, [55, 88, 9, 30, 94, 35, 76], ⟨346, true, (291797/1000000)⟩⟩, ⟨.polynomial 129, [54, 2, 81, 57, 94, 35, 67], ⟨17, true, (189939/1000000)⟩⟩, ⟨.polynomial 127, [51, 3, 50, 36, 82, 90, 68], ⟨167, true, (89921/500000)⟩⟩, ⟨.polynomial 37, [41, 44, 31, 96, 39, 27, 72], ⟨347, true, (194719/1000000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (194719/1000000)⟩, ⟨167, true, (89921/500000)⟩, ⟨17, true, (189939/1000000)⟩, ⟨346, true, (291797/1000000)⟩, ⟨145, true, (43161/200000)⟩, ⟨279, true, (52353/250000)⟩, ⟨139, true, (69341/200000)⟩, ⟨256, true, (142583/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 38, [41, 47, 24, 94, 38, 28, 70], ⟨157, true, (12119/62500)⟩⟩, ⟨.polynomial 125, [43, 56, 57, 88, 59, 48, 55], ⟨79, true, (117949/500000)⟩⟩, ⟨.polynomial 43, [101, 98, 10], ⟨28, true, (344481/1000000)⟩⟩, ⟨.polynomial 44, [102, 12, 95], ⟨29, true, (348693/1000000)⟩⟩, ⟨.polynomial 45, [102, 17, 7], ⟨34, true, (525367/1000000)⟩⟩, ⟨.polynomial 113, [103, 28, 93], ⟨13, true, (57109/200000)⟩⟩, ⟨.polynomial 47, [104, 102, 28], ⟨38, true, (202867/500000)⟩⟩, ⟨.polynomial 49, [104, 9, 91], ⟨14, true, (375939/1000000)⟩⟩]
def state78 : List Endpoint := [⟨14, true, (375939/1000000)⟩, ⟨38, true, (202867/500000)⟩, ⟨13, true, (57109/200000)⟩, ⟨34, true, (525367/1000000)⟩, ⟨29, true, (348693/1000000)⟩, ⟨28, true, (344481/1000000)⟩, ⟨79, true, (117949/500000)⟩, ⟨157, true, (12119/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 50, [105, 6, 24], ⟨49, true, (454859/1000000)⟩⟩, ⟨.polynomial 51, [35, 20, 26], ⟨58, true, (518807/1000000)⟩⟩, ⟨.polynomial 52, [25, 104, 99], ⟨235, true, (76383/200000)⟩⟩, ⟨.polynomial 92, [32, 104, 99], ⟨123, true, (73239/250000)⟩⟩, ⟨.polynomial 93, [41, 106, 40], ⟨245, true, (415071/1000000)⟩⟩, ⟨.polynomial 114, [84, 42, 97], ⟨127, false, (522781/1000000)⟩⟩, ⟨.polynomial 53, [43, 19, 30], ⟨249, true, (545913/1000000)⟩⟩, ⟨.polynomial 115, [22, 108, 35], ⟨125, true, (25079/50000)⟩⟩]
def state79 : List Endpoint := [⟨125, true, (25079/50000)⟩, ⟨249, true, (545913/1000000)⟩, ⟨127, false, (522781/1000000)⟩, ⟨245, true, (415071/1000000)⟩, ⟨123, true, (73239/250000)⟩, ⟨235, true, (76383/200000)⟩, ⟨58, true, (518807/1000000)⟩, ⟨49, true, (454859/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 57, [109, 108, 35], ⟨129, true, (407391/1000000)⟩⟩, ⟨.polynomial 116, [45, 69, 68], ⟨456, true, (86697/250000)⟩⟩, ⟨.polynomial 117, [70, 34, 67], ⟨469, true, (100071/250000)⟩⟩, ⟨.polynomial 118, [70, 36, 69], ⟨568, true, (385201/1000000)⟩⟩, ⟨.polynomial 119, [13, 64], ⟨378, true, (188103/1000000)⟩⟩, ⟨.polynomial 60, [13, 96], ⟨15, true, (35287/250000)⟩⟩, ⟨.polynomial 94, [5, 8], ⟨179, true, (199203/1000000)⟩⟩, ⟨.polynomial 62, [60, 88], ⟨589, true, (66563/500000)⟩⟩]
def state80 : List Endpoint := [⟨589, true, (66563/500000)⟩, ⟨179, true, (199203/1000000)⟩, ⟨15, true, (35287/250000)⟩, ⟨378, true, (188103/1000000)⟩, ⟨568, true, (385201/1000000)⟩, ⟨469, true, (100071/250000)⟩, ⟨456, true, (86697/250000)⟩, ⟨129, true, (407391/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 120, [28], ⟨134, false, (156839/200000)⟩⟩, ⟨.polynomial 95, [37], ⟨135, false, (798753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [107, 34, 122, 125, 18, 67, 62], ⟨146, true, (200781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [108, 35, 123, 126, 124, 56, 72], ⟨467, true, (117961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [108, 120, 37, 127, 70, 17, 65], ⟨356, true, (415011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [109, 121, 38, 128, 55, 123, 76], ⟨567, true, (118423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [108, 1, 65, 128, 108], ⟨36, false, (22179/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [109, 2, 66, 129, 109], ⟨56, false, (166873/500000)⟩⟩]
def state81 : List Endpoint := [⟨56, false, (166873/500000)⟩, ⟨36, false, (22179/100000)⟩, ⟨567, true, (118423/1000000)⟩, ⟨356, true, (415011/1000000)⟩, ⟨467, true, (117961/1000000)⟩, ⟨146, true, (200781/500000)⟩, ⟨135, false, (798753/1000000)⟩, ⟨134, false, (156839/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [110, 3, 67, 130, 25, 64], ⟨368, true, (27623/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [111, 4, 68, 131, 64, 124, 119], ⟨468, true, (20773/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [111, 1, 130, 132, 76, 24], ⟨56, true, (103299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [112, 2, 131, 133, 113, 67], ⟨356, false, (53273/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [113, 3, 132, 134, 63, 73, 12], ⟨569, true, (10187/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [112, 65, 63, 134, 133, 3, 17], ⟨678, true, (4943/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [110, 66, 132, 67, 130, 19, 1], ⟨679, true, (39679/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [110, 12, 132, 72, 110], ⟨246, false, (331759/1000000)⟩⟩]
def state82 : List Endpoint := [⟨246, false, (331759/1000000)⟩, ⟨679, true, (39679/250000)⟩, ⟨678, true, (4943/31250)⟩, ⟨569, true, (10187/62500)⟩, ⟨356, false, (53273/100000)⟩, ⟨56, true, (103299/500000)⟩, ⟨468, true, (20773/125000)⟩, ⟨368, true, (27623/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨246, false, (331759/1000000)⟩, ⟨679, true, (39679/250000)⟩, ⟨678, true, (4943/31250)⟩, ⟨356, false, (53273/100000)⟩, ⟨56, true, (103299/500000)⟩, ⟨368, true, (27623/125000)⟩, ⟨56, false, (166873/500000)⟩, ⟨36, false, (22179/100000)⟩, ⟨567, true, (118423/1000000)⟩, ⟨356, true, (415011/1000000)⟩, ⟨467, true, (117961/1000000)⟩, ⟨146, true, (200781/500000)⟩, ⟨135, false, (798753/1000000)⟩, ⟨134, false, (156839/200000)⟩, ⟨179, true, (199203/1000000)⟩, ⟨15, true, (35287/250000)⟩, ⟨378, true, (188103/1000000)⟩, ⟨456, true, (86697/250000)⟩, ⟨129, true, (407391/1000000)⟩, ⟨125, true, (25079/50000)⟩, ⟨249, true, (545913/1000000)⟩, ⟨245, true, (415071/1000000)⟩, ⟨123, true, (73239/250000)⟩, ⟨235, true, (76383/200000)⟩, ⟨49, true, (454859/1000000)⟩, ⟨14, true, (375939/1000000)⟩, ⟨38, true, (202867/500000)⟩, ⟨13, true, (57109/200000)⟩, ⟨34, true, (525367/1000000)⟩, ⟨29, true, (348693/1000000)⟩, ⟨28, true, (344481/1000000)⟩, ⟨157, true, (12119/62500)⟩, ⟨347, true, (194719/1000000)⟩, ⟨167, true, (89921/500000)⟩, ⟨145, true, (43161/200000)⟩, ⟨279, true, (52353/250000)⟩, ⟨139, true, (69341/200000)⟩, ⟨256, true, (142583/1000000)⟩, ⟨367, true, (37331/200000)⟩, ⟨78, true, (209091/1000000)⟩, ⟨345, true, (201247/1000000)⟩, ⟨46, true, (14057/100000)⟩, ⟨137, true, (3748/15625)⟩, ⟨479, true, (125961/1000000)⟩, ⟨578, true, (112029/1000000)⟩, ⟨126, false, (12811/62500)⟩, ⟨169, true, (221391/1000000)⟩, ⟨236, true, (26739/250000)⟩, ⟨16, true, (19909/200000)⟩, ⟨149, true, (100397/500000)⟩, ⟨259, true, (231531/1000000)⟩, ⟨248, true, (139629/1000000)⟩, ⟨246, true, (1371/6250)⟩, ⟨148, true, (30327/100000)⟩, ⟨359, true, (75933/250000)⟩, ⟨124, true, (92231/125000)⟩, ⟨35, true, (366721/500000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 44, 45, 46, 47, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 63, 64, 65, 70, 73, 76, 77, 81, 82, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [67, 11, 89, 52, 21, 65], ⟨256, false, (258421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [68, 12, 90, 53, 20, 35], ⟨156, true, (268037/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [65, 48, 90, 91, 57, 22], ⟨246, true, (44213/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [66, 49, 91, 92, 70, 52], ⟨146, false, (126789/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 84, 46, 36, 58, 85, 83], ⟨579, true, (117991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 48, 88, 37, 27, 60, 23], ⟨127, true, (391653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [68, 49, 89, 38, 53, 3, 94], ⟨267, true, (114191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 38, 49, 92, 94, 89, 60], ⟨478, true, (58741/500000)⟩⟩]
def state83 : List Endpoint := [⟨478, true, (58741/500000)⟩, ⟨267, true, (114191/1000000)⟩, ⟨127, true, (391653/1000000)⟩, ⟨579, true, (117991/1000000)⟩, ⟨146, false, (126789/250000)⟩, ⟨246, true, (44213/200000)⟩, ⟨156, true, (268037/1000000)⟩, ⟨256, false, (258421/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [11, 16, 46, 93, 82, 15], ⟨37, false, (54641/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 17, 47, 94, 65, 13], ⟨57, true, (99553/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 18, 48, 95, 36, 79, 102], ⟨78, false, (88419/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [14, 19, 49, 96, 14], ⟨367, false, (321307/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 45, 22, 92, 67, 9], ⟨247, true, (53039/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 46, 23, 93, 80, 58], ⟨127, false, (104037/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 47, 24, 94, 80, 32, 102], ⟨279, false, (341129/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [11, 48, 25, 95, 49, 32], ⟨457, true, (113787/1000000)⟩⟩]
def state84 : List Endpoint := [⟨457, true, (113787/1000000)⟩, ⟨279, false, (341129/1000000)⟩, ⟨127, false, (104037/200000)⟩, ⟨247, true, (53039/250000)⟩, ⟨367, false, (321307/1000000)⟩, ⟨78, false, (88419/250000)⟩, ⟨57, true, (99553/500000)⟩, ⟨37, false, (54641/100000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 49, 26, 96, 12], ⟨167, false, (59239/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [77, 95, 61, 48, 21, 65, 109], ⟨67, true, (21837/200000)⟩⟩, ⟨.polynomial 65, [0, 26], ⟨35, true, (367229/500000)⟩⟩, ⟨.polynomial 66, [12, 29], ⟨124, true, (369501/500000)⟩⟩, ⟨.polynomial 69, [115, 2, 13], ⟨27, true, (39547/125000)⟩⟩, ⟨.polynomial 96, [115, 3, 59], ⟨37, true, (9721/25000)⟩⟩, ⟨.polynomial 1, [116, 114, 27], ⟨38, true, (50873/125000)⟩⟩, ⟨.polynomial 73, [13, 62, 67], ⟨58, true, (260113/500000)⟩⟩]
def state85 : List Endpoint := [⟨58, true, (260113/500000)⟩, ⟨38, true, (50873/125000)⟩, ⟨37, true, (9721/25000)⟩, ⟨27, true, (39547/125000)⟩, ⟨124, true, (369501/500000)⟩, ⟨35, true, (367229/500000)⟩, ⟨67, true, (21837/200000)⟩, ⟨167, false, (59239/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 3, [91, 18, 104], ⟨247, false, (85417/250000)⟩⟩, ⟨.polynomial 74, [12, 60, 68], ⟨249, true, (547529/1000000)⟩⟩, ⟨.polynomial 75, [63, 115, 24], ⟨125, true, (25181/50000)⟩⟩, ⟨.polynomial 77, [112, 110, 22], ⟨359, true, (303991/1000000)⟩⟩, ⟨.polynomial 97, [12, 38, 36], ⟨456, true, (350171/1000000)⟩⟩, ⟨.polynomial 78, [109, 21, 107], ⟨148, true, (151741/500000)⟩⟩, ⟨.polynomial 79, [40, 73, 31], ⟨469, true, (201319/500000)⟩⟩, ⟨.polynomial 80, [39, 75, 33], ⟨568, true, (97157/250000)⟩⟩]
def state86 : List Endpoint := [⟨568, true, (97157/250000)⟩, ⟨469, true, (201319/500000)⟩, ⟨148, true, (151741/500000)⟩, ⟨456, true, (350171/1000000)⟩, ⟨359, true, (303991/1000000)⟩, ⟨125, true, (25181/50000)⟩, ⟨249, true, (547529/1000000)⟩, ⟨247, false, (85417/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨568, true, (97157/250000)⟩, ⟨469, true, (201319/500000)⟩, ⟨148, true, (151741/500000)⟩, ⟨456, true, (350171/1000000)⟩, ⟨359, true, (303991/1000000)⟩, ⟨125, true, (25181/50000)⟩, ⟨249, true, (547529/1000000)⟩, ⟨247, false, (85417/250000)⟩, ⟨58, true, (260113/500000)⟩, ⟨38, true, (50873/125000)⟩, ⟨37, true, (9721/25000)⟩, ⟨27, true, (39547/125000)⟩, ⟨124, true, (369501/500000)⟩, ⟨35, true, (367229/500000)⟩, ⟨167, false, (59239/200000)⟩, ⟨279, false, (341129/1000000)⟩, ⟨127, false, (104037/200000)⟩, ⟨367, false, (321307/1000000)⟩, ⟨78, false, (88419/250000)⟩, ⟨37, false, (54641/100000)⟩, ⟨478, true, (58741/500000)⟩, ⟨127, true, (391653/1000000)⟩, ⟨579, true, (117991/1000000)⟩, ⟨146, false, (126789/250000)⟩, ⟨256, false, (258421/1000000)⟩, ⟨246, false, (331759/1000000)⟩, ⟨679, true, (39679/250000)⟩, ⟨678, true, (4943/31250)⟩, ⟨356, false, (53273/100000)⟩, ⟨56, false, (166873/500000)⟩, ⟨567, true, (118423/1000000)⟩, ⟨356, true, (415011/1000000)⟩, ⟨467, true, (117961/1000000)⟩, ⟨146, true, (200781/500000)⟩, ⟨135, false, (798753/1000000)⟩, ⟨134, false, (156839/200000)⟩, ⟨179, true, (199203/1000000)⟩, ⟨15, true, (35287/250000)⟩, ⟨378, true, (188103/1000000)⟩, ⟨129, true, (407391/1000000)⟩, ⟨123, true, (73239/250000)⟩, ⟨235, true, (76383/200000)⟩, ⟨49, true, (454859/1000000)⟩, ⟨14, true, (375939/1000000)⟩, ⟨13, true, (57109/200000)⟩, ⟨34, true, (525367/1000000)⟩, ⟨29, true, (348693/1000000)⟩, ⟨28, true, (344481/1000000)⟩, ⟨145, true, (43161/200000)⟩, ⟨139, true, (69341/200000)⟩, ⟨256, true, (142583/1000000)⟩, ⟨345, true, (201247/1000000)⟩, ⟨46, true, (14057/100000)⟩, ⟨259, true, (231531/1000000)⟩, ⟨248, true, (139629/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 24, 26, 27, 28, 31, 32, 33, 34, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 54, 55, 56, 57, 59, 60, 61, 62, 66, 68, 69, 72, 73, 82, 83, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 6, [13, 90, 92, 8, 71], ⟨56, true, (207/1000)⟩⟩, ⟨.polynomial 7, [41, 55, 90, 13, 63], ⟨234, true, (27837/200000)⟩⟩, ⟨.polynomial 98, [43, 41, 42, 55, 65], ⟨239, true, (58793/200000)⟩⟩, ⟨.polynomial 8, [15, 89, 9, 90, 64], ⟨246, true, (110771/500000)⟩⟩, ⟨.polynomial 10, [17, 89, 13, 55, 77], ⟨358, true, (96939/500000)⟩⟩, ⟨.polynomial 11, [49, 0, 14, 89, 77], ⟨138, true, (169037/500000)⟩⟩, ⟨.polynomial 13, [51, 8, 49, 91, 41], ⟨48, true, (247899/1000000)⟩⟩, ⟨.polynomial 14, [5, 9, 19, 92, 42], ⟨248, true, (2211/15625)⟩⟩]
def state87 : List Endpoint := [⟨248, true, (2211/15625)⟩, ⟨48, true, (247899/1000000)⟩, ⟨138, true, (169037/500000)⟩, ⟨358, true, (96939/500000)⟩, ⟨246, true, (110771/500000)⟩, ⟨239, true, (58793/200000)⟩, ⟨234, true, (27837/200000)⟩, ⟨56, true, (207/1000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 82, [20, 40, 4, 86, 31], ⟨247, true, (6641/31250)⟩⟩, ⟨.polynomial 100, [57, 41, 12, 87, 32], ⟨457, true, (114407/1000000)⟩⟩, ⟨.polynomial 16, [23, 87, 47, 14, 44], ⟨59, true, (4351/31250)⟩⟩, ⟨.polynomial 84, [24, 41, 10, 94, 39], ⟨57, true, (99701/500000)⟩⟩, ⟨.polynomial 17, [53, 89, 17, 16, 46], ⟨259, true, (47227/200000)⟩⟩, ⟨.polynomial 20, [25, 90, 52, 61, 76], ⟨149, true, (51527/250000)⟩⟩, ⟨.polynomial 101, [106, 47, 66, 96, 70], ⟨16, true, (100081/1000000)⟩⟩, ⟨.polynomial 85, [107, 15, 105, 46, 44], ⟨368, true, (111969/500000)⟩⟩]
def state88 : List Endpoint := [⟨368, true, (111969/500000)⟩, ⟨16, true, (100081/1000000)⟩, ⟨149, true, (51527/250000)⟩, ⟨259, true, (47227/200000)⟩, ⟨57, true, (99701/500000)⟩, ⟨59, true, (4351/31250)⟩, ⟨457, true, (114407/1000000)⟩, ⟨247, true, (6641/31250)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 86, [66, 98, 103, 47, 71], ⟨236, true, (10753/100000)⟩⟩, ⟨.polynomial 121, [67, 50, 104, 20, 42], ⟨156, true, (33843/125000)⟩⟩, ⟨.polynomial 102, [105, 19, 104, 51, 43], ⟨169, true, (56359/250000)⟩⟩, ⟨.polynomial 102, [44, 76, 105, 52, 20], ⟨126, false, (39797/200000)⟩⟩, ⟨.polynomial 21, [31, 98, 111, 41, 27], ⟨17, true, (192721/1000000)⟩⟩, ⟨.polynomial 103, [104, 48, 59, 51, 38], ⟨578, true, (115111/1000000)⟩⟩, ⟨.polynomial 104, [100, 48, 54, 58, 36], ⟨479, true, (129167/1000000)⟩⟩, ⟨.polynomial 128, [59, 68, 104, 66, 72, 114, 91], ⟨137, true, (9869/40000)⟩⟩]
def state89 : List Endpoint := [⟨137, true, (9869/40000)⟩, ⟨479, true, (129167/1000000)⟩, ⟨578, true, (115111/1000000)⟩, ⟨17, true, (192721/1000000)⟩, ⟨126, false, (39797/200000)⟩, ⟨169, true, (56359/250000)⟩, ⟨156, true, (33843/125000)⟩, ⟨236, true, (10753/100000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 24, [36, 114, 26, 117, 16, 9, 86], ⟨46, true, (17633/125000)⟩⟩, ⟨.polynomial 105, [105, 35, 20, 116, 110, 13, 43], ⟨345, true, (10283/50000)⟩⟩, ⟨.polynomial 123, [28, 36, 20, 117, 111, 5, 61], ⟨78, true, (53357/250000)⟩⟩, ⟨.polynomial 130, [68, 0, 110, 74, 115, 36, 94], ⟨237, true, (198461/1000000)⟩⟩, ⟨.polynomial 106, [59, 1, 58, 37, 111, 118, 95], ⟨367, true, (95313/500000)⟩⟩, ⟨.polynomial 28, [4, 68, 30, 123, 71, 116, 94], ⟨69, true, (33211/200000)⟩⟩, ⟨.polynomial 126, [115, 123, 23, 13, 39, 26, 103], ⟨268, true, (80973/500000)⟩⟩, ⟨.polynomial 29, [44, 117, 35, 124, 20, 14, 101], ⟨256, true, (143073/1000000)⟩⟩]
def state90 : List Endpoint := [⟨256, true, (143073/1000000)⟩, ⟨268, true, (80973/500000)⟩, ⟨69, true, (33211/200000)⟩, ⟨367, true, (95313/500000)⟩, ⟨237, true, (198461/1000000)⟩, ⟨78, true, (53357/250000)⟩, ⟨345, true, (10283/50000)⟩, ⟨46, true, (17633/125000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨256, true, (143073/1000000)⟩, ⟨268, true, (80973/500000)⟩, ⟨69, true, (33211/200000)⟩, ⟨367, true, (95313/500000)⟩, ⟨237, true, (198461/1000000)⟩, ⟨78, true, (53357/250000)⟩, ⟨345, true, (10283/50000)⟩, ⟨46, true, (17633/125000)⟩, ⟨137, true, (9869/40000)⟩, ⟨479, true, (129167/1000000)⟩, ⟨578, true, (115111/1000000)⟩, ⟨126, false, (39797/200000)⟩, ⟨169, true, (56359/250000)⟩, ⟨156, true, (33843/125000)⟩, ⟨236, true, (10753/100000)⟩, ⟨368, true, (111969/500000)⟩, ⟨16, true, (100081/1000000)⟩, ⟨149, true, (51527/250000)⟩, ⟨259, true, (47227/200000)⟩, ⟨57, true, (99701/500000)⟩, ⟨59, true, (4351/31250)⟩, ⟨457, true, (114407/1000000)⟩, ⟨247, true, (6641/31250)⟩, ⟨248, true, (2211/15625)⟩, ⟨48, true, (247899/1000000)⟩, ⟨358, true, (96939/500000)⟩, ⟨246, true, (110771/500000)⟩, ⟨239, true, (58793/200000)⟩, ⟨56, true, (207/1000)⟩, ⟨148, true, (151741/500000)⟩, ⟨359, true, (303991/1000000)⟩, ⟨249, true, (547529/1000000)⟩, ⟨38, true, (50873/125000)⟩, ⟨124, true, (369501/500000)⟩, ⟨35, true, (367229/500000)⟩, ⟨279, false, (341129/1000000)⟩, ⟨127, false, (104037/200000)⟩, ⟨37, false, (54641/100000)⟩, ⟨478, true, (58741/500000)⟩, ⟨127, true, (391653/1000000)⟩, ⟨579, true, (117991/1000000)⟩, ⟨256, false, (258421/1000000)⟩, ⟨679, true, (39679/250000)⟩, ⟨678, true, (4943/31250)⟩, ⟨567, true, (118423/1000000)⟩, ⟨467, true, (117961/1000000)⟩, ⟨146, true, (200781/500000)⟩, ⟨135, false, (798753/1000000)⟩, ⟨179, true, (199203/1000000)⟩, ⟨15, true, (35287/250000)⟩, ⟨129, true, (407391/1000000)⟩, ⟨14, true, (375939/1000000)⟩, ⟨13, true, (57109/200000)⟩, ⟨34, true, (525367/1000000)⟩, ⟨29, true, (348693/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 34, 36, 38, 41, 44, 45, 47, 48, 51, 52, 53, 54, 56, 58, 59, 62, 64, 65, 66, 68, 69, 71, 75, 76, 77, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 107, [84, 86, 77, 14, 30, 87, 41], ⟨139, true, (175391/500000)⟩⟩, ⟨.polynomial 108, [78, 5, 0, 89, 31, 40, 48], ⟨279, true, (42601/200000)⟩⟩, ⟨.polynomial 109, [79, 24, 19, 90, 81, 41, 37], ⟨145, true, (220899/1000000)⟩⟩, ⟨.polynomial 31, [56, 89, 10, 30, 95, 34, 77], ⟨346, true, (5967/20000)⟩⟩, ⟨.polynomial 129, [55, 2, 82, 58, 95, 54, 68], ⟨17, true, (606/3125)⟩⟩, ⟨.polynomial 127, [51, 3, 50, 55, 83, 91, 69], ⟨167, true, (183407/1000000)⟩⟩, ⟨.polynomial 37, [40, 44, 31, 97, 38, 27, 73], ⟨347, true, (9889/50000)⟩⟩, ⟨.polynomial 38, [40, 47, 24, 95, 57, 28, 71], ⟨157, true, (98623/500000)⟩⟩]
def state91 : List Endpoint := [⟨157, true, (98623/500000)⟩, ⟨347, true, (9889/50000)⟩, ⟨167, true, (183407/1000000)⟩, ⟨17, true, (606/3125)⟩, ⟨346, true, (5967/20000)⟩, ⟨145, true, (220899/1000000)⟩, ⟨279, true, (42601/200000)⟩, ⟨139, true, (175391/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 125, [42, 56, 57, 89, 60, 48, 55], ⟨79, true, (120891/500000)⟩⟩, ⟨.polynomial 43, [102, 99, 10], ⟨28, true, (173973/500000)⟩⟩, ⟨.polynomial 44, [103, 12, 96], ⟨29, true, (70411/200000)⟩⟩, ⟨.polynomial 45, [103, 18, 7], ⟨34, true, (266207/500000)⟩⟩, ⟨.polynomial 113, [104, 28, 94], ⟨13, true, (286081/1000000)⟩⟩, ⟨.polynomial 47, [105, 103, 28], ⟨38, true, (204969/500000)⟩⟩, ⟨.polynomial 49, [105, 9, 92], ⟨14, true, (4749/12500)⟩⟩, ⟨.polynomial 50, [106, 6, 24], ⟨49, true, (463949/1000000)⟩⟩]
def state92 : List Endpoint := [⟨49, true, (463949/1000000)⟩, ⟨14, true, (4749/12500)⟩, ⟨38, true, (204969/500000)⟩, ⟨13, true, (286081/1000000)⟩, ⟨34, true, (266207/500000)⟩, ⟨29, true, (70411/200000)⟩, ⟨28, true, (173973/500000)⟩, ⟨79, true, (120891/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 51, [35, 21, 26], ⟨58, true, (527941/1000000)⟩⟩, ⟨.polynomial 52, [21, 105, 100], ⟨235, true, (384461/1000000)⟩⟩, ⟨.polynomial 92, [32, 105, 100], ⟨123, true, (29353/100000)⟩⟩, ⟨.polynomial 93, [41, 107, 40], ⟨245, true, (419919/1000000)⟩⟩, ⟨.polynomial 53, [42, 18, 29], ⟨249, true, (138671/250000)⟩⟩, ⟨.polynomial 115, [21, 108, 34], ⟨125, true, (506817/1000000)⟩⟩, ⟨.polynomial 57, [109, 108, 34], ⟨129, true, (102859/250000)⟩⟩, ⟨.polynomial 116, [44, 68, 67], ⟨456, true, (350791/1000000)⟩⟩]
def state93 : List Endpoint := [⟨456, true, (350791/1000000)⟩, ⟨129, true, (102859/250000)⟩, ⟨125, true, (506817/1000000)⟩, ⟨249, true, (138671/250000)⟩, ⟨245, true, (419919/1000000)⟩, ⟨123, true, (29353/100000)⟩, ⟨235, true, (384461/1000000)⟩, ⟨58, true, (527941/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 117, [69, 33, 66], ⟨469, true, (101461/250000)⟩⟩, ⟨.polynomial 118, [69, 35, 68], ⟨568, true, (39171/100000)⟩⟩, ⟨.polynomial 119, [12, 63], ⟨378, true, (190979/1000000)⟩⟩, ⟨.polynomial 60, [12, 96], ⟨15, true, (71321/500000)⟩⟩, ⟨.polynomial 94, [5, 64], ⟨179, true, (8089/40000)⟩⟩, ⟨.polynomial 62, [59, 88], ⟨589, true, (3331/25000)⟩⟩, ⟨.polynomial 120, [27], ⟨134, false, (779101/1000000)⟩⟩, ⟨.polynomial 95, [37], ⟨135, false, (39717/50000)⟩⟩]
def state94 : List Endpoint := [⟨135, false, (39717/50000)⟩, ⟨134, false, (779101/1000000)⟩, ⟨589, true, (3331/25000)⟩, ⟨179, true, (8089/40000)⟩, ⟨15, true, (71321/500000)⟩, ⟨378, true, (190979/1000000)⟩, ⟨568, true, (39171/100000)⟩, ⟨469, true, (101461/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [107, 33, 122, 125, 17, 65, 61], ⟨146, true, (100893/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [108, 34, 123, 126, 124, 55, 71], ⟨467, true, (23669/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [108, 120, 36, 127, 68, 16, 64], ⟨356, true, (52097/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [109, 121, 37, 128, 54, 123, 75], ⟨567, true, (11881/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [108, 1, 64, 128, 108], ⟨36, false, (217981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [109, 2, 65, 129, 109], ⟨56, false, (331981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [110, 3, 66, 130, 24, 63], ⟨368, true, (224391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [111, 4, 67, 131, 63, 124, 119], ⟨468, true, (84847/500000)⟩⟩]
def state95 : List Endpoint := [⟨468, true, (84847/500000)⟩, ⟨368, true, (224391/1000000)⟩, ⟨56, false, (331981/1000000)⟩, ⟨36, false, (217981/1000000)⟩, ⟨567, true, (11881/100000)⟩, ⟨356, true, (52097/125000)⟩, ⟨467, true, (23669/200000)⟩, ⟨146, true, (100893/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨468, true, (84847/500000)⟩, ⟨368, true, (224391/1000000)⟩, ⟨56, false, (331981/1000000)⟩, ⟨36, false, (217981/1000000)⟩, ⟨567, true, (11881/100000)⟩, ⟨356, true, (52097/125000)⟩, ⟨467, true, (23669/200000)⟩, ⟨146, true, (100893/250000)⟩, ⟨135, false, (39717/50000)⟩, ⟨134, false, (779101/1000000)⟩, ⟨589, true, (3331/25000)⟩, ⟨179, true, (8089/40000)⟩, ⟨15, true, (71321/500000)⟩, ⟨378, true, (190979/1000000)⟩, ⟨568, true, (39171/100000)⟩, ⟨469, true, (101461/250000)⟩, ⟨456, true, (350791/1000000)⟩, ⟨129, true, (102859/250000)⟩, ⟨125, true, (506817/1000000)⟩, ⟨249, true, (138671/250000)⟩, ⟨245, true, (419919/1000000)⟩, ⟨123, true, (29353/100000)⟩, ⟨235, true, (384461/1000000)⟩, ⟨58, true, (527941/1000000)⟩, ⟨49, true, (463949/1000000)⟩, ⟨14, true, (4749/12500)⟩, ⟨38, true, (204969/500000)⟩, ⟨13, true, (286081/1000000)⟩, ⟨34, true, (266207/500000)⟩, ⟨29, true, (70411/200000)⟩, ⟨28, true, (173973/500000)⟩, ⟨157, true, (98623/500000)⟩, ⟨347, true, (9889/50000)⟩, ⟨167, true, (183407/1000000)⟩, ⟨145, true, (220899/1000000)⟩, ⟨279, true, (42601/200000)⟩, ⟨139, true, (175391/500000)⟩, ⟨256, true, (143073/1000000)⟩, ⟨367, true, (95313/500000)⟩, ⟨78, true, (53357/250000)⟩, ⟨345, true, (10283/50000)⟩, ⟨46, true, (17633/125000)⟩, ⟨137, true, (9869/40000)⟩, ⟨479, true, (129167/1000000)⟩, ⟨578, true, (115111/1000000)⟩, ⟨126, false, (39797/200000)⟩, ⟨169, true, (56359/250000)⟩, ⟨236, true, (10753/100000)⟩, ⟨16, true, (100081/1000000)⟩, ⟨149, true, (51527/250000)⟩, ⟨259, true, (47227/200000)⟩, ⟨57, true, (99701/500000)⟩, ⟨59, true, (4351/31250)⟩, ⟨457, true, (114407/1000000)⟩, ⟨247, true, (6641/31250)⟩, ⟨248, true, (2211/15625)⟩, ⟨358, true, (96939/500000)⟩, ⟨246, true, (110771/500000)⟩, ⟨148, true, (151741/500000)⟩, ⟨359, true, (303991/1000000)⟩, ⟨124, true, (369501/500000)⟩, ⟨35, true, (367229/500000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 38, 39, 40, 43, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 69, 70, 73, 74, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [78, 1, 97, 99, 61, 23], ⟨56, true, (208273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [79, 2, 98, 100, 80, 57], ⟨356, false, (532021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [80, 3, 99, 101, 54, 61, 12], ⟨569, true, (40949/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [79, 56, 54, 101, 100, 3, 17], ⟨678, true, (5013/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [77, 57, 99, 58, 97, 19, 1], ⟨679, true, (159969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [77, 12, 99, 62, 77], ⟨246, false, (329749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [78, 13, 100, 63, 26, 76], ⟨256, false, (256027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [79, 14, 101, 64, 25, 41], ⟨156, true, (272389/1000000)⟩⟩]
def state96 : List Endpoint := [⟨156, true, (272389/1000000)⟩, ⟨256, false, (256027/1000000)⟩, ⟨246, false, (329749/1000000)⟩, ⟨679, true, (159969/1000000)⟩, ⟨678, true, (5013/31250)⟩, ⟨569, true, (40949/250000)⟩, ⟨356, false, (532021/1000000)⟩, ⟨56, true, (208273/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [76, 54, 101, 102, 68, 27], ⟨246, true, (8911/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [77, 55, 102, 103, 81, 58], ⟨146, false, (506241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 95, 52, 42, 69, 96, 94], ⟨579, true, (23637/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [78, 54, 99, 43, 32, 71, 28], ⟨127, true, (196959/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [79, 55, 100, 44, 59, 3, 105], ⟨267, true, (57311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 44, 55, 103, 105, 100, 71], ⟨478, true, (58821/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 18, 52, 104, 93, 17], ⟨37, false, (544739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 19, 53, 105, 76, 14], ⟨57, true, (8017/40000)⟩⟩]
def state97 : List Endpoint := [⟨57, true, (8017/40000)⟩, ⟨37, false, (544739/1000000)⟩, ⟨478, true, (58821/500000)⟩, ⟨267, true, (57311/500000)⟩, ⟨127, true, (196959/500000)⟩, ⟨579, true, (23637/200000)⟩, ⟨146, false, (506241/1000000)⟩, ⟨246, true, (8911/40000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 20, 54, 106, 42, 90, 113], ⟨78, false, (175671/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 21, 55, 107, 15], ⟨367, false, (320211/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 51, 24, 103, 78, 9], ⟨247, true, (213683/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 52, 25, 104, 91, 64], ⟨127, false, (103581/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 53, 26, 105, 91, 37, 113], ⟨279, false, (338501/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [11, 54, 27, 106, 55, 37], ⟨457, true, (58041/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 55, 28, 107, 12], ⟨167, false, (18431/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [88, 106, 67, 54, 22, 71, 120], ⟨67, true, (54763/500000)⟩⟩]
def state98 : List Endpoint := [⟨67, true, (54763/500000)⟩, ⟨167, false, (18431/62500)⟩, ⟨457, true, (58041/500000)⟩, ⟨279, false, (338501/1000000)⟩, ⟨127, false, (103581/200000)⟩, ⟨247, true, (213683/1000000)⟩, ⟨367, false, (320211/1000000)⟩, ⟨78, false, (175671/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨67, true, (54763/500000)⟩, ⟨167, false, (18431/62500)⟩, ⟨457, true, (58041/500000)⟩, ⟨279, false, (338501/1000000)⟩, ⟨127, false, (103581/200000)⟩, ⟨247, true, (213683/1000000)⟩, ⟨367, false, (320211/1000000)⟩, ⟨78, false, (175671/500000)⟩, ⟨57, true, (8017/40000)⟩, ⟨37, false, (544739/1000000)⟩, ⟨478, true, (58821/500000)⟩, ⟨267, true, (57311/500000)⟩, ⟨127, true, (196959/500000)⟩, ⟨579, true, (23637/200000)⟩, ⟨146, false, (506241/1000000)⟩, ⟨156, true, (272389/1000000)⟩, ⟨256, false, (256027/1000000)⟩, ⟨246, false, (329749/1000000)⟩, ⟨679, true, (159969/1000000)⟩, ⟨678, true, (5013/31250)⟩, ⟨356, false, (532021/1000000)⟩, ⟨368, true, (224391/1000000)⟩, ⟨56, false, (331981/1000000)⟩, ⟨567, true, (11881/100000)⟩, ⟨356, true, (52097/125000)⟩, ⟨467, true, (23669/200000)⟩, ⟨146, true, (100893/250000)⟩, ⟨135, false, (39717/50000)⟩, ⟨134, false, (779101/1000000)⟩, ⟨179, true, (8089/40000)⟩, ⟨15, true, (71321/500000)⟩, ⟨378, true, (190979/1000000)⟩, ⟨129, true, (102859/250000)⟩, ⟨123, true, (29353/100000)⟩, ⟨235, true, (384461/1000000)⟩, ⟨49, true, (463949/1000000)⟩, ⟨14, true, (4749/12500)⟩, ⟨13, true, (286081/1000000)⟩, ⟨34, true, (266207/500000)⟩, ⟨29, true, (70411/200000)⟩, ⟨28, true, (173973/500000)⟩, ⟨157, true, (98623/500000)⟩, ⟨145, true, (220899/1000000)⟩, ⟨279, true, (42601/200000)⟩, ⟨139, true, (175391/500000)⟩, ⟨256, true, (143073/1000000)⟩, ⟨367, true, (95313/500000)⟩, ⟨78, true, (53357/250000)⟩, ⟨345, true, (10283/50000)⟩, ⟨46, true, (17633/125000)⟩, ⟨479, true, (129167/1000000)⟩, ⟨578, true, (115111/1000000)⟩, ⟨259, true, (47227/200000)⟩, ⟨248, true, (2211/15625)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 41, 45, 46, 48, 49, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 74, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 65, [0, 23], ⟨35, true, (367593/500000)⟩⟩, ⟨.polynomial 66, [12, 26], ⟨124, true, (739817/1000000)⟩⟩, ⟨.polynomial 69, [94, 2, 13], ⟨27, true, (79287/250000)⟩⟩, ⟨.polynomial 96, [94, 3, 49], ⟨37, true, (6143/15625)⟩⟩, ⟨.polynomial 1, [95, 93, 25], ⟨38, true, (410391/1000000)⟩⟩, ⟨.polynomial 73, [13, 52, 56], ⟨58, true, (132241/250000)⟩⟩, ⟨.polynomial 3, [70, 18, 83], ⟨247, false, (339403/1000000)⟩⟩, ⟨.polynomial 74, [12, 50, 57], ⟨249, true, (111171/200000)⟩⟩]
def state99 : List Endpoint := [⟨249, true, (111171/200000)⟩, ⟨247, false, (339403/1000000)⟩, ⟨58, true, (132241/250000)⟩, ⟨38, true, (410391/1000000)⟩, ⟨37, true, (6143/15625)⟩, ⟨27, true, (79287/250000)⟩, ⟨124, true, (739817/1000000)⟩, ⟨35, true, (367593/500000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 75, [53, 94, 23], ⟨125, true, (254231/500000)⟩⟩, ⟨.polynomial 77, [91, 89, 22], ⟨359, true, (60837/200000)⟩⟩, ⟨.polynomial 97, [12, 35, 33], ⟨456, true, (353237/1000000)⟩⟩, ⟨.polynomial 78, [88, 21, 86], ⟨148, true, (151821/500000)⟩⟩, ⟨.polynomial 79, [37, 62, 30], ⟨469, true, (407481/1000000)⟩⟩, ⟨.polynomial 80, [36, 64, 32], ⟨568, true, (394337/1000000)⟩⟩, ⟨.polynomial 6, [13, 103, 105, 8, 84], ⟨56, true, (104281/500000)⟩⟩, ⟨.polynomial 7, [48, 68, 103, 13, 76], ⟨234, true, (140081/1000000)⟩⟩]
def state100 : List Endpoint := [⟨234, true, (140081/1000000)⟩, ⟨56, true, (104281/500000)⟩, ⟨568, true, (394337/1000000)⟩, ⟨469, true, (407481/1000000)⟩, ⟨148, true, (151821/500000)⟩, ⟨456, true, (353237/1000000)⟩, ⟨359, true, (60837/200000)⟩, ⟨125, true, (254231/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 98, [50, 48, 49, 68, 78], ⟨239, true, (299329/1000000)⟩⟩, ⟨.polynomial 8, [15, 102, 9, 103, 77], ⟨246, true, (223117/1000000)⟩⟩, ⟨.polynomial 10, [17, 102, 13, 66, 90], ⟨358, true, (49297/250000)⟩⟩, ⟨.polynomial 11, [56, 0, 14, 102, 90], ⟨138, true, (170801/500000)⟩⟩, ⟨.polynomial 13, [58, 8, 56, 104, 48], ⟨48, true, (5057/20000)⟩⟩, ⟨.polynomial 14, [5, 9, 19, 105, 49], ⟨248, true, (28581/200000)⟩⟩, ⟨.polynomial 82, [20, 47, 4, 99, 36], ⟨247, true, (13371/62500)⟩⟩, ⟨.polynomial 16, [22, 99, 53, 13, 50], ⟨59, true, (140697/1000000)⟩⟩]
def state101 : List Endpoint := [⟨59, true, (140697/1000000)⟩, ⟨247, true, (13371/62500)⟩, ⟨248, true, (28581/200000)⟩, ⟨48, true, (5057/20000)⟩, ⟨138, true, (170801/500000)⟩, ⟨358, true, (49297/250000)⟩, ⟨246, true, (223117/1000000)⟩, ⟨239, true, (299329/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 84, [23, 47, 9, 106, 44], ⟨57, true, (100319/500000)⟩⟩, ⟨.polynomial 17, [59, 101, 16, 15, 52], ⟨259, true, (119861/500000)⟩⟩, ⟨.polynomial 20, [24, 102, 58, 68, 88], ⟨149, true, (105057/500000)⟩⟩, ⟨.polynomial 101, [118, 53, 76, 108, 82], ⟨16, true, (100543/1000000)⟩⟩, ⟨.polynomial 85, [119, 14, 117, 52, 50], ⟨368, true, (113611/500000)⟩⟩, ⟨.polynomial 86, [74, 110, 115, 53, 83], ⟨236, true, (21593/200000)⟩⟩, ⟨.polynomial 121, [75, 56, 116, 19, 47], ⟨156, true, (34341/125000)⟩⟩, ⟨.polynomial 102, [117, 18, 116, 57, 48], ⟨169, true, (228743/1000000)⟩⟩]
def state102 : List Endpoint := [⟨169, true, (228743/1000000)⟩, ⟨156, true, (34341/125000)⟩, ⟨236, true, (21593/200000)⟩, ⟨368, true, (113611/500000)⟩, ⟨16, true, (100543/1000000)⟩, ⟨149, true, (105057/500000)⟩, ⟨259, true, (119861/500000)⟩, ⟨57, true, (100319/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 102, [49, 88, 117, 58, 19], ⟨126, false, (38883/200000)⟩⟩, ⟨.polynomial 21, [30, 110, 123, 45, 26], ⟨17, true, (194839/1000000)⟩⟩, ⟨.polynomial 103, [116, 53, 65, 57, 40], ⟨578, true, (2349/20000)⟩⟩, ⟨.polynomial 122, [112, 58, 60, 76, 36], ⟨457, true, (933/8000)⟩⟩, ⟨.polynomial 104, [113, 54, 61, 65, 37], ⟨479, true, (131603/1000000)⟩⟩, ⟨.polynomial 128, [66, 75, 117, 73, 81, 127, 104], ⟨137, true, (2017/8000)⟩⟩, ⟨.polynomial 24, [36, 127, 26, 130, 16, 10, 99], ⟨46, true, (141441/1000000)⟩⟩, ⟨.polynomial 105, [118, 35, 20, 129, 123, 14, 46], ⟨345, true, (209371/1000000)⟩⟩]
def state103 : List Endpoint := [⟨345, true, (209371/1000000)⟩, ⟨46, true, (141441/1000000)⟩, ⟨137, true, (2017/8000)⟩, ⟨479, true, (131603/1000000)⟩, ⟨457, true, (933/8000)⟩, ⟨578, true, (2349/20000)⟩, ⟨17, true, (194839/1000000)⟩, ⟨126, false, (38883/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨345, true, (209371/1000000)⟩, ⟨46, true, (141441/1000000)⟩, ⟨137, true, (2017/8000)⟩, ⟨479, true, (131603/1000000)⟩, ⟨457, true, (933/8000)⟩, ⟨578, true, (2349/20000)⟩, ⟨17, true, (194839/1000000)⟩, ⟨126, false, (38883/200000)⟩, ⟨169, true, (228743/1000000)⟩, ⟨156, true, (34341/125000)⟩, ⟨236, true, (21593/200000)⟩, ⟨368, true, (113611/500000)⟩, ⟨16, true, (100543/1000000)⟩, ⟨149, true, (105057/500000)⟩, ⟨259, true, (119861/500000)⟩, ⟨57, true, (100319/500000)⟩, ⟨59, true, (140697/1000000)⟩, ⟨247, true, (13371/62500)⟩, ⟨248, true, (28581/200000)⟩, ⟨48, true, (5057/20000)⟩, ⟨138, true, (170801/500000)⟩, ⟨358, true, (49297/250000)⟩, ⟨246, true, (223117/1000000)⟩, ⟨239, true, (299329/1000000)⟩, ⟨56, true, (104281/500000)⟩, ⟨469, true, (407481/1000000)⟩, ⟨148, true, (151821/500000)⟩, ⟨359, true, (60837/200000)⟩, ⟨249, true, (111171/200000)⟩, ⟨38, true, (410391/1000000)⟩, ⟨37, true, (6143/15625)⟩, ⟨124, true, (739817/1000000)⟩, ⟨35, true, (367593/500000)⟩, ⟨279, false, (338501/1000000)⟩, ⟨127, false, (103581/200000)⟩, ⟨37, false, (544739/1000000)⟩, ⟨478, true, (58821/500000)⟩, ⟨127, true, (196959/500000)⟩, ⟨579, true, (23637/200000)⟩, ⟨256, false, (256027/1000000)⟩, ⟨679, true, (159969/1000000)⟩, ⟨678, true, (5013/31250)⟩, ⟨567, true, (11881/100000)⟩, ⟨356, true, (52097/125000)⟩, ⟨467, true, (23669/200000)⟩, ⟨146, true, (100893/250000)⟩, ⟨135, false, (39717/50000)⟩, ⟨134, false, (779101/1000000)⟩, ⟨179, true, (8089/40000)⟩, ⟨15, true, (71321/500000)⟩, ⟨129, true, (102859/250000)⟩, ⟨235, true, (384461/1000000)⟩, ⟨49, true, (463949/1000000)⟩, ⟨14, true, (4749/12500)⟩, ⟨13, true, (286081/1000000)⟩, ⟨34, true, (266207/500000)⟩, ⟨29, true, (70411/200000)⟩, ⟨28, true, (173973/500000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 32, 35, 36, 38, 39, 43, 44, 49, 50, 52, 53, 56, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 123, [26, 30, 20, 94, 88, 6, 47], ⟨78, true, (108629/500000)⟩⟩, ⟨.polynomial 130, [52, 0, 87, 58, 92, 30, 71], ⟨237, true, (201941/1000000)⟩⟩, ⟨.polynomial 106, [45, 1, 44, 31, 88, 95, 72], ⟨367, true, (193949/1000000)⟩⟩, ⟨.polynomial 28, [4, 53, 28, 100, 55, 93, 71], ⟨69, true, (84251/500000)⟩⟩, ⟨.polynomial 126, [92, 100, 23, 14, 33, 26, 80], ⟨268, true, (20573/125000)⟩⟩, ⟨.polynomial 29, [37, 94, 32, 101, 21, 15, 78], ⟨256, true, (17933/125000)⟩⟩, ⟨.polynomial 107, [93, 95, 86, 16, 33, 96, 45], ⟨139, true, (35429/100000)⟩⟩, ⟨.polynomial 108, [87, 5, 0, 98, 34, 44, 53], ⟨279, true, (215969/1000000)⟩⟩]
def state104 : List Endpoint := [⟨279, true, (215969/1000000)⟩, ⟨139, true, (35429/100000)⟩, ⟨256, true, (17933/125000)⟩, ⟨268, true, (20573/125000)⟩, ⟨69, true, (84251/500000)⟩, ⟨367, true, (193949/1000000)⟩, ⟨237, true, (201941/1000000)⟩, ⟨78, true, (108629/500000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 109, [88, 25, 21, 99, 90, 45, 41], ⟨145, true, (224729/1000000)⟩⟩, ⟨.polynomial 31, [64, 98, 10, 32, 104, 37, 86], ⟨346, true, (151603/500000)⟩⟩, ⟨.polynomial 129, [63, 2, 91, 66, 104, 60, 77], ⟨17, true, (197353/1000000)⟩⟩, ⟨.polynomial 127, [56, 3, 55, 61, 92, 100, 78], ⟨167, true, (186321/1000000)⟩⟩, ⟨.polynomial 37, [44, 48, 33, 106, 41, 16, 82], ⟨347, true, (100077/500000)⟩⟩, ⟨.polynomial 38, [44, 51, 26, 104, 63, 17, 80], ⟨157, true, (3122/15625)⟩⟩, ⟨.polynomial 125, [46, 62, 63, 98, 68, 52, 60], ⟨79, true, (246429/1000000)⟩⟩, ⟨.polynomial 43, [111, 108, 10], ⟨28, true, (43823/125000)⟩⟩]
def state105 : List Endpoint := [⟨28, true, (43823/125000)⟩, ⟨79, true, (246429/1000000)⟩, ⟨157, true, (3122/15625)⟩, ⟨347, true, (100077/500000)⟩, ⟨167, true, (186321/1000000)⟩, ⟨17, true, (197353/1000000)⟩, ⟨346, true, (151603/500000)⟩, ⟨145, true, (224729/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 44, [112, 12, 105], ⟨29, true, (177251/500000)⟩⟩, ⟨.polynomial 45, [112, 18, 7], ⟨34, true, (537647/1000000)⟩⟩, ⟨.polynomial 113, [113, 30, 103], ⟨13, true, (286543/1000000)⟩⟩, ⟨.polynomial 47, [114, 112, 30], ⟨38, true, (206611/500000)⟩⟩, ⟨.polynomial 49, [114, 9, 101], ⟨14, true, (383353/1000000)⟩⟩, ⟨.polynomial 50, [115, 6, 24], ⟨49, true, (58879/125000)⟩⟩, ⟨.polynomial 51, [37, 21, 27], ⟨58, true, (267673/500000)⟩⟩, ⟨.polynomial 52, [21, 114, 109], ⟨235, true, (387941/1000000)⟩⟩]
def state106 : List Endpoint := [⟨235, true, (387941/1000000)⟩, ⟨58, true, (267673/500000)⟩, ⟨49, true, (58879/125000)⟩, ⟨14, true, (383353/1000000)⟩, ⟨38, true, (206611/500000)⟩, ⟨13, true, (286543/1000000)⟩, ⟨34, true, (537647/1000000)⟩, ⟨29, true, (177251/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 92, [34, 114, 109], ⟨123, true, (58793/200000)⟩⟩, ⟨.polynomial 93, [42, 116, 29], ⟨245, true, (423561/1000000)⟩⟩, ⟨.polynomial 53, [43, 18, 29], ⟨249, true, (140377/250000)⟩⟩, ⟨.polynomial 115, [21, 117, 36], ⟨125, true, (63899/125000)⟩⟩, ⟨.polynomial 57, [118, 117, 36], ⟨129, true, (414743/1000000)⟩⟩, ⟨.polynomial 116, [33, 73, 71], ⟨456, true, (17689/50000)⟩⟩, ⟨.polynomial 117, [74, 33, 70], ⟨469, true, (409917/1000000)⟩⟩, ⟨.polynomial 118, [73, 36, 72], ⟨568, true, (99169/250000)⟩⟩]
def state107 : List Endpoint := [⟨568, true, (99169/250000)⟩, ⟨469, true, (409917/1000000)⟩, ⟨456, true, (17689/50000)⟩, ⟨129, true, (414743/1000000)⟩, ⟨125, true, (63899/125000)⟩, ⟨249, true, (140377/250000)⟩, ⟨245, true, (423561/1000000)⟩, ⟨123, true, (58793/200000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨568, true, (99169/250000)⟩, ⟨469, true, (409917/1000000)⟩, ⟨456, true, (17689/50000)⟩, ⟨129, true, (414743/1000000)⟩, ⟨125, true, (63899/125000)⟩, ⟨249, true, (140377/250000)⟩, ⟨245, true, (423561/1000000)⟩, ⟨123, true, (58793/200000)⟩, ⟨235, true, (387941/1000000)⟩, ⟨58, true, (267673/500000)⟩, ⟨49, true, (58879/125000)⟩, ⟨14, true, (383353/1000000)⟩, ⟨38, true, (206611/500000)⟩, ⟨13, true, (286543/1000000)⟩, ⟨34, true, (537647/1000000)⟩, ⟨29, true, (177251/500000)⟩, ⟨28, true, (43823/125000)⟩, ⟨157, true, (3122/15625)⟩, ⟨347, true, (100077/500000)⟩, ⟨167, true, (186321/1000000)⟩, ⟨17, true, (197353/1000000)⟩, ⟨145, true, (224729/1000000)⟩, ⟨279, true, (215969/1000000)⟩, ⟨139, true, (35429/100000)⟩, ⟨256, true, (17933/125000)⟩, ⟨268, true, (20573/125000)⟩, ⟨69, true, (84251/500000)⟩, ⟨367, true, (193949/1000000)⟩, ⟨78, true, (108629/500000)⟩, ⟨345, true, (209371/1000000)⟩, ⟨46, true, (141441/1000000)⟩, ⟨137, true, (2017/8000)⟩, ⟨479, true, (131603/1000000)⟩, ⟨457, true, (933/8000)⟩, ⟨578, true, (2349/20000)⟩, ⟨126, false, (38883/200000)⟩, ⟨169, true, (228743/1000000)⟩, ⟨236, true, (21593/200000)⟩, ⟨16, true, (100543/1000000)⟩, ⟨149, true, (105057/500000)⟩, ⟨259, true, (119861/500000)⟩, ⟨57, true, (100319/500000)⟩, ⟨59, true, (140697/1000000)⟩, ⟨247, true, (13371/62500)⟩, ⟨248, true, (28581/200000)⟩, ⟨48, true, (5057/20000)⟩, ⟨358, true, (49297/250000)⟩, ⟨246, true, (223117/1000000)⟩, ⟨56, true, (104281/500000)⟩, ⟨148, true, (151821/500000)⟩, ⟨359, true, (60837/200000)⟩, ⟨124, true, (739817/1000000)⟩, ⟨35, true, (367593/500000)⟩, ⟨127, false, (103581/200000)⟩, ⟨37, false, (544739/1000000)⟩, ⟨478, true, (58821/500000)⟩, ⟨579, true, (23637/200000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 58, 59, 63, 64, 66, 67, 68, 70, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 119, [12, 54], ⟨378, true, (6037/31250)⟩⟩, ⟨.polynomial 60, [12, 72], ⟨15, true, (143931/1000000)⟩⟩, ⟨.polynomial 94, [5, 55], ⟨179, true, (102387/500000)⟩⟩, ⟨.polynomial 62, [53, 64], ⟨589, true, (5333/40000)⟩⟩, ⟨.polynomial 120, [25], ⟨134, false, (775271/1000000)⟩⟩, ⟨.polynomial 95, [34], ⟨135, false, (790629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 31, 98, 101, 17, 57, 55], ⟨146, true, (6332/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 32, 99, 102, 100, 50, 62], ⟨467, true, (3707/31250)⟩⟩]
def state108 : List Endpoint := [⟨467, true, (3707/31250)⟩, ⟨146, true, (6332/15625)⟩, ⟨135, false, (790629/1000000)⟩, ⟨134, false, (775271/1000000)⟩, ⟨589, true, (5333/40000)⟩, ⟨179, true, (102387/500000)⟩, ⟨15, true, (143931/1000000)⟩, ⟨378, true, (6037/31250)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 96, 34, 103, 60, 16, 58], ⟨356, true, (418661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [85, 97, 35, 104, 50, 99, 65], ⟨567, true, (119091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [84, 1, 58, 104, 84], ⟨36, false, (107267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [85, 2, 59, 105, 85], ⟨56, false, (20631/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [86, 3, 60, 106, 24, 58], ⟨368, true, (56827/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [87, 4, 61, 107, 58, 100, 95], ⟨468, true, (172503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [87, 1, 106, 108, 66, 23], ⟨56, true, (41923/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [88, 2, 107, 109, 89, 61], ⟨356, false, (21259/40000)⟩⟩]
def state109 : List Endpoint := [⟨356, false, (21259/40000)⟩, ⟨56, true, (41923/200000)⟩, ⟨468, true, (172503/1000000)⟩, ⟨368, true, (56827/250000)⟩, ⟨56, false, (20631/62500)⟩, ⟨36, false, (107267/500000)⟩, ⟨567, true, (119091/1000000)⟩, ⟨356, true, (418661/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [89, 3, 108, 110, 58, 66, 12], ⟨569, true, (82243/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [88, 50, 58, 110, 109, 3, 17], ⟨678, true, (162169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [86, 51, 108, 61, 106, 19, 1], ⟨679, true, (160921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [86, 12, 108, 66, 86], ⟨246, false, (328073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [87, 13, 109, 67, 26, 85], ⟨256, false, (63519/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [88, 14, 110, 68, 25, 42], ⟨156, true, (275993/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [85, 58, 110, 111, 73, 27], ⟨246, true, (22409/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [86, 59, 111, 112, 90, 62], ⟨146, false, (31597/62500)⟩⟩]
def state110 : List Endpoint := [⟨146, false, (31597/62500)⟩, ⟨246, true, (22409/100000)⟩, ⟨156, true, (275993/1000000)⟩, ⟨256, false, (63519/250000)⟩, ⟨246, false, (328073/1000000)⟩, ⟨679, true, (160921/1000000)⟩, ⟨678, true, (162169/1000000)⟩, ⟨569, true, (82243/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 104, 55, 42, 74, 105, 103], ⟨579, true, (118333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [87, 57, 108, 43, 32, 76, 28], ⟨127, true, (395733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [88, 58, 109, 44, 63, 3, 114], ⟨267, true, (22991/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 44, 58, 112, 114, 109, 76], ⟨478, true, (117777/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 18, 55, 113, 102, 17], ⟨37, false, (108677/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 19, 56, 114, 81, 14], ⟨57, true, (201417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 20, 57, 115, 42, 99, 122], ⟨78, false, (349563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 21, 58, 116, 15], ⟨367, false, (39923/125000)⟩⟩]
def state111 : List Endpoint := [⟨367, false, (39923/125000)⟩, ⟨78, false, (349563/1000000)⟩, ⟨57, true, (201417/1000000)⟩, ⟨37, false, (108677/200000)⟩, ⟨478, true, (117777/1000000)⟩, ⟨267, true, (22991/200000)⟩, ⟨127, true, (395733/1000000)⟩, ⟨579, true, (118333/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨367, false, (39923/125000)⟩, ⟨78, false, (349563/1000000)⟩, ⟨57, true, (201417/1000000)⟩, ⟨37, false, (108677/200000)⟩, ⟨478, true, (117777/1000000)⟩, ⟨267, true, (22991/200000)⟩, ⟨127, true, (395733/1000000)⟩, ⟨579, true, (118333/1000000)⟩, ⟨146, false, (31597/62500)⟩, ⟨246, true, (22409/100000)⟩, ⟨156, true, (275993/1000000)⟩, ⟨256, false, (63519/250000)⟩, ⟨246, false, (328073/1000000)⟩, ⟨679, true, (160921/1000000)⟩, ⟨678, true, (162169/1000000)⟩, ⟨356, false, (21259/40000)⟩, ⟨56, true, (41923/200000)⟩, ⟨368, true, (56827/250000)⟩, ⟨56, false, (20631/62500)⟩, ⟨567, true, (119091/1000000)⟩, ⟨356, true, (418661/1000000)⟩, ⟨467, true, (3707/31250)⟩, ⟨146, true, (6332/15625)⟩, ⟨135, false, (790629/1000000)⟩, ⟨134, false, (775271/1000000)⟩, ⟨179, true, (102387/500000)⟩, ⟨15, true, (143931/1000000)⟩, ⟨378, true, (6037/31250)⟩, ⟨456, true, (17689/50000)⟩, ⟨129, true, (414743/1000000)⟩, ⟨123, true, (58793/200000)⟩, ⟨235, true, (387941/1000000)⟩, ⟨49, true, (58879/125000)⟩, ⟨14, true, (383353/1000000)⟩, ⟨13, true, (286543/1000000)⟩, ⟨34, true, (537647/1000000)⟩, ⟨29, true, (177251/500000)⟩, ⟨28, true, (43823/125000)⟩, ⟨157, true, (3122/15625)⟩, ⟨167, true, (186321/1000000)⟩, ⟨17, true, (197353/1000000)⟩, ⟨145, true, (224729/1000000)⟩, ⟨279, true, (215969/1000000)⟩, ⟨139, true, (35429/100000)⟩, ⟨256, true, (17933/125000)⟩, ⟨367, true, (193949/1000000)⟩, ⟨78, true, (108629/500000)⟩, ⟨345, true, (209371/1000000)⟩, ⟨46, true, (141441/1000000)⟩, ⟨479, true, (131603/1000000)⟩, ⟨578, true, (2349/20000)⟩, ⟨126, false, (38883/200000)⟩, ⟨16, true, (100543/1000000)⟩, ⟨259, true, (119861/500000)⟩, ⟨248, true, (28581/200000)⟩, ⟨124, true, (739817/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 35, 39, 40, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 64, 66, 67, 70, 72, 76, 83, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 39, 21, 79, 55, 9], ⟨247, true, (42963/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 40, 22, 80, 67, 52], ⟨127, false, (129047/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 41, 23, 81, 67, 31, 89], ⟨279, false, (168237/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [11, 42, 24, 82, 44, 31], ⟨457, true, (117811/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 43, 25, 83, 12], ⟨167, false, (36741/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 82, 55, 43, 21, 57, 96], ⟨67, true, (54903/500000)⟩⟩, ⟨.polynomial 65, [0, 25], ⟨35, true, (735747/1000000)⟩⟩, ⟨.polynomial 66, [12, 28], ⟨124, true, (740429/1000000)⟩⟩]
def state112 : List Endpoint := [⟨124, true, (740429/1000000)⟩, ⟨35, true, (735747/1000000)⟩, ⟨67, true, (54903/500000)⟩, ⟨167, false, (36741/125000)⟩, ⟨457, true, (117811/1000000)⟩, ⟨279, false, (168237/500000)⟩, ⟨127, false, (129047/250000)⟩, ⟨247, true, (42963/200000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 96, [101, 2, 53], ⟨37, true, (79351/200000)⟩⟩, ⟨.polynomial 1, [102, 100, 26], ⟨38, true, (103327/250000)⟩⟩, ⟨.polynomial 73, [12, 56, 60], ⟨58, true, (4289/8000)⟩⟩, ⟨.polynomial 74, [10, 53, 60], ⟨249, true, (562387/1000000)⟩⟩, ⟨.polynomial 75, [56, 100, 22], ⟨125, true, (512457/1000000)⟩⟩, ⟨.polynomial 77, [97, 95, 20], ⟨359, true, (304333/1000000)⟩⟩, ⟨.polynomial 97, [10, 35, 33], ⟨456, true, (177763/500000)⟩⟩, ⟨.polynomial 78, [94, 19, 92], ⟨148, true, (303777/1000000)⟩⟩]
def state113 : List Endpoint := [⟨148, true, (303777/1000000)⟩, ⟨456, true, (177763/500000)⟩, ⟨359, true, (304333/1000000)⟩, ⟨125, true, (512457/1000000)⟩, ⟨249, true, (562387/1000000)⟩, ⟨58, true, (4289/8000)⟩, ⟨38, true, (103327/250000)⟩, ⟨37, true, (79351/200000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 79, [37, 65, 29], ⟨469, true, (102787/250000)⟩⟩, ⟨.polynomial 80, [36, 67, 31], ⟨568, true, (39871/100000)⟩⟩, ⟨.polynomial 6, [11, 109, 111, 7, 90], ⟨56, true, (52459/250000)⟩⟩, ⟨.polynomial 7, [49, 73, 109, 11, 82], ⟨234, true, (28151/200000)⟩⟩, ⟨.polynomial 98, [51, 49, 50, 73, 84], ⟨239, true, (38053/125000)⟩⟩, ⟨.polynomial 8, [13, 108, 9, 109, 83], ⟨246, true, (224347/1000000)⟩⟩, ⟨.polynomial 10, [15, 108, 12, 69, 96], ⟨358, true, (200009/1000000)⟩⟩, ⟨.polynomial 11, [57, 0, 13, 108, 96], ⟨138, true, (172311/500000)⟩⟩]
def state114 : List Endpoint := [⟨138, true, (172311/500000)⟩, ⟨358, true, (200009/1000000)⟩, ⟨246, true, (224347/1000000)⟩, ⟨239, true, (38053/125000)⟩, ⟨234, true, (28151/200000)⟩, ⟨56, true, (52459/250000)⟩, ⟨568, true, (39871/100000)⟩, ⟨469, true, (102787/250000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 13, [59, 8, 57, 110, 48], ⟨48, true, (128327/500000)⟩⟩, ⟨.polynomial 14, [5, 9, 17, 111, 49], ⟨248, true, (35993/250000)⟩⟩, ⟨.polynomial 82, [18, 47, 4, 105, 34], ⟨247, true, (107503/500000)⟩⟩, ⟨.polynomial 16, [20, 105, 53, 13, 50], ⟨59, true, (141947/1000000)⟩⟩, ⟨.polynomial 84, [21, 47, 9, 112, 43], ⟨57, true, (201581/1000000)⟩⟩, ⟨.polynomial 17, [60, 107, 16, 15, 52], ⟨259, true, (24289/100000)⟩⟩, ⟨.polynomial 20, [22, 108, 59, 71, 94], ⟨149, true, (5331/25000)⟩⟩, ⟨.polynomial 101, [124, 53, 79, 114, 88], ⟨16, true, (50461/500000)⟩⟩]
def state115 : List Endpoint := [⟨16, true, (50461/500000)⟩, ⟨149, true, (5331/25000)⟩, ⟨259, true, (24289/100000)⟩, ⟨57, true, (201581/1000000)⟩, ⟨59, true, (141947/1000000)⟩, ⟨247, true, (107503/500000)⟩, ⟨248, true, (35993/250000)⟩, ⟨48, true, (128327/500000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 85, [125, 14, 123, 52, 50], ⟨368, true, (230283/1000000)⟩⟩, ⟨.polynomial 86, [77, 116, 121, 53, 89], ⟨236, true, (27101/250000)⟩⟩, ⟨.polynomial 121, [78, 56, 122, 19, 46], ⟨156, true, (138997/500000)⟩⟩, ⟨.polynomial 102, [123, 18, 122, 57, 47], ⟨169, true, (115713/500000)⟩⟩, ⟨.polynomial 102, [48, 94, 123, 58, 19], ⟨126, false, (95429/500000)⟩⟩, ⟨.polynomial 103, [121, 51, 64, 56, 37], ⟨578, true, (23851/200000)⟩⟩, ⟨.polynomial 122, [117, 57, 59, 76, 33], ⟨457, true, (118319/1000000)⟩⟩, ⟨.polynomial 104, [118, 52, 60, 64, 34], ⟨479, true, (133559/1000000)⟩⟩]
def state116 : List Endpoint := [⟨479, true, (133559/1000000)⟩, ⟨457, true, (118319/1000000)⟩, ⟨578, true, (23851/200000)⟩, ⟨126, false, (95429/500000)⟩, ⟨169, true, (115713/500000)⟩, ⟨156, true, (138997/500000)⟩, ⟨236, true, (27101/250000)⟩, ⟨368, true, (230283/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨479, true, (133559/1000000)⟩, ⟨457, true, (118319/1000000)⟩, ⟨578, true, (23851/200000)⟩, ⟨126, false, (95429/500000)⟩, ⟨169, true, (115713/500000)⟩, ⟨156, true, (138997/500000)⟩, ⟨236, true, (27101/250000)⟩, ⟨368, true, (230283/1000000)⟩, ⟨16, true, (50461/500000)⟩, ⟨149, true, (5331/25000)⟩, ⟨259, true, (24289/100000)⟩, ⟨57, true, (201581/1000000)⟩, ⟨59, true, (141947/1000000)⟩, ⟨247, true, (107503/500000)⟩, ⟨248, true, (35993/250000)⟩, ⟨48, true, (128327/500000)⟩, ⟨138, true, (172311/500000)⟩, ⟨358, true, (200009/1000000)⟩, ⟨246, true, (224347/1000000)⟩, ⟨239, true, (38053/125000)⟩, ⟨56, true, (52459/250000)⟩, ⟨469, true, (102787/250000)⟩, ⟨148, true, (303777/1000000)⟩, ⟨359, true, (304333/1000000)⟩, ⟨249, true, (562387/1000000)⟩, ⟨38, true, (103327/250000)⟩, ⟨37, true, (79351/200000)⟩, ⟨124, true, (740429/1000000)⟩, ⟨35, true, (735747/1000000)⟩, ⟨279, false, (168237/500000)⟩, ⟨127, false, (129047/250000)⟩, ⟨78, false, (349563/1000000)⟩, ⟨37, false, (108677/200000)⟩, ⟨478, true, (117777/1000000)⟩, ⟨127, true, (395733/1000000)⟩, ⟨579, true, (118333/1000000)⟩, ⟨256, false, (63519/250000)⟩, ⟨679, true, (160921/1000000)⟩, ⟨678, true, (162169/1000000)⟩, ⟨567, true, (119091/1000000)⟩, ⟨356, true, (418661/1000000)⟩, ⟨467, true, (3707/31250)⟩, ⟨146, true, (6332/15625)⟩, ⟨135, false, (790629/1000000)⟩, ⟨134, false, (775271/1000000)⟩, ⟨179, true, (102387/500000)⟩, ⟨15, true, (143931/1000000)⟩, ⟨129, true, (414743/1000000)⟩, ⟨235, true, (387941/1000000)⟩, ⟨49, true, (58879/125000)⟩, ⟨14, true, (383353/1000000)⟩, ⟨13, true, (286543/1000000)⟩, ⟨34, true, (537647/1000000)⟩, ⟨29, true, (177251/500000)⟩, ⟨28, true, (43823/125000)⟩, ⟨17, true, (197353/1000000)⟩, ⟨139, true, (35429/100000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨389, false, (3950484057/6875000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨39, false, (1072017028191/1375000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 30, 31, 32, 33, 37, 38, 41, 43, 44, 46, 47, 51, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 69, 71, 72, 73, 74, 75, 76, 77, 80, 83, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 128, [45, 52, 82, 50, 56, 92, 69], ⟨137, true, (256539/1000000)⟩⟩, ⟨.polynomial 24, [28, 92, 23, 95, 15, 9, 64], ⟨46, true, (28347/200000)⟩⟩, ⟨.polynomial 105, [83, 28, 19, 94, 88, 13, 33], ⟨345, true, (53099/250000)⟩⟩, ⟨.polynomial 123, [25, 29, 19, 95, 89, 58, 47], ⟨78, true, (55119/250000)⟩⟩, ⟨.polynomial 130, [52, 0, 88, 58, 93, 29, 72], ⟨237, true, (102623/500000)⟩⟩, ⟨.polynomial 106, [45, 1, 44, 30, 89, 96, 73], ⟨367, true, (98429/500000)⟩⟩, ⟨.polynomial 28, [4, 53, 27, 101, 55, 94, 72], ⟨69, true, (6817/40000)⟩⟩, ⟨.polynomial 126, [93, 101, 22, 13, 32, 25, 81], ⟨268, true, (41689/250000)⟩⟩]
def state117 : List Endpoint := [⟨268, true, (41689/250000)⟩, ⟨69, true, (6817/40000)⟩, ⟨367, true, (98429/500000)⟩, ⟨237, true, (102623/500000)⟩, ⟨78, true, (55119/250000)⟩, ⟨345, true, (53099/250000)⟩, ⟨46, true, (28347/200000)⟩, ⟨137, true, (256539/1000000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 29, [36, 95, 31, 102, 20, 14, 79], ⟨256, true, (71901/500000)⟩⟩, ⟨.polynomial 107, [94, 96, 87, 15, 32, 97, 45], ⟨139, true, (178613/500000)⟩⟩, ⟨.polynomial 108, [88, 5, 0, 99, 33, 44, 53], ⟨279, true, (218489/1000000)⟩⟩, ⟨.polynomial 109, [89, 24, 20, 100, 91, 45, 40], ⟨145, true, (7117/31250)⟩⟩, ⟨.polynomial 31, [64, 99, 10, 31, 105, 36, 87], ⟨346, true, (307229/1000000)⟩⟩, ⟨.polynomial 129, [63, 2, 92, 66, 105, 60, 78], ⟨17, true, (40049/200000)⟩⟩, ⟨.polynomial 127, [56, 3, 55, 61, 93, 101, 79], ⟨167, true, (94379/500000)⟩⟩, ⟨.polynomial 37, [43, 48, 32, 107, 40, 16, 83], ⟨347, true, (101039/500000)⟩⟩]
def state118 : List Endpoint := [⟨347, true, (101039/500000)⟩, ⟨167, true, (94379/500000)⟩, ⟨17, true, (40049/200000)⟩, ⟨346, true, (307229/1000000)⟩, ⟨145, true, (7117/31250)⟩, ⟨279, true, (218489/1000000)⟩, ⟨139, true, (178613/500000)⟩, ⟨256, true, (71901/500000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 38, [43, 51, 25, 105, 63, 17, 81], ⟨157, true, (201821/1000000)⟩⟩, ⟨.polynomial 125, [45, 62, 63, 99, 68, 52, 60], ⟨79, true, (31297/125000)⟩⟩, ⟨.polynomial 43, [112, 109, 10], ⟨28, true, (88189/250000)⟩⟩, ⟨.polynomial 44, [113, 12, 106], ⟨29, true, (14257/40000)⟩⟩, ⟨.polynomial 45, [113, 18, 7], ⟨34, true, (135491/250000)⟩⟩, ⟨.polynomial 113, [114, 29, 104], ⟨13, true, (143461/500000)⟩⟩, ⟨.polynomial 47, [115, 113, 29], ⟨38, true, (416283/1000000)⟩⟩, ⟨.polynomial 49, [115, 9, 102], ⟨14, true, (77249/200000)⟩⟩]
def state119 : List Endpoint := [⟨14, true, (77249/200000)⟩, ⟨38, true, (416283/1000000)⟩, ⟨13, true, (143461/500000)⟩, ⟨34, true, (135491/250000)⟩, ⟨29, true, (14257/40000)⟩, ⟨28, true, (88189/250000)⟩, ⟨79, true, (31297/125000)⟩, ⟨157, true, (201821/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 50, [116, 6, 24], ⟨49, true, (95387/200000)⟩⟩, ⟨.polynomial 51, [36, 21, 27], ⟨58, true, (8458/15625)⟩⟩, ⟨.polynomial 52, [21, 115, 110], ⟨235, true, (195623/500000)⟩⟩, ⟨.polynomial 92, [33, 115, 110], ⟨123, true, (73601/250000)⟩⟩, ⟨.polynomial 93, [41, 117, 29], ⟨245, true, (17053/40000)⟩⟩, ⟨.polynomial 53, [42, 18, 29], ⟨249, true, (283527/500000)⟩⟩, ⟨.polynomial 115, [21, 118, 35], ⟨125, true, (128699/250000)⟩⟩, ⟨.polynomial 57, [119, 118, 35], ⟨129, true, (208713/500000)⟩⟩]
def state120 : List Endpoint := [⟨129, true, (208713/500000)⟩, ⟨125, true, (128699/250000)⟩, ⟨249, true, (283527/500000)⟩, ⟨245, true, (17053/40000)⟩, ⟨123, true, (73601/250000)⟩, ⟨235, true, (195623/500000)⟩, ⟨58, true, (8458/15625)⟩, ⟨49, true, (95387/200000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 117, [73, 32, 69], ⟨469, true, (25819/62500)⟩⟩, ⟨.polynomial 118, [72, 35, 71], ⟨568, true, (80103/200000)⟩⟩, ⟨.polynomial 119, [11, 66], ⟨378, true, (97583/500000)⟩⟩, ⟨.polynomial 60, [11, 105], ⟨15, true, (145017/1000000)⟩⟩, ⟨.polynomial 94, [4, 66], ⟨179, true, (517/2500)⟩⟩, ⟨.polynomial 62, [60, 97], ⟨589, true, (13339/100000)⟩⟩, ⟨.polynomial 120, [26], ⟨134, false, (24133/31250)⟩⟩, ⟨.polynomial 95, [36], ⟨135, false, (196901/250000)⟩⟩]
def state121 : List Endpoint := [⟨135, false, (196901/250000)⟩, ⟨134, false, (24133/31250)⟩, ⟨589, true, (13339/100000)⟩, ⟨179, true, (517/2500)⟩, ⟨15, true, (145017/1000000)⟩, ⟨378, true, (97583/500000)⟩, ⟨568, true, (80103/200000)⟩, ⟨469, true, (25819/62500)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨135, false, (196901/250000)⟩, ⟨134, false, (24133/31250)⟩, ⟨589, true, (13339/100000)⟩, ⟨179, true, (517/2500)⟩, ⟨15, true, (145017/1000000)⟩, ⟨378, true, (97583/500000)⟩, ⟨568, true, (80103/200000)⟩, ⟨469, true, (25819/62500)⟩, ⟨129, true, (208713/500000)⟩, ⟨125, true, (128699/250000)⟩, ⟨249, true, (283527/500000)⟩, ⟨245, true, (17053/40000)⟩, ⟨123, true, (73601/250000)⟩, ⟨235, true, (195623/500000)⟩, ⟨58, true, (8458/15625)⟩, ⟨49, true, (95387/200000)⟩, ⟨14, true, (77249/200000)⟩, ⟨38, true, (416283/1000000)⟩, ⟨13, true, (143461/500000)⟩, ⟨34, true, (135491/250000)⟩, ⟨29, true, (14257/40000)⟩, ⟨28, true, (88189/250000)⟩, ⟨157, true, (201821/1000000)⟩, ⟨347, true, (101039/500000)⟩, ⟨167, true, (94379/500000)⟩, ⟨17, true, (40049/200000)⟩, ⟨145, true, (7117/31250)⟩, ⟨279, true, (218489/1000000)⟩, ⟨139, true, (178613/500000)⟩, ⟨256, true, (71901/500000)⟩, ⟨268, true, (41689/250000)⟩, ⟨69, true, (6817/40000)⟩, ⟨367, true, (98429/500000)⟩, ⟨78, true, (55119/250000)⟩, ⟨345, true, (53099/250000)⟩, ⟨46, true, (28347/200000)⟩, ⟨137, true, (256539/1000000)⟩, ⟨479, true, (133559/1000000)⟩, ⟨457, true, (118319/1000000)⟩, ⟨578, true, (23851/200000)⟩, ⟨126, false, (95429/500000)⟩, ⟨169, true, (115713/500000)⟩, ⟨236, true, (27101/250000)⟩, ⟨368, true, (230283/1000000)⟩, ⟨16, true, (50461/500000)⟩, ⟨149, true, (5331/25000)⟩, ⟨259, true, (24289/100000)⟩, ⟨57, true, (201581/1000000)⟩, ⟨59, true, (141947/1000000)⟩, ⟨247, true, (107503/500000)⟩, ⟨248, true, (35993/250000)⟩, ⟨48, true, (128327/500000)⟩, ⟨358, true, (200009/1000000)⟩, ⟨246, true, (224347/1000000)⟩, ⟨56, true, (52459/250000)⟩, ⟨148, true, (303777/1000000)⟩, ⟨359, true, (304333/1000000)⟩, ⟨124, true, (740429/1000000)⟩, ⟨35, true, (735747/1000000)⟩, ⟨478, true, (117777/1000000)⟩, ⟨579, true, (118333/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨349, false, (20155477599/31250000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨245, false, (329547706561/500000000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 62, 63, 67, 68, 73, 75, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 30, 93, 96, 16, 57, 55], ⟨146, true, (81333/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 31, 94, 97, 95, 50, 60], ⟨467, true, (29709/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 91, 33, 98, 60, 15, 58], ⟨356, true, (210183/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 92, 34, 99, 50, 94, 63], ⟨567, true, (59653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [79, 1, 58, 99, 79], ⟨36, false, (42311/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [80, 2, 59, 100, 80], ⟨56, false, (328391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 3, 60, 101, 57, 94, 89], ⟨468, true, (174727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 50, 100, 102, 65, 21], ⟨56, true, (52673/250000)⟩⟩]
def state122 : List Endpoint := [⟨56, true, (52673/250000)⟩, ⟨468, true, (174727/1000000)⟩, ⟨56, false, (328391/1000000)⟩, ⟨36, false, (42311/200000)⟩, ⟨567, true, (59653/500000)⟩, ⟨356, true, (210183/500000)⟩, ⟨467, true, (29709/250000)⟩, ⟨146, true, (81333/200000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [82, 51, 101, 103, 83, 60], ⟨356, false, (531009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [83, 52, 102, 104, 57, 65, 11], ⟨569, true, (5159/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [83, 48, 57, 104, 103, 3, 16], ⟨678, true, (163547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [81, 49, 102, 60, 100, 18, 1], ⟨679, true, (161683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [81, 11, 102, 65, 81], ⟨246, false, (5104/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [82, 12, 103, 66, 24, 80], ⟨256, false, (252461/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [83, 13, 104, 67, 23, 40], ⟨156, true, (278983/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [80, 56, 104, 105, 72, 25], ⟨246, true, (4503/20000)⟩⟩]
def state123 : List Endpoint := [⟨246, true, (4503/20000)⟩, ⟨156, true, (278983/1000000)⟩, ⟨256, false, (252461/1000000)⟩, ⟨246, false, (5104/15625)⟩, ⟨679, true, (161683/1000000)⟩, ⟨678, true, (163547/1000000)⟩, ⟨569, true, (5159/31250)⟩, ⟨356, false, (531009/1000000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [81, 57, 105, 106, 85, 61], ⟨146, false, (505013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [18, 98, 53, 40, 73, 99, 97], ⟨579, true, (2369/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [82, 55, 102, 41, 30, 75, 26], ⟨127, true, (397261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [83, 56, 103, 42, 61, 3, 108], ⟨267, true, (28811/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 42, 56, 106, 108, 103, 75], ⟨478, true, (1842/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 17, 53, 107, 96, 16], ⟨37, false, (542261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 18, 54, 108, 80, 14], ⟨57, true, (101103/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 19, 55, 109, 40, 94, 116], ⟨78, false, (348037/1000000)⟩⟩]
def state124 : List Endpoint := [⟨78, false, (348037/1000000)⟩, ⟨57, true, (101103/500000)⟩, ⟨37, false, (542261/1000000)⟩, ⟨478, true, (1842/15625)⟩, ⟨267, true, (28811/250000)⟩, ⟨127, true, (397261/1000000)⟩, ⟨579, true, (2369/20000)⟩, ⟨146, false, (505013/1000000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def kept125 : List Endpoint := [⟨78, false, (348037/1000000)⟩, ⟨57, true, (101103/500000)⟩, ⟨37, false, (542261/1000000)⟩, ⟨478, true, (1842/15625)⟩, ⟨267, true, (28811/250000)⟩, ⟨127, true, (397261/1000000)⟩, ⟨579, true, (2369/20000)⟩, ⟨146, false, (505013/1000000)⟩, ⟨246, true, (4503/20000)⟩, ⟨156, true, (278983/1000000)⟩, ⟨256, false, (252461/1000000)⟩, ⟨246, false, (5104/15625)⟩, ⟨679, true, (161683/1000000)⟩, ⟨678, true, (163547/1000000)⟩, ⟨356, false, (531009/1000000)⟩, ⟨56, true, (52673/250000)⟩, ⟨56, false, (328391/1000000)⟩, ⟨567, true, (59653/500000)⟩, ⟨356, true, (210183/500000)⟩, ⟨467, true, (29709/250000)⟩, ⟨146, true, (81333/200000)⟩, ⟨135, false, (196901/250000)⟩, ⟨134, false, (24133/31250)⟩, ⟨179, true, (517/2500)⟩, ⟨15, true, (145017/1000000)⟩, ⟨378, true, (97583/500000)⟩, ⟨129, true, (208713/500000)⟩, ⟨123, true, (73601/250000)⟩, ⟨235, true, (195623/500000)⟩, ⟨49, true, (95387/200000)⟩, ⟨14, true, (77249/200000)⟩, ⟨38, true, (416283/1000000)⟩, ⟨13, true, (143461/500000)⟩, ⟨34, true, (135491/250000)⟩, ⟨29, true, (14257/40000)⟩, ⟨28, true, (88189/250000)⟩, ⟨157, true, (201821/1000000)⟩, ⟨167, true, (94379/500000)⟩, ⟨17, true, (40049/200000)⟩, ⟨145, true, (7117/31250)⟩, ⟨279, true, (218489/1000000)⟩, ⟨139, true, (178613/500000)⟩, ⟨256, true, (71901/500000)⟩, ⟨367, true, (98429/500000)⟩, ⟨78, true, (55119/250000)⟩, ⟨345, true, (53099/250000)⟩, ⟨46, true, (28347/200000)⟩, ⟨479, true, (133559/1000000)⟩, ⟨578, true, (23851/200000)⟩, ⟨126, false, (95429/500000)⟩, ⟨16, true, (50461/500000)⟩, ⟨259, true, (24289/100000)⟩, ⟨248, true, (35993/250000)⟩, ⟨124, true, (740429/1000000)⟩, ⟨156, false, (241123/500000)⟩, ⟨346, false, (125943/250000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked125 : references state124 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 61, 63, 64, 68, 70, 74, 81, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept125 := by decide +kernel

def steps125 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [14, 17, 43, 77, 14], ⟨367, false, (318703/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 38, 20, 73, 54, 9], ⟨247, true, (107847/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 39, 21, 74, 63, 51], ⟨127, false, (102971/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 40, 22, 75, 63, 29, 83], ⟨279, false, (2679/8000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [11, 41, 23, 76, 26, 80], ⟨137, false, (86239/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 42, 24, 77, 12], ⟨167, false, (293177/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 76, 54, 42, 21, 56, 90], ⟨67, true, (55017/500000)⟩⟩, ⟨.polynomial 65, [0, 24], ⟨35, true, (73619/100000)⟩⟩]
def state125 : List Endpoint := [⟨35, true, (73619/100000)⟩, ⟨67, true, (55017/500000)⟩, ⟨167, false, (293177/1000000)⟩, ⟨137, false, (86239/200000)⟩, ⟨279, false, (2679/8000)⟩, ⟨127, false, (102971/200000)⟩, ⟨247, true, (107847/500000)⟩, ⟨367, false, (318703/1000000)⟩] ++ kept125
theorem checked125 : replayWithCorners facts clauses kept125 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.polynomial 66, [12, 27], ⟨124, true, (74093/100000)⟩⟩, ⟨.polynomial 69, [96, 2, 13], ⟨27, true, (159139/500000)⟩⟩, ⟨.polynomial 96, [96, 3, 53], ⟨37, true, (99973/250000)⟩⟩, ⟨.polynomial 73, [12, 55, 59], ⟨58, true, (541937/1000000)⟩⟩, ⟨.polynomial 74, [10, 52, 59], ⟨249, true, (283871/500000)⟩⟩, ⟨.polynomial 75, [55, 94, 22], ⟨125, true, (103157/200000)⟩⟩, ⟨.polynomial 77, [91, 89, 20], ⟨359, true, (6089/20000)⟩⟩, ⟨.polynomial 78, [87, 18, 85], ⟨148, true, (18993/62500)⟩⟩]
def state126 : List Endpoint := [⟨148, true, (18993/62500)⟩, ⟨359, true, (6089/20000)⟩, ⟨125, true, (103157/200000)⟩, ⟨249, true, (283871/500000)⟩, ⟨58, true, (541937/1000000)⟩, ⟨37, true, (99973/250000)⟩, ⟨27, true, (159139/500000)⟩, ⟨124, true, (74093/100000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def steps127 : List Step := [⟨.polynomial 79, [35, 63, 28], ⟨469, true, (207039/500000)⟩⟩, ⟨.polynomial 80, [34, 65, 30], ⟨568, true, (100527/250000)⟩⟩, ⟨.polynomial 6, [10, 102, 104, 6, 83], ⟨56, true, (52717/250000)⟩⟩, ⟨.polynomial 7, [46, 71, 102, 10, 77], ⟨234, true, (35323/250000)⟩⟩, ⟨.polynomial 98, [48, 46, 47, 71, 79], ⟨239, true, (154487/500000)⟩⟩, ⟨.polynomial 8, [12, 101, 8, 102, 78], ⟨246, true, (45071/200000)⟩⟩, ⟨.polynomial 10, [14, 101, 53, 67, 89], ⟨358, true, (50623/250000)⟩⟩, ⟨.polynomial 11, [55, 0, 54, 101, 89], ⟨138, true, (347549/1000000)⟩⟩]
def state127 : List Endpoint := [⟨138, true, (347549/1000000)⟩, ⟨358, true, (50623/250000)⟩, ⟨246, true, (45071/200000)⟩, ⟨239, true, (154487/500000)⟩, ⟨234, true, (35323/250000)⟩, ⟨56, true, (52717/250000)⟩, ⟨568, true, (100527/250000)⟩, ⟨469, true, (207039/500000)⟩] ++ state126
theorem checked127 : replayWithCorners facts clauses state126 steps127 = some state127 := by
  decide +kernel

def steps128 : List Step := [⟨.polynomial 13, [57, 8, 54, 103, 46], ⟨48, true, (12989/50000)⟩⟩, ⟨.polynomial 14, [5, 9, 16, 104, 47], ⟨248, true, (72413/500000)⟩⟩, ⟨.polynomial 82, [17, 45, 4, 98, 33], ⟨247, true, (4317/20000)⟩⟩, ⟨.polynomial 84, [19, 44, 8, 104, 41], ⟨57, true, (6323/31250)⟩⟩, ⟨.polynomial 20, [19, 99, 54, 67, 87], ⟨149, true, (863/4000)⟩⟩, ⟨.polynomial 101, [115, 49, 75, 105, 84], ⟨16, true, (50619/500000)⟩⟩, ⟨.polynomial 85, [116, 12, 114, 48, 46], ⟨368, true, (232923/1000000)⟩⟩, ⟨.polynomial 86, [73, 107, 112, 49, 85], ⟨236, true, (54399/500000)⟩⟩]
def state128 : List Endpoint := [⟨236, true, (54399/500000)⟩, ⟨368, true, (232923/1000000)⟩, ⟨16, true, (50619/500000)⟩, ⟨149, true, (863/4000)⟩, ⟨57, true, (6323/31250)⟩, ⟨247, true, (4317/20000)⟩, ⟨248, true, (72413/500000)⟩, ⟨48, true, (12989/50000)⟩] ++ state127
theorem checked128 : replayWithCorners facts clauses state127 steps128 = some state128 := by
  decide +kernel

def kept129 : List Endpoint := [⟨236, true, (54399/500000)⟩, ⟨368, true, (232923/1000000)⟩, ⟨16, true, (50619/500000)⟩, ⟨149, true, (863/4000)⟩, ⟨57, true, (6323/31250)⟩, ⟨247, true, (4317/20000)⟩, ⟨248, true, (72413/500000)⟩, ⟨48, true, (12989/50000)⟩, ⟨138, true, (347549/1000000)⟩, ⟨358, true, (50623/250000)⟩, ⟨246, true, (45071/200000)⟩, ⟨239, true, (154487/500000)⟩, ⟨56, true, (52717/250000)⟩, ⟨469, true, (207039/500000)⟩, ⟨148, true, (18993/62500)⟩, ⟨359, true, (6089/20000)⟩, ⟨125, true, (103157/200000)⟩, ⟨249, true, (283871/500000)⟩, ⟨37, true, (99973/250000)⟩, ⟨27, true, (159139/500000)⟩, ⟨124, true, (74093/100000)⟩, ⟨35, true, (73619/100000)⟩, ⟨67, true, (55017/500000)⟩, ⟨167, false, (293177/1000000)⟩, ⟨137, false, (86239/200000)⟩, ⟨279, false, (2679/8000)⟩, ⟨127, false, (102971/200000)⟩, ⟨367, false, (318703/1000000)⟩, ⟨78, false, (348037/1000000)⟩, ⟨37, false, (542261/1000000)⟩, ⟨478, true, (1842/15625)⟩, ⟨127, true, (397261/1000000)⟩, ⟨579, true, (2369/20000)⟩, ⟨256, false, (252461/1000000)⟩, ⟨246, false, (5104/15625)⟩, ⟨679, true, (161683/1000000)⟩, ⟨678, true, (163547/1000000)⟩, ⟨567, true, (59653/500000)⟩, ⟨356, true, (210183/500000)⟩, ⟨467, true, (29709/250000)⟩, ⟨146, true, (81333/200000)⟩, ⟨135, false, (196901/250000)⟩, ⟨134, false, (24133/31250)⟩, ⟨179, true, (517/2500)⟩, ⟨15, true, (145017/1000000)⟩, ⟨378, true, (97583/500000)⟩, ⟨129, true, (208713/500000)⟩, ⟨235, true, (195623/500000)⟩, ⟨49, true, (95387/200000)⟩, ⟨14, true, (77249/200000)⟩, ⟨38, true, (416283/1000000)⟩, ⟨13, true, (143461/500000)⟩, ⟨34, true, (135491/250000)⟩, ⟨29, true, (14257/40000)⟩, ⟨28, true, (88189/250000)⟩, ⟨157, true, (201821/1000000)⟩, ⟨17, true, (40049/200000)⟩, ⟨139, true, (178613/500000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨58, false, (15257115781/20000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked129 : references state128 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 42, 43, 44, 45, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 73, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept129 := by decide +kernel

def steps129 : List Step := [⟨.polynomial 102, [82, 13, 81, 40, 34], ⟨169, true, (58417/250000)⟩⟩, ⟨.polynomial 103, [79, 37, 46, 38, 28], ⟨578, true, (7549/62500)⟩⟩, ⟨.polynomial 122, [75, 39, 41, 57, 25], ⟨457, true, (119651/1000000)⟩⟩, ⟨.polynomial 104, [76, 38, 42, 46, 26], ⟨479, true, (16889/125000)⟩⟩, ⟨.polynomial 128, [47, 56, 80, 53, 61, 89, 68], ⟨137, true, (130081/500000)⟩⟩, ⟨.polynomial 24, [25, 89, 19, 92, 11, 7, 65], ⟨46, true, (5679/40000)⟩⟩, ⟨.polynomial 105, [81, 24, 15, 91, 86, 10, 34], ⟨345, true, (215031/1000000)⟩⟩, ⟨.polynomial 123, [21, 25, 15, 92, 87, 63, 49], ⟨78, true, (223329/1000000)⟩⟩]
def state129 : List Endpoint := [⟨78, true, (223329/1000000)⟩, ⟨345, true, (215031/1000000)⟩, ⟨46, true, (5679/40000)⟩, ⟨137, true, (130081/500000)⟩, ⟨479, true, (16889/125000)⟩, ⟨457, true, (119651/1000000)⟩, ⟨578, true, (7549/62500)⟩, ⟨169, true, (58417/250000)⟩] ++ kept129
theorem checked129 : replayWithCorners facts clauses kept129 steps129 = some state129 := by
  decide +kernel

def steps130 : List Step := [⟨.polynomial 130, [55, 0, 86, 62, 91, 58, 71], ⟨237, true, (52073/250000)⟩⟩, ⟨.polynomial 106, [47, 1, 46, 59, 87, 93, 72], ⟨367, true, (39901/200000)⟩⟩, ⟨.polynomial 28, [4, 56, 23, 98, 58, 92, 72], ⟨69, true, (172001/1000000)⟩⟩, ⟨.polynomial 126, [91, 98, 18, 11, 61, 21, 79], ⟨268, true, (21091/125000)⟩⟩, ⟨.polynomial 107, [91, 93, 84, 12, 27, 94, 45], ⟨139, true, (359699/1000000)⟩⟩, ⟨.polynomial 108, [85, 4, 0, 96, 28, 44, 54], ⟨279, true, (22063/100000)⟩⟩, ⟨.polynomial 109, [86, 19, 17, 97, 88, 45, 39], ⟨145, true, (230187/1000000)⟩⟩, ⟨.polynomial 31, [67, 96, 9, 26, 101, 32, 84], ⟨346, true, (310647/1000000)⟩⟩]
def state130 : List Endpoint := [⟨346, true, (310647/1000000)⟩, ⟨145, true, (230187/1000000)⟩, ⟨279, true, (22063/100000)⟩, ⟨139, true, (359699/1000000)⟩, ⟨268, true, (21091/125000)⟩, ⟨69, true, (172001/1000000)⟩, ⟨367, true, (39901/200000)⟩, ⟨237, true, (52073/250000)⟩] ++ state129
theorem checked130 : replayWithCorners facts clauses state129 steps130 = some state130 := by
  decide +kernel

def steps131 : List Step := [⟨.polynomial 129, [65, 2, 89, 69, 101, 62, 77], ⟨17, true, (101339/500000)⟩⟩, ⟨.polynomial 127, [57, 3, 56, 63, 90, 98, 78], ⟨167, true, (38161/200000)⟩⟩, ⟨.polynomial 131, [34, 94, 90, 9, 64, 96, 42], ⟨259, true, (246199/1000000)⟩⟩, ⟨.polynomial 37, [40, 49, 28, 104, 69, 16, 82], ⟨347, true, (40749/200000)⟩⟩, ⟨.polynomial 38, [40, 52, 23, 103, 66, 17, 81], ⟨157, true, (203437/1000000)⟩⟩, ⟨.polynomial 125, [42, 64, 65, 97, 72, 53, 62], ⟨79, true, (126787/500000)⟩⟩, ⟨.polynomial 42, [109, 16, 32], ⟨24, true, (46033/100000)⟩⟩, ⟨.polynomial 44, [110, 12, 104], ⟨29, true, (358001/1000000)⟩⟩]
def state131 : List Endpoint := [⟨29, true, (358001/1000000)⟩, ⟨24, true, (46033/100000)⟩, ⟨79, true, (126787/500000)⟩, ⟨157, true, (203437/1000000)⟩, ⟨347, true, (40749/200000)⟩, ⟨259, true, (246199/1000000)⟩, ⟨167, true, (38161/200000)⟩, ⟨17, true, (101339/500000)⟩] ++ state130
theorem checked131 : replayWithCorners facts clauses state130 steps131 = some state131 := by
  decide +kernel

def kept132 : List Endpoint := [⟨29, true, (358001/1000000)⟩, ⟨24, true, (46033/100000)⟩, ⟨79, true, (126787/500000)⟩, ⟨157, true, (203437/1000000)⟩, ⟨347, true, (40749/200000)⟩, ⟨259, true, (246199/1000000)⟩, ⟨167, true, (38161/200000)⟩, ⟨17, true, (101339/500000)⟩, ⟨346, true, (310647/1000000)⟩, ⟨145, true, (230187/1000000)⟩, ⟨279, true, (22063/100000)⟩, ⟨268, true, (21091/125000)⟩, ⟨69, true, (172001/1000000)⟩, ⟨367, true, (39901/200000)⟩, ⟨237, true, (52073/250000)⟩, ⟨78, true, (223329/1000000)⟩, ⟨345, true, (215031/1000000)⟩, ⟨46, true, (5679/40000)⟩, ⟨137, true, (130081/500000)⟩, ⟨479, true, (16889/125000)⟩, ⟨457, true, (119651/1000000)⟩, ⟨578, true, (7549/62500)⟩, ⟨169, true, (58417/250000)⟩, ⟨368, true, (232923/1000000)⟩, ⟨16, true, (50619/500000)⟩, ⟨149, true, (863/4000)⟩, ⟨57, true, (6323/31250)⟩, ⟨247, true, (4317/20000)⟩, ⟨48, true, (12989/50000)⟩, ⟨358, true, (50623/250000)⟩, ⟨56, true, (52717/250000)⟩, ⟨148, true, (18993/62500)⟩, ⟨359, true, (6089/20000)⟩, ⟨27, true, (159139/500000)⟩, ⟨124, true, (74093/100000)⟩, ⟨35, true, (73619/100000)⟩, ⟨67, true, (55017/500000)⟩, ⟨127, false, (102971/200000)⟩, ⟨37, false, (542261/1000000)⟩, ⟨478, true, (1842/15625)⟩, ⟨579, true, (2369/20000)⟩, ⟨678, true, (163547/1000000)⟩, ⟨567, true, (59653/500000)⟩, ⟨467, true, (29709/250000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked132 : references state131 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 33, 36, 38, 39, 43, 44, 45, 46, 50, 53, 54, 56, 60, 61, 63, 82, 83, 86, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept132 := by decide +kernel

def steps132 : List Step := [⟨.polynomial 45, [66, 17, 8], ⟨34, true, (272811/500000)⟩⟩, ⟨.polynomial 113, [67, 25, 59], ⟨13, true, (143619/500000)⟩⟩, ⟨.polynomial 46, [68, 38, 15], ⟨37, true, (402539/1000000)⟩⟩, ⟨.polynomial 47, [69, 67, 26], ⟨38, true, (418923/1000000)⟩⟩, ⟨.polynomial 49, [69, 11, 58], ⟨14, true, (194339/500000)⟩⟩, ⟨.polynomial 50, [70, 7, 24], ⟨49, true, (240843/500000)⟩⟩, ⟨.polynomial 51, [32, 21, 27], ⟨58, true, (546449/1000000)⟩⟩, ⟨.polynomial 52, [21, 70, 66], ⟨235, true, (98573/250000)⟩⟩]
def state132 : List Endpoint := [⟨235, true, (98573/250000)⟩, ⟨58, true, (546449/1000000)⟩, ⟨49, true, (240843/500000)⟩, ⟨14, true, (194339/500000)⟩, ⟨38, true, (418923/1000000)⟩, ⟨37, true, (402539/1000000)⟩, ⟨13, true, (143619/500000)⟩, ⟨34, true, (272811/500000)⟩] ++ kept132
theorem checked132 : replayWithCorners facts clauses kept132 steps132 = some state132 := by
  decide +kernel

def steps133 : List Step := [⟨.polynomial 93, [35, 71, 28], ⟨245, true, (428501/1000000)⟩⟩, ⟨.polynomial 53, [36, 19, 28], ⟨249, true, (71449/125000)⟩⟩, ⟨.polynomial 57, [72, 71, 32], ⟨129, true, (104917/250000)⟩⟩, ⟨.polynomial 58, [15, 68, 30], ⟨349, true, (431857/1000000)⟩⟩, ⟨.polynomial 116, [32, 55, 54], ⟨456, true, (357793/1000000)⟩⟩, ⟨.polynomial 118, [55, 34, 54], ⟨568, true, (403637/1000000)⟩⟩, ⟨.polynomial 119, [10, 52], ⟨378, true, (3076/15625)⟩⟩, ⟨.polynomial 94, [4, 52], ⟨179, true, (208457/1000000)⟩⟩]
def state133 : List Endpoint := [⟨179, true, (208457/1000000)⟩, ⟨378, true, (3076/15625)⟩, ⟨568, true, (403637/1000000)⟩, ⟨456, true, (357793/1000000)⟩, ⟨349, true, (431857/1000000)⟩, ⟨129, true, (104917/250000)⟩, ⟨249, true, (71449/125000)⟩, ⟨245, true, (428501/1000000)⟩] ++ state132
theorem checked133 : replayWithCorners facts clauses state132 steps133 = some state133 := by
  decide +kernel

def steps134 : List Step := [⟨.polynomial 120, [25], ⟨134, false, (769813/1000000)⟩⟩, ⟨.polynomial 95, [33], ⟨135, false, (784969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 29, 82, 85, 13, 52, 49], ⟨146, true, (203947/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 30, 83, 86, 84, 46, 58], ⟨467, true, (23801/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 81, 32, 87, 55, 12, 52], ⟨356, true, (421901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [71, 82, 33, 88, 47, 84, 61], ⟨567, true, (119477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 1, 52, 88, 50, 82, 78], ⟨468, true, (11037/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [71, 46, 87, 89, 58, 16], ⟨56, true, (52903/250000)⟩⟩]
def state134 : List Endpoint := [⟨56, true, (52903/250000)⟩, ⟨468, true, (11037/62500)⟩, ⟨567, true, (119477/1000000)⟩, ⟨356, true, (421901/1000000)⟩, ⟨467, true, (23801/200000)⟩, ⟨146, true, (203947/500000)⟩, ⟨135, false, (784969/1000000)⟩, ⟨134, false, (769813/1000000)⟩] ++ state133
theorem checked134 : replayWithCorners facts clauses state133 steps134 = some state134 := by
  decide +kernel

def steps135 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [72, 47, 88, 90, 73, 53], ⟨356, false, (2653/5000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [72, 45, 51, 90, 89, 2, 11], ⟨678, true, (164689/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [71, 48, 87, 88, 60, 16], ⟨246, true, (113009/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [72, 49, 88, 89, 73, 52], ⟨146, false, (504581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [11, 82, 46, 32, 60, 83, 81], ⟨579, true, (7409/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [11, 32, 47, 88, 89, 85, 60], ⟨478, true, (23597/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 8, 43, 89, 65, 6], ⟨57, true, (10143/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 37, 11, 85, 65, 4], ⟨247, true, (43281/200000)⟩⟩]
def state135 : List Endpoint := [⟨247, true, (43281/200000)⟩, ⟨57, true, (10143/50000)⟩, ⟨478, true, (23597/200000)⟩, ⟨579, true, (7409/62500)⟩, ⟨146, false, (504581/1000000)⟩, ⟨246, true, (113009/500000)⟩, ⟨678, true, (164689/1000000)⟩, ⟨356, false, (2653/5000)⟩] ++ state134
theorem checked135 : replayWithCorners facts clauses state134 steps135 = some state135 := by
  decide +kernel

def kept136 : List Endpoint := [⟨247, true, (43281/200000)⟩, ⟨57, true, (10143/50000)⟩, ⟨478, true, (23597/200000)⟩, ⟨579, true, (7409/62500)⟩, ⟨678, true, (164689/1000000)⟩, ⟨56, true, (52903/250000)⟩, ⟨567, true, (119477/1000000)⟩, ⟨467, true, (23801/200000)⟩, ⟨146, true, (203947/500000)⟩, ⟨134, false, (769813/1000000)⟩, ⟨179, true, (208457/1000000)⟩, ⟨378, true, (3076/15625)⟩, ⟨456, true, (357793/1000000)⟩, ⟨349, true, (431857/1000000)⟩, ⟨129, true, (104917/250000)⟩, ⟨245, true, (428501/1000000)⟩, ⟨49, true, (240843/500000)⟩, ⟨14, true, (194339/500000)⟩, ⟨38, true, (418923/1000000)⟩, ⟨37, true, (402539/1000000)⟩, ⟨13, true, (143619/500000)⟩, ⟨34, true, (272811/500000)⟩, ⟨29, true, (358001/1000000)⟩, ⟨24, true, (46033/100000)⟩, ⟨157, true, (203437/1000000)⟩, ⟨259, true, (246199/1000000)⟩, ⟨145, true, (230187/1000000)⟩, ⟨78, true, (223329/1000000)⟩, ⟨578, true, (7549/62500)⟩, ⟨16, true, (50619/500000)⟩, ⟨149, true, (863/4000)⟩, ⟨48, true, (12989/50000)⟩, ⟨148, true, (18993/62500)⟩, ⟨359, true, (6089/20000)⟩, ⟨27, true, (159139/500000)⟩, ⟨124, true, (74093/100000)⟩, ⟨35, true, (73619/100000)⟩, ⟨158, false, (698016301657/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked136 : references state135 [0, 1, 2, 3, 6, 8, 10, 12, 13, 15, 16, 17, 19, 20, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 41, 47, 53, 56, 57, 60, 63, 64, 65, 66, 67, 76, 84, 85, 86, 88, 89, 92, 93, 94, 95, 96, 97, 98, 100] = some kept136 := by decide +kernel

def steps136 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [37, 38, 28, 24, 5, 29, 47], ⟨67, true, (27557/250000)⟩⟩]
def state136 : List Endpoint := [⟨67, true, (27557/250000)⟩] ++ kept136
theorem checked136 : replayWithCorners facts clauses kept136 steps136 = some state136 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-46033/100000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-358001/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-418923/1000000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-272811/500000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-73619/100000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-143619/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-12989/50000),[])]
def factor8 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-240843/500000),[])]
def factor9 : Polynomial := [(1,[5]), (-1,[0]), ((-194339/500000),[])]
def factor10 : Polynomial := [((571499/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor11 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-74093/100000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-246199/1000000),[])]
def factor13 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-104917/250000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-431857/1000000),[])]
def factor16 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((769813/1000000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-6089/20000),[])]
def factor18 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor19 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-18993/62500),[])]
def factor20 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((769813/1000000),[])]
def factor21 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-863/4000),[])]
def factor22 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((642207/1000000),[]), (1,[3, 6])]
def factor24 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-50619/500000),[])]
def factor25 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-52903/250000),[])]
def factor26 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-159139/500000),[])]
def factor27 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-3076/15625),[])]
def factor28 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-23597/200000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-7409/62500),[])]
def factor30 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-208457/1000000),[])]
def factor31 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-43281/200000),[])]
def factor32 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-10143/50000),[])]
def factor33 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-27557/250000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-164689/1000000),[])]
def factor35 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-23801/200000),[])]
def factor36 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-119477/1000000),[])]
def factor37 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-402539/1000000),[])]
def factor45 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-203947/500000),[])]
def factor46 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-223329/1000000),[])]
def factor47 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor48 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[2]),(-1,[4])]
def factor50 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor51 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor52 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state136, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, true, (46033/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((46033/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (358001/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((358001/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (418923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((418923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (272811/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((272811/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (73619/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((73619/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (143619/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((143619/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (12989/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((12989/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (240843/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((240843/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (194339/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((194339/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (428501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((428501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (74093/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((74093/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (246199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((246199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (104917/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((104917/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨349, true, (431857/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((431857/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (769813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((769813/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (6089/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((6089/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (18993/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((18993/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (230187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((230187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (863/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((863/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (357793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((357793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (50619/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((50619/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (52903/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((52903/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (159139/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((159139/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (3076/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((3076/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (23597/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((23597/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (7409/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((7409/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (208457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((208457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (43281/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((43281/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (10143/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((10143/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (27557/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((27557/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (164689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((164689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (23801/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((23801/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (119477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((119477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (402539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((402539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (203947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((203947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (223329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((223329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((302361/1000000),(42463/100000)), ((178593/1000000),(341921/1000000)), ((73041/100000),(185683/250000)), ((88311/125000),(72301/100000)), ((73041/100000),(185683/250000)), ((690547/1000000),(763091/1000000)), ((41447/200000),(150289/500000)), ((268817/1000000),(346891/1000000)), ((602763/1000000),(677227/1000000)), ((300073/500000),(650067/1000000)), ((904661/1000000),1), ((4519/12500),(189021/500000)), ((10747/25000),(103597/200000)), ((482687/500000),1)]

def box0 : Box := [((122193/500000),(97017/200000)), ((159811/1000000),(371079/1000000)), ((315211/500000),(841757/1000000)), ((6213/10000),(826321/1000000)), ((22329/40000),(841757/1000000)), ((630859/1000000),(826321/1000000)), ((1479/8000),(371079/1000000)), ((29167/125000),(435861/1000000)), ((83749/200000),(168469/200000)), ((54549/125000),(368353/500000)), ((101797/125000),1), ((4519/12500),(31657/55000)), ((63513/200000),(31657/55000)), ((874277/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(122193/500000)⟩, ⟨1,12,true,(63513/200000)⟩, ⟨2,1,true,(159811/1000000)⟩, ⟨3,11,true,(4519/12500)⟩, ⟨4,3,true,(554109/1000000)⟩, ⟨5,2,true,(315211/500000)⟩, ⟨6,0,false,(97017/200000)⟩, ⟨7,3,true,(6213/10000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((122193/500000),(437643/1000000)), ((159811/1000000),(371079/1000000)), ((315211/500000),(841757/1000000)), ((6213/10000),(826321/1000000)), ((140941/250000),(164487/200000)), ((690547/1000000),(826321/1000000)), ((1479/8000),(371079/1000000)), ((29167/125000),(435861/1000000)), ((83749/200000),(168469/200000)), ((54549/125000),(368353/500000)), ((101797/125000),1), ((4519/12500),(566541/1000000)), ((10747/25000),(31657/55000)), ((874277/1000000),1)]
def cutGroup1 : List Cut := [⟨7,11,false,(566541/1000000)⟩, ⟨8,0,false,(470391/1000000)⟩, ⟨9,0,false,(437643/1000000)⟩, ⟨9,5,true,(79133/125000)⟩, ⟨10,4,false,(164487/200000)⟩, ⟨11,5,true,(690547/1000000)⟩, ⟨12,4,true,(140941/250000)⟩, ⟨13,12,true,(10747/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((122193/500000),(437643/1000000)), ((159811/1000000),(371079/1000000)), ((315211/500000),(159983/200000)), ((648449/1000000),(408141/500000)), ((362449/500000),(164487/200000)), ((690547/1000000),(826321/1000000)), ((1479/8000),(371079/1000000)), ((29167/125000),(435861/1000000)), ((83749/200000),(168469/200000)), ((54549/125000),(368353/500000)), ((904661/1000000),1), ((4519/12500),(108379/200000)), ((10747/25000),(103597/200000)), ((874277/1000000),1)]
def cutGroup2 : List Cut := [⟨14,2,false,(159983/200000)⟩, ⟨14,10,true,(904661/1000000)⟩, ⟨15,12,false,(555053/1000000)⟩, ⟨16,3,false,(408141/500000)⟩, ⟨17,4,true,(362449/500000)⟩, ⟨17,12,false,(103597/200000)⟩, ⟨18,11,false,(108379/200000)⟩, ⟨19,3,true,(648449/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((122193/500000),(437643/1000000)), ((159811/1000000),(371079/1000000)), ((315211/500000),(159983/200000)), ((648449/1000000),(72301/100000)), ((73041/100000),(164487/200000)), ((690547/1000000),(763091/1000000)), ((1479/8000),(150289/500000)), ((29167/125000),(435861/1000000)), ((83749/200000),(168469/200000)), ((54549/125000),(368353/500000)), ((904661/1000000),1), ((4519/12500),(64169/125000)), ((10747/25000),(103597/200000)), ((482687/500000),1)]
def cutGroup3 : List Cut := [⟨19,11,false,(64169/125000)⟩, ⟨20,3,false,(159979/200000)⟩, ⟨21,13,true,(88449/100000)⟩, ⟨22,4,true,(73041/100000)⟩, ⟨22,5,false,(763091/1000000)⟩, ⟨22,13,true,(482687/500000)⟩, ⟨23,3,false,(72301/100000)⟩, ⟨23,6,false,(150289/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((122193/500000),(10657/25000)), ((159811/1000000),(371079/1000000)), ((315211/500000),(159983/200000)), ((648449/1000000),(72301/100000)), ((73041/100000),(164487/200000)), ((690547/1000000),(763091/1000000)), ((97587/500000),(150289/500000)), ((29167/125000),(18933/50000)), ((476413/1000000),(677227/1000000)), ((54549/125000),(368353/500000)), ((904661/1000000),1), ((4519/12500),(100033/200000)), ((10747/25000),(103597/200000)), ((482687/500000),1)]
def cutGroup4 : List Cut := [⟨23,7,false,(76843/200000)⟩, ⟨24,0,false,(10657/25000)⟩, ⟨24,6,true,(97587/500000)⟩, ⟨25,7,false,(18933/50000)⟩, ⟨26,8,true,(476413/1000000)⟩, ⟨27,8,false,(209751/250000)⟩, ⟨28,8,false,(677227/1000000)⟩, ⟨28,11,false,(100033/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((122193/500000),(10657/25000)), ((159811/1000000),(371079/1000000)), ((315211/500000),(159983/200000)), ((648449/1000000),(72301/100000)), ((73041/100000),(164487/200000)), ((690547/1000000),(763091/1000000)), ((97587/500000),(150289/500000)), ((29167/125000),(75269/200000)), ((124901/250000),(677227/1000000)), ((507843/1000000),(170123/250000)), ((904661/1000000),1), ((4519/12500),(100033/200000)), ((10747/25000),(103597/200000)), ((482687/500000),1)]
def cutGroup5 : List Cut := [⟨29,9,false,(34901/50000)⟩, ⟨30,9,false,(43321/62500)⟩, ⟨31,9,true,(452693/1000000)⟩, ⟨32,9,false,(170123/250000)⟩, ⟨33,7,false,(75269/200000)⟩, ⟨34,9,true,(96551/200000)⟩, ⟨35,9,true,(507843/1000000)⟩, ⟨36,8,true,(124901/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((302361/1000000),(10657/25000)), ((178593/1000000),(341921/1000000)), ((315211/500000),(159983/200000)), ((648449/1000000),(72301/100000)), ((73041/100000),(164487/200000)), ((690547/1000000),(763091/1000000)), ((41447/200000),(150289/500000)), ((268817/1000000),(355489/1000000)), ((147929/250000),(677227/1000000)), ((507843/1000000),(650067/1000000)), ((904661/1000000),1), ((4519/12500),(100033/200000)), ((10747/25000),(103597/200000)), ((482687/500000),1)]
def cutGroup6 : List Cut := [⟨37,9,false,(650067/1000000)⟩, ⟨38,7,true,(268817/1000000)⟩, ⟨39,0,true,(302361/1000000)⟩, ⟨39,7,false,(355489/1000000)⟩, ⟨40,1,false,(341921/1000000)⟩, ⟨40,6,true,(41447/200000)⟩, ⟨41,1,true,(178593/1000000)⟩, ⟨42,8,true,(147929/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((302361/1000000),(42463/100000)), ((178593/1000000),(341921/1000000)), ((315211/500000),(159983/200000)), ((648449/1000000),(72301/100000)), ((73041/100000),(164487/200000)), ((690547/1000000),(763091/1000000)), ((41447/200000),(150289/500000)), ((268817/1000000),(346891/1000000)), ((602763/1000000),(677227/1000000)), ((300073/500000),(650067/1000000)), ((904661/1000000),1), ((4519/12500),(124787/250000)), ((10747/25000),(103597/200000)), ((482687/500000),1)]
def cutGroup7 : List Cut := [⟨43,9,true,(547039/1000000)⟩, ⟨43,11,false,(124787/250000)⟩, ⟨44,9,true,(274801/500000)⟩, ⟨45,7,false,(346891/1000000)⟩, ⟨46,9,true,(112139/200000)⟩, ⟨47,0,false,(42463/100000)⟩, ⟨47,9,true,(300073/500000)⟩, ⟨48,8,true,(602763/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨49,2,true,(73041/100000)⟩, ⟨49,4,false,(159983/200000)⟩, ⟨50,2,false,(185683/250000)⟩, ⟨50,3,true,(88311/125000)⟩, ⟨50,11,false,(189021/500000)⟩, ⟨51,4,false,(185683/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state136, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state136, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor52.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor52 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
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
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hkept125 := retain_endpoints hstate124 retainChecked125
  have hstate125 := replayWithCorners_sound hs hx hr hkept125 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hstate127 := replayWithCorners_sound hs hx hr hstate126 checked127
  have hstate128 := replayWithCorners_sound hs hx hr hstate127 checked128
  have hkept129 := retain_endpoints hstate128 retainChecked129
  have hstate129 := replayWithCorners_sound hs hx hr hkept129 checked129
  have hstate130 := replayWithCorners_sound hs hx hr hstate129 checked130
  have hstate131 := replayWithCorners_sound hs hx hr hstate130 checked131
  have hkept132 := retain_endpoints hstate131 retainChecked132
  have hstate132 := replayWithCorners_sound hs hx hr hkept132 checked132
  have hstate133 := replayWithCorners_sound hs hx hr hstate132 checked133
  have hstate134 := replayWithCorners_sound hs hx hr hstate133 checked134
  have hstate135 := replayWithCorners_sound hs hx hr hstate134 checked135
  have hkept136 := retain_endpoints hstate135 retainChecked136
  have hstate136 := replayWithCorners_sound hs hx hr hkept136 checked136
  exact coordinate_false p hbox hs hstate136


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmmppm
