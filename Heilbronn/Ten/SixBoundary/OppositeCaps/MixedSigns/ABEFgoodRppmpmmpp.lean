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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRppmpm

/-! The scalar contradiction of the AB/EF route Rppmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmpp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-110022711521/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((31044263869/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4414799329/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((17623692371/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-9348727017/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-113948158817/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-66500996501/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((17067113653/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (1,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4991532643/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (6,8,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (0,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨235, false, (720309/1000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨156, true, (34346151037/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (412811401053/1375000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (297541263141/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,8) false (7115326219/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((7115326219/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (33827/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((33827/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (32462041309/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((32462041309/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (857432085479/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((857432085479/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (5416969859/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((5416969859/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (97858604699/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((97858604699/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (573297750043/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((573297750043/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12571664809/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12571664809/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437317/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437317/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (433874069129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((433874069129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,6) true (299189707167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((299189707167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (720309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((720309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (163881390267/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((163881390267/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (11591/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((11591/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (348394583/429687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((348394583/429687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (242376661589/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((242376661589/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (33827/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((33827/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3896335503/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3896335503/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6021394476839/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6021394476839/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5498445916439/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5498445916439/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (329793106087/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((329793106087/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (80287456453/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((80287456453/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (318629844607/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-318629844607/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (34346151037/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-34346151037/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (28060992641/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-28060992641/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (7125625981/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-7125625981/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (2303814773/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2303814773/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (6173/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-6173/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (412811401053/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-412811401053/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (297541263141/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-297541263141/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (1,[367, 25]), (-1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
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
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (3,5,9,6,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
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
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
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
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(1,[35, 368]), (-1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 5 9 6 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,6) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 53, 31], ⟨125, true, (40423/125000)⟩⟩, ⟨.polynomial 1, [80, 68, 79, 70, 17], ⟨15, true, (111603/1000000)⟩⟩, ⟨.polynomial 2, [81, 67, 79, 72, 19], ⟨56, true, (167853/1000000)⟩⟩, ⟨.polynomial 3, [65, 61, 63, 62, 9], ⟨234, true, (54257/500000)⟩⟩, ⟨.polynomial 4, [63, 54, 61, 57, 9], ⟨246, true, (158931/1000000)⟩⟩, ⟨.polynomial 5, [84, 52, 80, 54, 24], ⟨358, true, (34519/250000)⟩⟩, ⟨.polynomial 6, [93, 42, 78, 65, 20], ⟨247, true, (121981/1000000)⟩⟩, ⟨.polynomial 7, [87, 43, 79, 55, 21], ⟨347, true, (47533/500000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (47533/500000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨358, true, (34519/250000)⟩, ⟨246, true, (158931/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨56, true, (167853/1000000)⟩, ⟨15, true, (111603/1000000)⟩, ⟨125, true, (40423/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 47, 66, 49, 18], ⟨148, true, (112449/1000000)⟩⟩, ⟨.polynomial 9, [95, 54, 88, 64, 21], ⟨57, true, (201/1600)⟩⟩, ⟨.polynomial 10, [89, 39, 8, 54, 11], ⟨59, true, (113139/1000000)⟩⟩, ⟨.polynomial 11, [74, 40, 10, 55, 12], ⟨259, true, (13737/100000)⟩⟩, ⟨.polynomial 12, [71, 41, 64, 53, 19], ⟨149, true, (12887/100000)⟩⟩, ⟨.polynomial 13, [88, 52, 83, 60, 13], ⟨48, true, (104097/1000000)⟩⟩, ⟨.polynomial 14, [41, 102, 64, 93, 2, 91, 30], ⟨256, true, (4241/40000)⟩⟩, ⟨.polynomial 15, [78, 87, 60, 102, 70, 95, 30], ⟨237, true, (7207/62500)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (7207/62500)⟩, ⟨256, true, (4241/40000)⟩, ⟨48, true, (104097/1000000)⟩, ⟨149, true, (12887/100000)⟩, ⟨259, true, (13737/100000)⟩, ⟨59, true, (113139/1000000)⟩, ⟨57, true, (201/1600)⟩, ⟨148, true, (112449/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 87, 66, 90, 68, 89, 39], ⟨169, true, (121191/1000000)⟩⟩, ⟨.polynomial 17, [76, 82, 8, 101, 75, 85, 23], ⟨46, true, (100311/1000000)⟩⟩, ⟨.polynomial 18, [57, 94, 12, 90, 65, 8, 22], ⟨78, true, (23293/250000)⟩⟩, ⟨.polynomial 19, [96, 74, 85, 82, 95, 4, 41], ⟨367, true, (48649/500000)⟩⟩, ⟨.polynomial 20, [97, 74, 85, 83, 95, 5, 42], ⟨368, true, (30881/250000)⟩⟩, ⟨.polynomial 21, [95, 76, 57, 107, 93, 20, 31], ⟨17, true, (23759/200000)⟩⟩, ⟨.polynomial 22, [59, 77, 57, 21, 58, 7, 32], ⟨167, true, (95481/1000000)⟩⟩, ⟨.polynomial 23, [102, 75, 67, 108, 12, 85, 30], ⟨39, true, (312133/1000000)⟩⟩]
def state2 : List Endpoint := [⟨39, true, (312133/1000000)⟩, ⟨167, true, (95481/1000000)⟩, ⟨17, true, (23759/200000)⟩, ⟨368, true, (30881/250000)⟩, ⟨367, true, (48649/500000)⟩, ⟨78, true, (23293/250000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨169, true, (121191/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 74, 68, 108, 13, 85, 40], ⟨256, true, (6229/50000)⟩⟩, ⟨.polynomial 25, [69, 108, 14, 9, 1, 80, 43], ⟨279, true, (70899/500000)⟩⟩, ⟨.polynomial 26, [109, 20, 7, 89, 108, 71, 44], ⟨278, true, (106973/1000000)⟩⟩, ⟨.polynomial 27, [86, 69, 14, 11, 79, 19, 35], ⟨137, true, (30277/250000)⟩⟩, ⟨.polynomial 28, [107, 61, 22, 100, 103, 68, 41], ⟨347, true, (126103/1000000)⟩⟩, ⟨.polynomial 29, [88, 54, 16, 84, 81, 69, 37], ⟨157, true, (58581/500000)⟩⟩, ⟨.polynomial 30, [76, 95, 28, 9, 108, 58, 48], ⟨168, true, (79249/500000)⟩⟩, ⟨.polynomial 31, [27, 14, 79, 81, 93, 65, 40], ⟨369, true, (154241/1000000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (154241/1000000)⟩, ⟨168, true, (79249/500000)⟩, ⟨157, true, (58581/500000)⟩, ⟨347, true, (126103/1000000)⟩, ⟨137, true, (30277/250000)⟩, ⟨278, true, (106973/1000000)⟩, ⟨279, true, (70899/500000)⟩, ⟨256, true, (6229/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [116, 14, 27], ⟨24, true, (176121/500000)⟩⟩, ⟨.polynomial 33, [110, 99, 13], ⟨37, true, (141649/500000)⟩⟩, ⟨.polynomial 34, [111, 99, 13], ⟨38, true, (77381/250000)⟩⟩, ⟨.polynomial 35, [112, 99, 3], ⟨39, true, (340241/1000000)⟩⟩, ⟨.polynomial 36, [108, 14, 72], ⟨14, true, (60959/200000)⟩⟩, ⟨.polynomial 37, [21, 92, 82], ⟨235, true, (4708/15625)⟩⟩, ⟨.polynomial 38, [31, 12, 70], ⟨249, true, (356779/1000000)⟩⟩, ⟨.polynomial 39, [94, 12, 65], ⟨258, true, (292973/1000000)⟩⟩]
def state4 : List Endpoint := [⟨258, true, (292973/1000000)⟩, ⟨249, true, (356779/1000000)⟩, ⟨235, true, (4708/15625)⟩, ⟨14, true, (60959/200000)⟩, ⟨39, true, (340241/1000000)⟩, ⟨38, true, (77381/250000)⟩, ⟨37, true, (141649/500000)⟩, ⟨24, true, (176121/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨258, true, (292973/1000000)⟩, ⟨249, true, (356779/1000000)⟩, ⟨235, true, (4708/15625)⟩, ⟨14, true, (60959/200000)⟩, ⟨39, true, (340241/1000000)⟩, ⟨38, true, (77381/250000)⟩, ⟨37, true, (141649/500000)⟩, ⟨24, true, (176121/500000)⟩, ⟨168, true, (79249/500000)⟩, ⟨157, true, (58581/500000)⟩, ⟨347, true, (126103/1000000)⟩, ⟨137, true, (30277/250000)⟩, ⟨256, true, (6229/50000)⟩, ⟨167, true, (95481/1000000)⟩, ⟨17, true, (23759/200000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨169, true, (121191/1000000)⟩, ⟨237, true, (7207/62500)⟩, ⟨48, true, (104097/1000000)⟩, ⟨149, true, (12887/100000)⟩, ⟨59, true, (113139/1000000)⟩, ⟨57, true, (201/1600)⟩, ⟨148, true, (112449/1000000)⟩, ⟨358, true, (34519/250000)⟩, ⟨246, true, (158931/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨56, true, (167853/1000000)⟩, ⟨15, true, (111603/1000000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨235, false, (720309/1000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 17, 18, 22, 23, 24, 26, 27, 29, 30, 31, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 98, 99, 100, 101, 102, 104, 105, 106, 107, 112, 117, 118, 119, 121, 122, 123, 124, 125, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [75, 74, 8], ⟨128, true, (172249/500000)⟩⟩, ⟨.polynomial 41, [76, 74, 17], ⟨129, true, (307191/1000000)⟩⟩, ⟨.polynomial 42, [12, 67, 59], ⟨349, true, (312103/1000000)⟩⟩, ⟨.polynomial 43, [63, 62, 16], ⟨146, true, (281481/1000000)⟩⟩, ⟨.polynomial 44, [96, 52], ⟨78, true, (71337/500000)⟩⟩, ⟨.polynomial 45, [94, 49], ⟨58, true, (3203/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 30, 21, 99, 11, 85, 76], ⟨368, true, (9161/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [56, 19, 33, 100, 98, 7], ⟨268, true, (23501/250000)⟩⟩]
def state5 : List Endpoint := [⟨268, true, (23501/250000)⟩, ⟨368, true, (9161/62500)⟩, ⟨58, true, (3203/10000)⟩, ⟨78, true, (71337/500000)⟩, ⟨146, true, (281481/1000000)⟩, ⟨349, true, (312103/1000000)⟩, ⟨129, true, (307191/1000000)⟩, ⟨128, true, (172249/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [57, 20, 34, 101, 93, 6, 63], ⟨169, true, (147507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [57, 1, 92, 102, 59, 86], ⟨246, false, (192997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 83, 92, 103, 99, 12, 77], ⟨356, true, (22081/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [58, 84, 93, 104, 17, 28, 76], ⟨367, true, (129121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 85, 94, 105, 33, 88, 64], ⟨567, true, (49271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 2, 39, 100, 31, 83, 75], ⟨468, true, (19527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 82, 35, 20, 32, 84, 76], ⟨478, true, (4711/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [59, 8, 98, 102, 104, 9], ⟨56, true, (85621/500000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (85621/500000)⟩, ⟨478, true, (4711/50000)⟩, ⟨468, true, (19527/200000)⟩, ⟨567, true, (49271/500000)⟩, ⟨367, true, (129121/1000000)⟩, ⟨356, true, (22081/62500)⟩, ⟨246, false, (192997/500000)⟩, ⟨169, true, (147507/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [60, 9, 99, 103, 61, 39], ⟨356, false, (536817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 10, 100, 104, 103, 27, 2], ⟨467, true, (49397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [62, 11, 101, 105, 45, 87, 74], ⟨156, true, (95017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [63, 12, 102, 106, 59, 47], ⟨568, false, (315047/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [64, 13, 103, 107, 40, 87, 71], ⟨569, true, (811/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [63, 84, 42, 107, 104, 7, 75], ⟨678, true, (118913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [63, 82, 36, 108, 29, 100], ⟨247, true, (131163/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [64, 83, 37, 109, 114, 100, 22], ⟨278, true, (147847/1000000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (147847/1000000)⟩, ⟨247, true, (131163/1000000)⟩, ⟨678, true, (118913/1000000)⟩, ⟨569, true, (811/6250)⟩, ⟨568, false, (315047/500000)⟩, ⟨156, true, (95017/500000)⟩, ⟨467, true, (49397/500000)⟩, ⟨356, false, (536817/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 77, 19, 45, 119, 26, 103], ⟨237, true, (12927/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [64, 93, 101, 0, 115, 29, 45], ⟨79, true, (81937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [63, 89, 102, 3, 99, 84, 5], ⟨679, true, (125057/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 18, 100, 102, 105, 28], ⟨246, true, (34327/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 19, 101, 103, 53, 99, 25], ⟨346, true, (39861/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 20, 102, 104, 65, 48], ⟨146, false, (28161/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 90, 41, 40, 97, 91, 85], ⟨579, true, (56587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 88, 96, 41, 119, 34, 116], ⟨17, true, (27717/200000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (27717/200000)⟩, ⟨579, true, (56587/500000)⟩, ⟨146, false, (28161/50000)⟩, ⟨346, true, (39861/200000)⟩, ⟨246, true, (34327/200000)⟩, ⟨679, true, (125057/1000000)⟩, ⟨79, true, (81937/500000)⟩, ⟨237, true, (12927/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (27717/200000)⟩, ⟨579, true, (56587/500000)⟩, ⟨146, false, (28161/50000)⟩, ⟨346, true, (39861/200000)⟩, ⟨246, true, (34327/200000)⟩, ⟨679, true, (125057/1000000)⟩, ⟨79, true, (81937/500000)⟩, ⟨278, true, (147847/1000000)⟩, ⟨678, true, (118913/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨156, true, (95017/500000)⟩, ⟨467, true, (49397/500000)⟩, ⟨356, false, (536817/1000000)⟩, ⟨56, true, (85621/500000)⟩, ⟨468, true, (19527/200000)⟩, ⟨567, true, (49271/500000)⟩, ⟨367, true, (129121/1000000)⟩, ⟨356, true, (22081/62500)⟩, ⟨246, false, (192997/500000)⟩, ⟨169, true, (147507/1000000)⟩, ⟨368, true, (9161/62500)⟩, ⟨78, true, (71337/500000)⟩, ⟨146, true, (281481/1000000)⟩, ⟨129, true, (307191/1000000)⟩, ⟨235, true, (4708/15625)⟩, ⟨157, true, (58581/500000)⟩, ⟨347, true, (126103/1000000)⟩, ⟨137, true, (30277/250000)⟩, ⟨256, true, (6229/50000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨48, true, (104097/1000000)⟩, ⟨59, true, (113139/1000000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 34, 41, 42, 43, 44, 47, 50, 52, 54, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 59, 65, 26, 79, 76, 23], ⟨127, true, (330937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [37, 60, 66, 27, 79, 5, 73], ⟨267, true, (102011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 61, 67, 28, 68, 24, 21], ⟨167, true, (30767/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 28, 30, 70, 72, 65, 35], ⟨478, true, (47569/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 12, 60, 19, 28, 82, 81], ⟨237, true, (132313/1000000)⟩⟩, ⟨.polynomial 46, [91, 54], ⟨58, true, (397761/1000000)⟩⟩, ⟨.polynomial 47, [18, 50], ⟨235, false, (174709/250000)⟩⟩, ⟨.polynomial 48, [83, 45], ⟨249, true, (387811/1000000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (387811/1000000)⟩, ⟨235, false, (174709/250000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨237, true, (132313/1000000)⟩, ⟨478, true, (47569/500000)⟩, ⟨167, true, (30767/250000)⟩, ⟨267, true, (102011/1000000)⟩, ⟨127, true, (330937/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [95, 37, 12], ⟨24, true, (182473/500000)⟩⟩, ⟨.polynomial 50, [96, 22, 37], ⟨25, true, (194411/500000)⟩⟩, ⟨.polynomial 51, [97, 91, 8], ⟨27, true, (288011/1000000)⟩⟩, ⟨.polynomial 52, [95, 40, 14], ⟨34, true, (49077/125000)⟩⟩, ⟨.polynomial 53, [96, 93, 28], ⟨37, true, (315121/1000000)⟩⟩, ⟨.polynomial 54, [97, 93, 33], ⟨38, true, (10393/31250)⟩⟩, ⟨.polynomial 55, [97, 14, 74], ⟨14, true, (64917/200000)⟩⟩, ⟨.polynomial 56, [98, 21, 74], ⟨49, true, (174937/500000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (174937/500000)⟩, ⟨14, true, (64917/200000)⟩, ⟨38, true, (10393/31250)⟩, ⟨37, true, (315121/1000000)⟩, ⟨34, true, (49077/125000)⟩, ⟨27, true, (288011/1000000)⟩, ⟨25, true, (194411/500000)⟩, ⟨24, true, (182473/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [11, 90, 83], ⟨235, true, (318313/1000000)⟩⟩, ⟨.polynomial 0, [45, 90, 27], ⟨125, true, (203807/500000)⟩⟩, ⟨.polynomial 58, [92, 25, 74], ⟨258, true, (333847/1000000)⟩⟩, ⟨.polynomial 59, [92, 91, 38], ⟨129, true, (333507/1000000)⟩⟩, ⟨.polynomial 60, [87, 85, 21], ⟨359, true, (149587/500000)⟩⟩, ⟨.polynomial 61, [81, 32, 18], ⟨146, true, (157431/500000)⟩⟩, ⟨.polynomial 62, [33, 81, 27], ⟨469, true, (316851/1000000)⟩⟩, ⟨.polynomial 63, [38, 79, 31], ⟨568, true, (62091/200000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (62091/200000)⟩, ⟨469, true, (316851/1000000)⟩, ⟨146, true, (157431/500000)⟩, ⟨359, true, (149587/500000)⟩, ⟨129, true, (333507/1000000)⟩, ⟨258, true, (333847/1000000)⟩, ⟨125, true, (203807/500000)⟩, ⟨235, true, (318313/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [109, 54, 10, 9, 75], ⟨18, true, (43949/250000)⟩⟩, ⟨.polynomial 1, [111, 107, 110, 56, 73], ⟨15, true, (118533/1000000)⟩⟩, ⟨.polynomial 2, [112, 106, 110, 20, 75], ⟨56, true, (184319/1000000)⟩⟩, ⟨.polynomial 4, [103, 99, 19, 100, 65], ⟨246, true, (2761/15625)⟩⟩, ⟨.polynomial 5, [114, 97, 14, 99, 79], ⟨358, true, (74343/500000)⟩⟩, ⟨.polynomial 65, [113, 0, 15, 46, 79], ⟨368, true, (15529/100000)⟩⟩, ⟨.polynomial 66, [106, 41, 2, 90, 32], ⟨247, true, (150911/1000000)⟩⟩, ⟨.polynomial 67, [21, 10, 62, 14, 81], ⟨259, true, (90069/500000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (90069/500000)⟩, ⟨247, true, (150911/1000000)⟩, ⟨368, true, (15529/100000)⟩, ⟨358, true, (74343/500000)⟩, ⟨246, true, (2761/15625)⟩, ⟨56, true, (184319/1000000)⟩, ⟨15, true, (118533/1000000)⟩, ⟨18, true, (43949/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [118, 89, 6, 11, 67], ⟨59, true, (118253/1000000)⟩⟩, ⟨.polynomial 68, [119, 48, 6, 100, 45], ⟨57, true, (159327/1000000)⟩⟩, ⟨.polynomial 12, [110, 91, 14, 98, 74], ⟨149, true, (1107/8000)⟩⟩, ⟨.polynomial 69, [108, 12, 107, 13, 53], ⟨169, true, (76101/500000)⟩⟩, ⟨.polynomial 13, [22, 98, 30, 105, 70], ⟨48, true, (65627/500000)⟩⟩, ⟨.polynomial 70, [65, 23, 13, 126, 18, 121, 87], ⟨268, true, (119847/1000000)⟩⟩, ⟨.polynomial 15, [21, 121, 105, 29, 112, 26, 85], ⟨237, true, (145009/1000000)⟩⟩, ⟨.polynomial 71, [112, 60, 37, 14, 38, 119, 92], ⟨167, true, (15499/125000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (15499/125000)⟩, ⟨237, true, (145009/1000000)⟩, ⟨268, true, (119847/1000000)⟩, ⟨48, true, (65627/500000)⟩, ⟨169, true, (76101/500000)⟩, ⟨149, true, (1107/8000)⟩, ⟨57, true, (159327/1000000)⟩, ⟨59, true, (118253/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨167, true, (15499/125000)⟩, ⟨237, true, (145009/1000000)⟩, ⟨268, true, (119847/1000000)⟩, ⟨48, true, (65627/500000)⟩, ⟨169, true, (76101/500000)⟩, ⟨149, true, (1107/8000)⟩, ⟨57, true, (159327/1000000)⟩, ⟨59, true, (118253/1000000)⟩, ⟨259, true, (90069/500000)⟩, ⟨247, true, (150911/1000000)⟩, ⟨368, true, (15529/100000)⟩, ⟨358, true, (74343/500000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨15, true, (118533/1000000)⟩, ⟨568, true, (62091/200000)⟩, ⟨469, true, (316851/1000000)⟩, ⟨359, true, (149587/500000)⟩, ⟨129, true, (333507/1000000)⟩, ⟨125, true, (203807/500000)⟩, ⟨49, true, (174937/500000)⟩, ⟨14, true, (64917/200000)⟩, ⟨38, true, (10393/31250)⟩, ⟨37, true, (315121/1000000)⟩, ⟨27, true, (288011/1000000)⟩, ⟨25, true, (194411/500000)⟩, ⟨235, false, (174709/250000)⟩, ⟨478, true, (47569/500000)⟩, ⟨579, true, (56587/500000)⟩, ⟨467, true, (49397/500000)⟩, ⟨468, true, (19527/200000)⟩, ⟨356, true, (22081/62500)⟩, ⟨347, true, (126103/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 33, 36, 41, 51, 54, 57, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [20, 73, 59, 24, 81, 18, 42], ⟨17, true, (75547/500000)⟩⟩, ⟨.polynomial 23, [85, 18, 17, 87, 8, 78, 40], ⟨39, true, (181627/500000)⟩⟩, ⟨.polynomial 72, [31, 88, 80, 77, 5, 74, 40], ⟨46, true, (4117/40000)⟩⟩, ⟨.polynomial 73, [0, 20, 18, 89, 22, 75, 44], ⟨69, true, (111013/1000000)⟩⟩, ⟨.polynomial 24, [88, 75, 20, 89, 11, 80, 51], ⟨256, true, (3187/25000)⟩⟩, ⟨.polynomial 25, [21, 28, 12, 6, 3, 78, 54], ⟨279, true, (81057/500000)⟩⟩, ⟨.polynomial 74, [62, 82, 23, 36, 14, 71, 45], ⟨369, true, (35603/200000)⟩⟩, ⟨.polynomial 27, [82, 71, 12, 8, 24, 38, 47], ⟨137, true, (144819/1000000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (144819/1000000)⟩, ⟨369, true, (35603/200000)⟩, ⟨279, true, (81057/500000)⟩, ⟨256, true, (3187/25000)⟩, ⟨69, true, (111013/1000000)⟩, ⟨46, true, (4117/40000)⟩, ⟨39, true, (181627/500000)⟩, ⟨17, true, (75547/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [92, 34, 19, 89, 29, 70, 52], ⟨347, true, (135199/1000000)⟩⟩, ⟨.polynomial 75, [84, 87, 29, 11, 95, 38, 63], ⟨168, true, (175187/1000000)⟩⟩, ⟨.polynomial 76, [95, 22, 5], ⟨25, true, (404799/1000000)⟩⟩, ⟨.polynomial 77, [96, 89, 13], ⟨28, true, (305847/1000000)⟩⟩, ⟨.polynomial 78, [97, 8, 83], ⟨29, true, (297013/1000000)⟩⟩, ⟨.polynomial 79, [62, 19, 79], ⟨37, false, (148337/250000)⟩⟩, ⟨.polynomial 34, [96, 92, 24], ⟨38, true, (34129/100000)⟩⟩, ⟨.polynomial 35, [97, 11, 8], ⟨39, true, (95507/250000)⟩⟩]
def state15 : List Endpoint := [⟨39, true, (95507/250000)⟩, ⟨38, true, (34129/100000)⟩, ⟨37, false, (148337/250000)⟩, ⟨29, true, (297013/1000000)⟩, ⟨28, true, (305847/1000000)⟩, ⟨25, true, (404799/1000000)⟩, ⟨168, true, (175187/1000000)⟩, ⟨347, true, (135199/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [97, 15, 75], ⟨14, true, (168547/500000)⟩⟩, ⟨.polynomial 37, [18, 90, 83], ⟨235, true, (331009/1000000)⟩⟩, ⟨.polynomial 38, [27, 12, 76], ⟨249, true, (16241/40000)⟩⟩, ⟨.polynomial 40, [91, 21, 9], ⟨128, true, (194017/500000)⟩⟩, ⟨.polynomial 41, [92, 91, 24], ⟨129, true, (169101/500000)⟩⟩, ⟨.polynomial 42, [12, 85, 79], ⟨349, true, (321199/1000000)⟩⟩, ⟨.polynomial 43, [81, 50, 22], ⟨146, true, (157893/500000)⟩⟩, ⟨.polynomial 44, [46, 75], ⟨78, true, (73641/500000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (73641/500000)⟩, ⟨146, true, (157893/500000)⟩, ⟨349, true, (321199/1000000)⟩, ⟨129, true, (169101/500000)⟩, ⟨128, true, (194017/500000)⟩, ⟨249, true, (16241/40000)⟩, ⟨235, true, (331009/1000000)⟩, ⟨14, true, (168547/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 19, 36, 109, 104, 3, 80], ⟨169, true, (2019/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 27, 103, 110, 106, 34, 51], ⟨467, true, (26043/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 97, 22, 111, 110, 8, 42], ⟨356, true, (93177/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 98, 23, 112, 49, 28, 91], ⟨367, true, (35321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 99, 24, 113, 34, 101, 55], ⟨567, true, (6731/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [78, 2, 41, 111, 78], ⟨36, false, (36081/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [79, 3, 42, 112, 15, 41], ⟨368, true, (33353/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 4, 43, 113, 34, 99, 92], ⟨468, true, (109859/1000000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (109859/1000000)⟩, ⟨368, true, (33353/200000)⟩, ⟨36, false, (36081/125000)⟩, ⟨567, true, (6731/62500)⟩, ⟨367, true, (35321/250000)⟩, ⟨356, true, (93177/250000)⟩, ⟨467, true, (26043/250000)⟩, ⟨169, true, (2019/12500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 98, 38, 54, 35, 100, 93], ⟨478, true, (48603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [19, 5, 112, 115, 40, 49, 60], ⟨569, true, (8971/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [82, 3, 112, 116, 83, 45], ⟨356, false, (267513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [83, 4, 113, 117, 48, 102, 92], ⟨156, true, (3041/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [82, 98, 42, 117, 114, 4, 50], ⟨678, true, (63101/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [82, 96, 36, 118, 25, 111, 17], ⟨278, true, (156671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [63, 104, 111, 39, 25, 22, 45], ⟨79, true, (22143/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [81, 101, 112, 48, 110, 54, 5], ⟨679, true, (8389/62500)⟩⟩]
def state18 : List Endpoint := [⟨679, true, (8389/62500)⟩, ⟨79, true, (22143/125000)⟩, ⟨278, true, (156671/1000000)⟩, ⟨678, true, (63101/500000)⟩, ⟨156, true, (3041/15625)⟩, ⟨356, false, (267513/500000)⟩, ⟨569, true, (8971/62500)⟩, ⟨478, true, (48603/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨679, true, (8389/62500)⟩, ⟨79, true, (22143/125000)⟩, ⟨278, true, (156671/1000000)⟩, ⟨678, true, (63101/500000)⟩, ⟨156, true, (3041/15625)⟩, ⟨356, false, (267513/500000)⟩, ⟨478, true, (48603/500000)⟩, ⟨468, true, (109859/1000000)⟩, ⟨368, true, (33353/200000)⟩, ⟨36, false, (36081/125000)⟩, ⟨567, true, (6731/62500)⟩, ⟨367, true, (35321/250000)⟩, ⟨356, true, (93177/250000)⟩, ⟨467, true, (26043/250000)⟩, ⟨169, true, (2019/12500)⟩, ⟨78, true, (73641/500000)⟩, ⟨146, true, (157893/500000)⟩, ⟨349, true, (321199/1000000)⟩, ⟨129, true, (169101/500000)⟩, ⟨249, true, (16241/40000)⟩, ⟨235, true, (331009/1000000)⟩, ⟨14, true, (168547/500000)⟩, ⟨39, true, (95507/250000)⟩, ⟨25, true, (404799/1000000)⟩, ⟨347, true, (135199/1000000)⟩, ⟨137, true, (144819/1000000)⟩, ⟨279, true, (81057/500000)⟩, ⟨256, true, (3187/25000)⟩, ⟨46, true, (4117/40000)⟩, ⟨48, true, (65627/500000)⟩, ⟨149, true, (1107/8000)⟩, ⟨59, true, (118253/1000000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨359, true, (149587/500000)⟩, ⟨234, true, (54257/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 29, 31, 32, 34, 35, 37, 43, 45, 47, 52, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [39, 14, 71, 72, 75, 19], ⟨246, true, (179679/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [40, 15, 72, 73, 35, 70, 18], ⟨346, true, (200791/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [41, 16, 73, 74, 45, 32], ⟨146, false, (140417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [41, 63, 28, 27, 36, 64, 61], ⟨579, true, (57681/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [41, 63, 69, 28, 81, 79, 22], ⟨127, true, (336419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [42, 64, 70, 29, 81, 4, 76], ⟨267, true, (102933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 65, 71, 30, 72, 22, 20], ⟨167, true, (25989/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 17, 18, 74, 58, 16], ⟨37, false, (9041/15625)⟩⟩]
def state19 : List Endpoint := [⟨37, false, (9041/15625)⟩, ⟨167, true, (25989/200000)⟩, ⟨267, true, (102933/1000000)⟩, ⟨127, true, (336419/1000000)⟩, ⟨579, true, (57681/500000)⟩, ⟨146, false, (140417/250000)⟩, ⟨346, true, (200791/1000000)⟩, ⟨246, true, (179679/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 18, 19, 75, 92, 40], ⟨57, true, (34347/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 22, 69, 84, 8], ⟨247, true, (79233/500000)⟩⟩, ⟨.polynomial 47, [15, 55], ⟨235, false, (139301/200000)⟩⟩, ⟨.polynomial 49, [96, 39, 10], ⟨24, true, (93901/250000)⟩⟩, ⟨.polynomial 51, [97, 91, 6], ⟨27, true, (288933/1000000)⟩⟩, ⟨.polynomial 52, [95, 41, 11], ⟨34, true, (99179/250000)⟩⟩, ⟨.polynomial 53, [96, 93, 25], ⟨37, true, (81821/250000)⟩⟩, ⟨.polynomial 54, [97, 93, 23], ⟨38, true, (70553/200000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (70553/200000)⟩, ⟨37, true, (81821/250000)⟩, ⟨34, true, (99179/250000)⟩, ⟨27, true, (288933/1000000)⟩, ⟨24, true, (93901/250000)⟩, ⟨235, false, (139301/200000)⟩, ⟨247, true, (79233/500000)⟩, ⟨57, true, (34347/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [97, 17, 75], ⟨49, true, (45393/125000)⟩⟩, ⟨.polynomial 80, [8, 32, 74], ⟨58, true, (412017/1000000)⟩⟩, ⟨.polynomial 81, [8, 44, 77], ⟨249, true, (20679/50000)⟩⟩, ⟨.polynomial 0, [46, 91, 23], ⟨125, true, (6486/15625)⟩⟩, ⟨.polynomial 58, [93, 22, 77], ⟨258, true, (342671/1000000)⟩⟩, ⟨.polynomial 59, [93, 92, 35], ⟨129, true, (1086/3125)⟩⟩, ⟨.polynomial 60, [89, 87, 18], ⟨359, true, (150681/500000)⟩⟩, ⟨.polynomial 62, [36, 82, 23], ⟨469, true, (82849/250000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (82849/250000)⟩, ⟨359, true, (150681/500000)⟩, ⟨129, true, (1086/3125)⟩, ⟨258, true, (342671/1000000)⟩, ⟨125, true, (6486/15625)⟩, ⟨249, true, (20679/50000)⟩, ⟨58, true, (412017/1000000)⟩, ⟨49, true, (45393/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [34, 81, 27], ⟨568, true, (163449/500000)⟩⟩, ⟨.polynomial 64, [108, 54, 9, 46, 77], ⟨18, true, (199591/1000000)⟩⟩, ⟨.polynomial 1, [110, 106, 109, 57, 75], ⟨15, true, (30073/250000)⟩⟩, ⟨.polynomial 2, [111, 105, 109, 9, 77], ⟨56, true, (93363/500000)⟩⟩, ⟨.polynomial 4, [103, 99, 9, 100, 67], ⟨246, true, (180913/1000000)⟩⟩, ⟨.polynomial 5, [113, 97, 13, 99, 81], ⟨358, true, (30537/200000)⟩⟩, ⟨.polynomial 65, [112, 0, 14, 42, 81], ⟨368, true, (86131/500000)⟩⟩, ⟨.polynomial 66, [106, 44, 2, 91, 28], ⟨247, true, (15867/100000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (15867/100000)⟩, ⟨368, true, (86131/500000)⟩, ⟨358, true, (30537/200000)⟩, ⟨246, true, (180913/1000000)⟩, ⟨56, true, (93363/500000)⟩, ⟨15, true, (30073/250000)⟩, ⟨18, true, (199591/1000000)⟩, ⟨568, true, (163449/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [55, 9, 63, 52, 83], ⟨259, true, (95269/500000)⟩⟩, ⟨.polynomial 10, [117, 91, 6, 10, 69], ⟨59, true, (59593/500000)⟩⟩, ⟨.polynomial 68, [118, 44, 6, 101, 39], ⟨57, true, (172153/1000000)⟩⟩, ⟨.polynomial 12, [110, 93, 13, 99, 76], ⟨149, true, (70409/500000)⟩⟩, ⟨.polynomial 13, [20, 98, 18, 104, 71], ⟨48, true, (34361/250000)⟩⟩, ⟨.polynomial 70, [64, 21, 12, 124, 16, 119, 88], ⟨268, true, (12681/100000)⟩⟩, ⟨.polynomial 15, [58, 119, 105, 26, 111, 24, 86], ⟨237, true, (148709/1000000)⟩⟩, ⟨.polynomial 82, [19, 117, 111, 21, 66, 13, 93], ⟨156, true, (20479/100000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (20479/100000)⟩, ⟨237, true, (148709/1000000)⟩, ⟨268, true, (12681/100000)⟩, ⟨48, true, (34361/250000)⟩, ⟨149, true, (70409/500000)⟩, ⟨57, true, (172153/1000000)⟩, ⟨59, true, (59593/500000)⟩, ⟨259, true, (95269/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨156, true, (20479/100000)⟩, ⟨237, true, (148709/1000000)⟩, ⟨268, true, (12681/100000)⟩, ⟨48, true, (34361/250000)⟩, ⟨149, true, (70409/500000)⟩, ⟨57, true, (172153/1000000)⟩, ⟨59, true, (59593/500000)⟩, ⟨259, true, (95269/500000)⟩, ⟨247, true, (15867/100000)⟩, ⟨368, true, (86131/500000)⟩, ⟨358, true, (30537/200000)⟩, ⟨56, true, (93363/500000)⟩, ⟨18, true, (199591/1000000)⟩, ⟨568, true, (163449/500000)⟩, ⟨469, true, (82849/250000)⟩, ⟨359, true, (150681/500000)⟩, ⟨129, true, (1086/3125)⟩, ⟨125, true, (6486/15625)⟩, ⟨49, true, (45393/125000)⟩, ⟨38, true, (70553/200000)⟩, ⟨37, true, (81821/250000)⟩, ⟨27, true, (288933/1000000)⟩, ⟨235, false, (139301/200000)⟩, ⟨37, false, (9041/15625)⟩, ⟨267, true, (102933/1000000)⟩, ⟨127, true, (336419/1000000)⟩, ⟨579, true, (57681/500000)⟩, ⟨478, true, (48603/500000)⟩, ⟨468, true, (109859/1000000)⟩, ⟨356, true, (93177/250000)⟩, ⟨467, true, (26043/250000)⟩, ⟨78, true, (73641/500000)⟩, ⟨14, true, (168547/500000)⟩, ⟨39, true, (95507/250000)⟩, ⟨25, true, (404799/1000000)⟩, ⟨347, true, (135199/1000000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 23, 24, 25, 27, 29, 32, 34, 35, 36, 46, 47, 52, 53, 55, 61, 62, 63, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [73, 31, 24, 12, 25, 79, 55], ⟨167, true, (65547/500000)⟩⟩, ⟨.polynomial 21, [33, 75, 62, 35, 83, 18, 46], ⟨17, true, (155943/1000000)⟩⟩, ⟨.polynomial 72, [30, 89, 81, 78, 5, 75, 43], ⟨46, true, (104979/1000000)⟩⟩, ⟨.polynomial 73, [0, 19, 17, 90, 21, 76, 47], ⟨69, true, (116479/1000000)⟩⟩, ⟨.polynomial 24, [89, 76, 19, 90, 10, 81, 54], ⟨256, true, (63919/500000)⟩⟩, ⟨.polynomial 25, [20, 26, 11, 6, 38, 79, 57], ⟨279, true, (165933/1000000)⟩⟩, ⟨.polynomial 74, [65, 83, 22, 35, 13, 73, 48], ⟨369, true, (96877/500000)⟩⟩, ⟨.polynomial 27, [83, 73, 11, 8, 23, 42, 50], ⟨137, true, (75727/500000)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (75727/500000)⟩, ⟨369, true, (96877/500000)⟩, ⟨279, true, (165933/1000000)⟩, ⟨256, true, (63919/500000)⟩, ⟨69, true, (116479/1000000)⟩, ⟨46, true, (104979/1000000)⟩, ⟨17, true, (155943/1000000)⟩, ⟨167, true, (65547/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [93, 35, 18, 90, 27, 72, 55], ⟨347, true, (27939/200000)⟩⟩, ⟨.polynomial 75, [85, 88, 41, 11, 96, 37, 66], ⟨168, true, (36589/200000)⟩⟩, ⟨.polynomial 77, [96, 89, 12], ⟨28, true, (31281/100000)⟩⟩, ⟨.polynomial 78, [97, 7, 83], ⟨29, true, (302479/1000000)⟩⟩, ⟨.polynomial 34, [95, 91, 21], ⟨38, true, (179131/500000)⟩⟩, ⟨.polynomial 35, [96, 9, 6], ⟨39, true, (403233/1000000)⟩⟩, ⟨.polynomial 36, [96, 12, 75], ⟨14, true, (341943/1000000)⟩⟩, ⟨.polynomial 83, [20, 46, 73], ⟨58, true, (82487/200000)⟩⟩]
def state25 : List Endpoint := [⟨58, true, (82487/200000)⟩, ⟨14, true, (341943/1000000)⟩, ⟨39, true, (403233/1000000)⟩, ⟨38, true, (179131/500000)⟩, ⟨29, true, (302479/1000000)⟩, ⟨28, true, (31281/100000)⟩, ⟨168, true, (36589/200000)⟩, ⟨347, true, (27939/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [17, 90, 84], ⟨235, true, (334709/1000000)⟩⟩, ⟨.polynomial 38, [25, 11, 77], ⟨249, true, (417603/1000000)⟩⟩, ⟨.polynomial 84, [13, 91, 18], ⟨125, true, (106407/250000)⟩⟩, ⟨.polynomial 40, [92, 21, 9], ⟨128, true, (80551/200000)⟩⟩, ⟨.polynomial 42, [11, 86, 80], ⟨349, true, (65139/200000)⟩⟩, ⟨.polynomial 43, [82, 51, 20], ⟨146, true, (164133/500000)⟩⟩, ⟨.polynomial 85, [42, 73], ⟨78, true, (3021/20000)⟩⟩, ⟨.polynomial 86, [6, 68], ⟨234, true, (13619/125000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (13619/125000)⟩, ⟨78, true, (3021/20000)⟩, ⟨146, true, (164133/500000)⟩, ⟨349, true, (65139/200000)⟩, ⟨128, true, (80551/200000)⟩, ⟨125, true, (106407/250000)⟩, ⟨249, true, (417603/1000000)⟩, ⟨235, true, (334709/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [80, 19, 35, 110, 105, 40, 83], ⟨169, true, (165053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 27, 104, 111, 107, 33, 52], ⟨467, true, (53/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 98, 22, 112, 111, 9, 41], ⟨356, true, (93791/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [81, 99, 23, 113, 47, 28, 93], ⟨367, true, (144657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 100, 24, 114, 33, 102, 54], ⟨567, true, (55123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [81, 2, 40, 112, 16, 39], ⟨368, true, (7029/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 3, 41, 113, 33, 99, 93], ⟨468, true, (28179/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [83, 99, 36, 51, 34, 100, 94], ⟨478, true, (97887/1000000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (97887/1000000)⟩, ⟨468, true, (28179/250000)⟩, ⟨368, true, (7029/40000)⟩, ⟨567, true, (55123/500000)⟩, ⟨367, true, (144657/1000000)⟩, ⟨356, true, (93791/250000)⟩, ⟨467, true, (53/500)⟩, ⟨169, true, (165053/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [55, 4, 112, 115, 38, 47, 58], ⟨569, true, (146213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [84, 3, 112, 116, 84], ⟨36, false, (70533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [85, 4, 113, 117, 119, 18], ⟨56, true, (186797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [86, 5, 114, 118, 87, 45], ⟨356, false, (534351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [85, 100, 41, 118, 115, 5, 49], ⟨678, true, (32361/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [85, 98, 35, 119, 26, 112, 17], ⟨278, true, (159389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [60, 106, 112, 39, 26, 24, 44], ⟨79, true, (181587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [84, 103, 113, 47, 111, 53, 6], ⟨679, true, (17171/125000)⟩⟩]
def state28 : List Endpoint := [⟨679, true, (17171/125000)⟩, ⟨79, true, (181587/1000000)⟩, ⟨278, true, (159389/1000000)⟩, ⟨678, true, (32361/250000)⟩, ⟨356, false, (534351/1000000)⟩, ⟨56, true, (186797/1000000)⟩, ⟨36, false, (70533/250000)⟩, ⟨569, true, (146213/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨679, true, (17171/125000)⟩, ⟨79, true, (181587/1000000)⟩, ⟨278, true, (159389/1000000)⟩, ⟨678, true, (32361/250000)⟩, ⟨356, false, (534351/1000000)⟩, ⟨56, true, (186797/1000000)⟩, ⟨36, false, (70533/250000)⟩, ⟨478, true, (97887/1000000)⟩, ⟨468, true, (28179/250000)⟩, ⟨368, true, (7029/40000)⟩, ⟨567, true, (55123/500000)⟩, ⟨367, true, (144657/1000000)⟩, ⟨356, true, (93791/250000)⟩, ⟨467, true, (53/500)⟩, ⟨169, true, (165053/1000000)⟩, ⟨234, true, (13619/125000)⟩, ⟨78, true, (3021/20000)⟩, ⟨146, true, (164133/500000)⟩, ⟨349, true, (65139/200000)⟩, ⟨125, true, (106407/250000)⟩, ⟨249, true, (417603/1000000)⟩, ⟨235, true, (334709/1000000)⟩, ⟨14, true, (341943/1000000)⟩, ⟨39, true, (403233/1000000)⟩, ⟨347, true, (27939/200000)⟩, ⟨137, true, (75727/500000)⟩, ⟨279, true, (165933/1000000)⟩, ⟨256, true, (63919/500000)⟩, ⟨46, true, (104979/1000000)⟩, ⟨48, true, (34361/250000)⟩, ⟨149, true, (70409/500000)⟩, ⟨59, true, (59593/500000)⟩, ⟨359, true, (150681/500000)⟩, ⟨129, true, (1086/3125)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 31, 32, 34, 35, 37, 43, 44, 46, 55, 56, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [38, 14, 70, 71, 74, 20], ⟨246, true, (18157/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 15, 71, 72, 16, 69, 19], ⟨346, true, (10091/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [40, 16, 72, 73, 44, 32], ⟨146, false, (561269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 62, 28, 27, 35, 63, 60], ⟨579, true, (115599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [40, 62, 68, 28, 80, 78, 37], ⟨127, true, (338351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [41, 63, 69, 29, 80, 4, 75], ⟨267, true, (103149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 64, 70, 30, 71, 23, 20], ⟨167, true, (132363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [11, 17, 18, 73, 57, 13], ⟨37, false, (573117/1000000)⟩⟩]
def state29 : List Endpoint := [⟨37, false, (573117/1000000)⟩, ⟨167, true, (132363/1000000)⟩, ⟨267, true, (103149/1000000)⟩, ⟨127, true, (338351/1000000)⟩, ⟨579, true, (115599/1000000)⟩, ⟨146, false, (561269/1000000)⟩, ⟨346, true, (10091/50000)⟩, ⟨246, true, (18157/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 18, 19, 74, 91, 13], ⟨57, true, (35139/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 22, 68, 83, 8], ⟨247, true, (2518/15625)⟩⟩, ⟨.polynomial 47, [14, 54], ⟨235, false, (347813/500000)⟩⟩, ⟨.polynomial 49, [95, 39, 10], ⟨24, true, (379549/1000000)⟩⟩, ⟨.polynomial 50, [96, 17, 39], ⟨25, true, (81527/200000)⟩⟩, ⟨.polynomial 51, [97, 91, 7], ⟨27, true, (289149/1000000)⟩⟩, ⟨.polynomial 52, [95, 42, 12], ⟨34, true, (399799/1000000)⟩⟩, ⟨.polynomial 53, [96, 93, 26], ⟨37, true, (330657/1000000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (330657/1000000)⟩, ⟨34, true, (399799/1000000)⟩, ⟨27, true, (289149/1000000)⟩, ⟨25, true, (81527/200000)⟩, ⟨24, true, (379549/1000000)⟩, ⟨235, false, (347813/500000)⟩, ⟨247, true, (2518/15625)⟩, ⟨57, true, (35139/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [97, 93, 25], ⟨38, true, (14469/40000)⟩⟩, ⟨.polynomial 56, [97, 18, 75], ⟨49, true, (367587/1000000)⟩⟩, ⟨.polynomial 80, [9, 34, 74], ⟨58, true, (83949/200000)⟩⟩, ⟨.polynomial 81, [9, 45, 77], ⟨249, true, (84017/200000)⟩⟩, ⟨.polynomial 58, [92, 22, 76], ⟨258, true, (345389/1000000)⟩⟩, ⟨.polynomial 59, [92, 91, 35], ⟨129, true, (351053/1000000)⟩⟩, ⟨.polynomial 60, [88, 86, 18], ⟨359, true, (301599/1000000)⟩⟩, ⟨.polynomial 62, [36, 81, 23], ⟨469, true, (21023/62500)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (21023/62500)⟩, ⟨359, true, (301599/1000000)⟩, ⟨129, true, (351053/1000000)⟩, ⟨258, true, (345389/1000000)⟩, ⟨249, true, (84017/200000)⟩, ⟨58, true, (83949/200000)⟩, ⟨49, true, (367587/1000000)⟩, ⟨38, true, (14469/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [34, 80, 27], ⟨568, true, (33269/100000)⟩⟩, ⟨.polynomial 64, [107, 54, 8, 47, 76], ⟨18, true, (103967/500000)⟩⟩, ⟨.polynomial 1, [109, 105, 108, 57, 74], ⟨15, true, (120613/1000000)⟩⟩, ⟨.polynomial 2, [110, 104, 108, 8, 76], ⟨56, true, (188031/1000000)⟩⟩, ⟨.polynomial 4, [102, 98, 8, 99, 66], ⟨246, true, (22747/125000)⟩⟩, ⟨.polynomial 5, [112, 96, 12, 98, 80], ⟨358, true, (154459/1000000)⟩⟩, ⟨.polynomial 65, [111, 0, 13, 42, 80], ⟨368, true, (11091/62500)⟩⟩, ⟨.polynomial 66, [105, 44, 2, 90, 28], ⟨247, true, (161219/1000000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (161219/1000000)⟩, ⟨368, true, (11091/62500)⟩, ⟨358, true, (154459/1000000)⟩, ⟨246, true, (22747/125000)⟩, ⟨56, true, (188031/1000000)⟩, ⟨15, true, (120613/1000000)⟩, ⟨18, true, (103967/500000)⟩, ⟨568, true, (33269/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [19, 9, 63, 53, 82], ⟨259, true, (3851/20000)⟩⟩, ⟨.polynomial 10, [116, 90, 6, 10, 68], ⟨59, true, (23867/200000)⟩⟩, ⟨.polynomial 68, [117, 44, 6, 100, 38], ⟨57, true, (175909/1000000)⟩⟩, ⟨.polynomial 12, [109, 92, 13, 98, 75], ⟨149, true, (70717/500000)⟩⟩, ⟨.polynomial 13, [19, 97, 17, 103, 70], ⟨48, true, (140443/1000000)⟩⟩, ⟨.polynomial 70, [64, 20, 12, 123, 16, 118, 87], ⟨268, true, (517/4000)⟩⟩, ⟨.polynomial 15, [59, 118, 104, 26, 110, 23, 85], ⟨237, true, (30031/200000)⟩⟩, ⟨.polynomial 82, [58, 116, 110, 20, 66, 13, 92], ⟨156, true, (105231/500000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (105231/500000)⟩, ⟨237, true, (30031/200000)⟩, ⟨268, true, (517/4000)⟩, ⟨48, true, (140443/1000000)⟩, ⟨149, true, (70717/500000)⟩, ⟨57, true, (175909/1000000)⟩, ⟨59, true, (23867/200000)⟩, ⟨259, true, (3851/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨156, true, (105231/500000)⟩, ⟨237, true, (30031/200000)⟩, ⟨268, true, (517/4000)⟩, ⟨48, true, (140443/1000000)⟩, ⟨149, true, (70717/500000)⟩, ⟨57, true, (175909/1000000)⟩, ⟨59, true, (23867/200000)⟩, ⟨259, true, (3851/20000)⟩, ⟨247, true, (161219/1000000)⟩, ⟨368, true, (11091/62500)⟩, ⟨358, true, (154459/1000000)⟩, ⟨56, true, (188031/1000000)⟩, ⟨18, true, (103967/500000)⟩, ⟨568, true, (33269/100000)⟩, ⟨469, true, (21023/62500)⟩, ⟨359, true, (301599/1000000)⟩, ⟨129, true, (351053/1000000)⟩, ⟨49, true, (367587/1000000)⟩, ⟨38, true, (14469/40000)⟩, ⟨37, true, (330657/1000000)⟩, ⟨27, true, (289149/1000000)⟩, ⟨25, true, (81527/200000)⟩, ⟨235, false, (347813/500000)⟩, ⟨37, false, (573117/1000000)⟩, ⟨267, true, (103149/1000000)⟩, ⟨127, true, (338351/1000000)⟩, ⟨579, true, (115599/1000000)⟩, ⟨478, true, (97887/1000000)⟩, ⟨468, true, (28179/250000)⟩, ⟨356, true, (93791/250000)⟩, ⟨78, true, (3021/20000)⟩, ⟨125, true, (106407/250000)⟩, ⟨14, true, (341943/1000000)⟩, ⟨39, true, (403233/1000000)⟩, ⟨347, true, (27939/200000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 29, 32, 34, 35, 36, 47, 48, 52, 56, 59, 62, 63, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [72, 30, 24, 12, 25, 78, 54], ⟨167, true, (66981/500000)⟩⟩, ⟨.polynomial 21, [33, 74, 61, 22, 82, 32, 45], ⟨17, true, (158397/1000000)⟩⟩, ⟨.polynomial 72, [30, 88, 80, 77, 5, 74, 42], ⟨46, true, (3301/31250)⟩⟩, ⟨.polynomial 73, [0, 19, 17, 89, 20, 75, 46], ⟨69, true, (118179/1000000)⟩⟩, ⟨.polynomial 24, [88, 75, 19, 89, 10, 80, 53], ⟨256, true, (127883/1000000)⟩⟩, ⟨.polynomial 25, [20, 25, 11, 6, 38, 78, 56], ⟨279, true, (168653/1000000)⟩⟩, ⟨.polynomial 74, [64, 82, 22, 35, 13, 72, 47], ⟨369, true, (39339/200000)⟩⟩, ⟨.polynomial 27, [82, 72, 11, 8, 23, 41, 49], ⟨137, true, (154143/1000000)⟩⟩]
def state34 : List Endpoint := [⟨137, true, (154143/1000000)⟩, ⟨369, true, (39339/200000)⟩, ⟨279, true, (168653/1000000)⟩, ⟨256, true, (127883/1000000)⟩, ⟨69, true, (118179/1000000)⟩, ⟨46, true, (3301/31250)⟩, ⟨17, true, (158397/1000000)⟩, ⟨167, true, (66981/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 28, [92, 35, 18, 89, 26, 71, 54], ⟨347, true, (14149/100000)⟩⟩, ⟨.polynomial 75, [84, 87, 41, 11, 95, 37, 65], ⟨168, true, (37123/200000)⟩⟩, ⟨.polynomial 77, [95, 88, 12], ⟨28, true, (1261/4000)⟩⟩, ⟨.polynomial 78, [96, 7, 82], ⟨29, true, (304179/1000000)⟩⟩, ⟨.polynomial 34, [94, 90, 21], ⟨38, true, (5679/15625)⟩⟩, ⟨.polynomial 35, [95, 9, 6], ⟨39, true, (203937/500000)⟩⟩, ⟨.polynomial 36, [95, 12, 74], ⟨14, true, (344397/1000000)⟩⟩, ⟨.polynomial 83, [20, 45, 72], ⟨58, true, (419959/1000000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (419959/1000000)⟩, ⟨14, true, (344397/1000000)⟩, ⟨39, true, (203937/500000)⟩, ⟨38, true, (5679/15625)⟩, ⟨29, true, (304179/1000000)⟩, ⟨28, true, (1261/4000)⟩, ⟨168, true, (37123/200000)⟩, ⟨347, true, (14149/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [17, 89, 83], ⟨235, true, (67231/200000)⟩⟩, ⟨.polynomial 38, [25, 11, 76], ⟨249, true, (52859/125000)⟩⟩, ⟨.polynomial 84, [13, 90, 18], ⟨125, true, (86269/200000)⟩⟩, ⟨.polynomial 40, [91, 21, 9], ⟨128, true, (81573/200000)⟩⟩, ⟨.polynomial 42, [11, 85, 79], ⟨349, true, (32749/100000)⟩⟩, ⟨.polynomial 85, [40, 71], ⟨78, true, (152607/1000000)⟩⟩, ⟨.polynomial 86, [5, 66], ⟨234, true, (54711/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [78, 18, 34, 108, 103, 39, 81], ⟨169, true, (41641/250000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (41641/250000)⟩, ⟨234, true, (54711/500000)⟩, ⟨78, true, (152607/1000000)⟩, ⟨349, true, (32749/100000)⟩, ⟨128, true, (81573/200000)⟩, ⟨125, true, (86269/200000)⟩, ⟨249, true, (52859/125000)⟩, ⟨235, true, (67231/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 26, 102, 109, 105, 32, 51], ⟨467, true, (106601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 96, 21, 110, 109, 8, 40], ⟨356, true, (187863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [79, 97, 22, 111, 45, 27, 91], ⟨367, true, (29143/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 98, 23, 112, 32, 100, 53], ⟨567, true, (4437/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [79, 2, 39, 110, 15, 38], ⟨368, true, (89233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 3, 40, 111, 32, 97, 91], ⟨468, true, (57039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 97, 35, 49, 33, 98, 92], ⟨478, true, (98217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [54, 4, 110, 113, 37, 46, 57], ⟨569, true, (146731/1000000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (146731/1000000)⟩, ⟨478, true, (98217/1000000)⟩, ⟨468, true, (57039/500000)⟩, ⟨368, true, (89233/500000)⟩, ⟨567, true, (4437/40000)⟩, ⟨367, true, (29143/200000)⟩, ⟨356, true, (187863/500000)⟩, ⟨467, true, (106601/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [82, 3, 110, 114, 82], ⟨36, false, (279391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 4, 111, 115, 117, 17], ⟨56, true, (188067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 5, 112, 116, 85, 44], ⟨356, false, (534051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [83, 98, 40, 116, 113, 5, 48], ⟨678, true, (130679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [83, 96, 34, 117, 25, 110, 16], ⟨278, true, (10021/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [59, 104, 110, 38, 25, 23, 43], ⟨79, true, (91311/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [82, 101, 111, 46, 109, 52, 6], ⟨679, true, (34589/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [78, 15, 110, 111, 114, 21], ⟨246, true, (182431/1000000)⟩⟩]
def state38 : List Endpoint := [⟨246, true, (182431/1000000)⟩, ⟨679, true, (34589/250000)⟩, ⟨79, true, (91311/500000)⟩, ⟨278, true, (10021/62500)⟩, ⟨678, true, (130679/1000000)⟩, ⟨356, false, (534051/1000000)⟩, ⟨56, true, (188067/1000000)⟩, ⟨36, false, (279391/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨246, true, (182431/1000000)⟩, ⟨679, true, (34589/250000)⟩, ⟨79, true, (91311/500000)⟩, ⟨278, true, (10021/62500)⟩, ⟨678, true, (130679/1000000)⟩, ⟨356, false, (534051/1000000)⟩, ⟨56, true, (188067/1000000)⟩, ⟨36, false, (279391/1000000)⟩, ⟨478, true, (98217/1000000)⟩, ⟨468, true, (57039/500000)⟩, ⟨368, true, (89233/500000)⟩, ⟨567, true, (4437/40000)⟩, ⟨367, true, (29143/200000)⟩, ⟨356, true, (187863/500000)⟩, ⟨467, true, (106601/1000000)⟩, ⟨169, true, (41641/250000)⟩, ⟨234, true, (54711/500000)⟩, ⟨78, true, (152607/1000000)⟩, ⟨349, true, (32749/100000)⟩, ⟨125, true, (86269/200000)⟩, ⟨235, true, (67231/200000)⟩, ⟨14, true, (344397/1000000)⟩, ⟨39, true, (203937/500000)⟩, ⟨347, true, (14149/100000)⟩, ⟨137, true, (154143/1000000)⟩, ⟨279, true, (168653/1000000)⟩, ⟨256, true, (127883/1000000)⟩, ⟨46, true, (3301/31250)⟩, ⟨167, true, (66981/500000)⟩, ⟨48, true, (140443/1000000)⟩, ⟨149, true, (70717/500000)⟩, ⟨59, true, (23867/200000)⟩, ⟨359, true, (301599/1000000)⟩, ⟨129, true, (351053/1000000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 31, 32, 34, 35, 37, 39, 43, 44, 46, 55, 56, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [38, 15, 70, 71, 16, 68, 18], ⟨346, true, (20243/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [39, 16, 71, 72, 43, 31], ⟨146, false, (35073/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 61, 26, 25, 34, 62, 59], ⟨579, true, (37/320)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [39, 61, 67, 26, 79, 77, 36], ⟨127, true, (339119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [40, 62, 68, 27, 79, 4, 74], ⟨267, true, (6453/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [10, 16, 17, 71, 55, 12], ⟨37, false, (142853/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 17, 18, 72, 89, 12], ⟨57, true, (176897/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 35, 21, 66, 81, 7], ⟨247, true, (162067/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (162067/1000000)⟩, ⟨57, true, (176897/1000000)⟩, ⟨37, false, (142853/250000)⟩, ⟨267, true, (6453/62500)⟩, ⟨127, true, (339119/1000000)⟩, ⟨579, true, (37/320)⟩, ⟨146, false, (35073/62500)⟩, ⟨346, true, (20243/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [13, 52], ⟨235, false, (139047/200000)⟩⟩, ⟨.polynomial 49, [93, 36, 9], ⟨24, true, (381063/1000000)⟩⟩, ⟨.polynomial 50, [94, 16, 36], ⟨25, true, (8179/20000)⟩⟩, ⟨.polynomial 51, [95, 89, 6], ⟨27, true, (9039/31250)⟩⟩, ⟨.polynomial 52, [93, 39, 11], ⟨34, true, (200531/500000)⟩⟩, ⟨.polynomial 53, [94, 91, 25], ⟨37, true, (66343/200000)⟩⟩, ⟨.polynomial 54, [95, 91, 24], ⟨38, true, (182233/500000)⟩⟩, ⟨.polynomial 56, [95, 17, 73], ⟨49, true, (184311/500000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (184311/500000)⟩, ⟨38, true, (182233/500000)⟩, ⟨37, true, (66343/200000)⟩, ⟨34, true, (200531/500000)⟩, ⟨27, true, (9039/31250)⟩, ⟨25, true, (8179/20000)⟩, ⟨24, true, (381063/1000000)⟩, ⟨235, false, (139047/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 80, [9, 33, 72], ⟨58, true, (52813/125000)⟩⟩, ⟨.polynomial 81, [9, 42, 75], ⟨249, true, (10593/25000)⟩⟩, ⟨.polynomial 58, [90, 21, 74], ⟨258, true, (10823/31250)⟩⟩, ⟨.polynomial 59, [90, 89, 34], ⟨129, true, (88141/250000)⟩⟩, ⟨.polynomial 60, [86, 84, 17], ⟨359, true, (2413/8000)⟩⟩, ⟨.polynomial 62, [35, 79, 22], ⟨469, true, (337957/1000000)⟩⟩, ⟨.polynomial 63, [33, 78, 26], ⟨568, true, (83651/250000)⟩⟩, ⟨.polynomial 64, [105, 52, 8, 44, 74], ⟨18, true, (105679/500000)⟩⟩]
def state41 : List Endpoint := [⟨18, true, (105679/500000)⟩, ⟨568, true, (83651/250000)⟩, ⟨469, true, (337957/1000000)⟩, ⟨359, true, (2413/8000)⟩, ⟨129, true, (88141/250000)⟩, ⟨258, true, (10823/31250)⟩, ⟨249, true, (10593/25000)⟩, ⟨58, true, (52813/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 1, [107, 103, 106, 55, 72], ⟨15, true, (24133/200000)⟩⟩, ⟨.polynomial 2, [108, 102, 106, 8, 74], ⟨56, true, (188497/1000000)⟩⟩, ⟨.polynomial 4, [100, 96, 8, 97, 64], ⟨246, true, (18257/100000)⟩⟩, ⟨.polynomial 5, [110, 94, 12, 96, 78], ⟨358, true, (77501/500000)⟩⟩, ⟨.polynomial 65, [109, 0, 13, 41, 78], ⟨368, true, (89487/500000)⟩⟩, ⟨.polynomial 66, [103, 43, 2, 88, 27], ⟨247, true, (16209/100000)⟩⟩, ⟨.polynomial 67, [19, 9, 61, 50, 80], ⟨259, true, (96647/500000)⟩⟩, ⟨.polynomial 10, [114, 88, 6, 10, 66], ⟨59, true, (119357/1000000)⟩⟩]
def state42 : List Endpoint := [⟨59, true, (119357/1000000)⟩, ⟨259, true, (96647/500000)⟩, ⟨247, true, (16209/100000)⟩, ⟨368, true, (89487/500000)⟩, ⟨358, true, (77501/500000)⟩, ⟨246, true, (18257/100000)⟩, ⟨56, true, (188497/1000000)⟩, ⟨15, true, (24133/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 68, [115, 43, 6, 98, 37], ⟨57, true, (44243/250000)⟩⟩, ⟨.polynomial 12, [107, 90, 13, 96, 73], ⟨149, true, (70849/500000)⟩⟩, ⟨.polynomial 13, [19, 95, 17, 101, 68], ⟨48, true, (17679/125000)⟩⟩, ⟨.polynomial 70, [61, 20, 12, 121, 16, 116, 85], ⟨268, true, (64999/500000)⟩⟩, ⟨.polynomial 15, [56, 116, 102, 26, 108, 23, 83], ⟨237, true, (37681/250000)⟩⟩, ⟨.polynomial 82, [56, 114, 108, 20, 63, 13, 90], ⟨156, true, (106467/500000)⟩⟩, ⟨.polynomial 71, [109, 55, 33, 14, 34, 115, 91], ⟨167, true, (135143/1000000)⟩⟩, ⟨.polynomial 21, [60, 111, 98, 28, 119, 58, 82], ⟨17, true, (6387/40000)⟩⟩]
def state43 : List Endpoint := [⟨17, true, (6387/40000)⟩, ⟨167, true, (135143/1000000)⟩, ⟨156, true, (106467/500000)⟩, ⟨237, true, (37681/250000)⟩, ⟨268, true, (64999/500000)⟩, ⟨48, true, (17679/125000)⟩, ⟨149, true, (70849/500000)⟩, ⟨57, true, (44243/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨17, true, (6387/40000)⟩, ⟨167, true, (135143/1000000)⟩, ⟨156, true, (106467/500000)⟩, ⟨237, true, (37681/250000)⟩, ⟨268, true, (64999/500000)⟩, ⟨48, true, (17679/125000)⟩, ⟨149, true, (70849/500000)⟩, ⟨57, true, (44243/250000)⟩, ⟨59, true, (119357/1000000)⟩, ⟨259, true, (96647/500000)⟩, ⟨247, true, (16209/100000)⟩, ⟨368, true, (89487/500000)⟩, ⟨358, true, (77501/500000)⟩, ⟨56, true, (188497/1000000)⟩, ⟨568, true, (83651/250000)⟩, ⟨469, true, (337957/1000000)⟩, ⟨359, true, (2413/8000)⟩, ⟨129, true, (88141/250000)⟩, ⟨49, true, (184311/500000)⟩, ⟨38, true, (182233/500000)⟩, ⟨37, true, (66343/200000)⟩, ⟨27, true, (9039/31250)⟩, ⟨235, false, (139047/200000)⟩, ⟨37, false, (142853/250000)⟩, ⟨579, true, (37/320)⟩, ⟨478, true, (98217/1000000)⟩, ⟨468, true, (57039/500000)⟩, ⟨356, true, (187863/500000)⟩, ⟨78, true, (152607/1000000)⟩, ⟨14, true, (344397/1000000)⟩, ⟨39, true, (203937/500000)⟩, ⟨347, true, (14149/100000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 24, 25, 26, 28, 31, 34, 37, 48, 49, 53, 57, 61, 62, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [26, 83, 75, 72, 5, 69, 37], ⟨46, true, (52947/500000)⟩⟩, ⟨.polynomial 73, [0, 18, 16, 84, 19, 70, 41], ⟨69, true, (118751/1000000)⟩⟩, ⟨.polynomial 24, [83, 70, 18, 84, 10, 75, 48], ⟨256, true, (7993/62500)⟩⟩, ⟨.polynomial 25, [19, 24, 11, 6, 33, 73, 51], ⟨279, true, (42323/250000)⟩⟩, ⟨.polynomial 74, [59, 77, 21, 31, 13, 67, 42], ⟨369, true, (49433/250000)⟩⟩, ⟨.polynomial 27, [77, 67, 11, 8, 22, 36, 44], ⟨137, true, (77623/500000)⟩⟩, ⟨.polynomial 28, [87, 31, 18, 84, 25, 66, 49], ⟨347, true, (142143/1000000)⟩⟩, ⟨.polynomial 75, [79, 82, 36, 11, 90, 33, 60], ⟨168, true, (186707/1000000)⟩⟩]
def state44 : List Endpoint := [⟨168, true, (186707/1000000)⟩, ⟨347, true, (142143/1000000)⟩, ⟨137, true, (77623/500000)⟩, ⟨369, true, (49433/250000)⟩, ⟨279, true, (42323/250000)⟩, ⟨256, true, (7993/62500)⟩, ⟨69, true, (118751/1000000)⟩, ⟨46, true, (52947/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 77, [90, 83, 12], ⟨28, true, (157999/500000)⟩⟩, ⟨.polynomial 78, [91, 7, 77], ⟨29, true, (304751/1000000)⟩⟩, ⟨.polynomial 34, [89, 85, 21], ⟨38, true, (182487/500000)⟩⟩, ⟨.polynomial 35, [90, 9, 6], ⟨39, true, (409483/1000000)⟩⟩, ⟨.polynomial 36, [90, 12, 69], ⟨14, true, (13827/40000)⟩⟩, ⟨.polynomial 83, [20, 41, 67], ⟨58, true, (422579/1000000)⟩⟩, ⟨.polynomial 37, [17, 84, 78], ⟨235, true, (84181/250000)⟩⟩, ⟨.polynomial 38, [25, 11, 71], ⟨249, true, (212191/500000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (212191/500000)⟩, ⟨235, true, (84181/250000)⟩, ⟨58, true, (422579/1000000)⟩, ⟨14, true, (13827/40000)⟩, ⟨39, true, (409483/1000000)⟩, ⟨38, true, (182487/500000)⟩, ⟨29, true, (304751/1000000)⟩, ⟨28, true, (157999/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 84, [13, 85, 18], ⟨125, true, (216911/500000)⟩⟩, ⟨.polynomial 40, [86, 21, 9], ⟨128, true, (81941/200000)⟩⟩, ⟨.polynomial 42, [11, 80, 74], ⟨349, true, (328143/1000000)⟩⟩, ⟨.polynomial 85, [39, 66], ⟨78, true, (19137/125000)⟩⟩, ⟨.polynomial 86, [5, 61], ⟨234, true, (13701/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 18, 34, 103, 98, 38, 76], ⟨169, true, (83589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 26, 97, 104, 100, 32, 47], ⟨467, true, (4273/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 91, 21, 105, 104, 8, 39], ⟨356, true, (375901/1000000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (375901/1000000)⟩, ⟨467, true, (4273/40000)⟩, ⟨169, true, (83589/500000)⟩, ⟨234, true, (13701/125000)⟩, ⟨78, true, (19137/125000)⟩, ⟨349, true, (328143/1000000)⟩, ⟨128, true, (81941/200000)⟩, ⟨125, true, (216911/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [74, 92, 22, 106, 44, 27, 86], ⟨367, true, (73039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 93, 23, 107, 32, 95, 49], ⟨567, true, (11111/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [74, 2, 39, 105, 15, 38], ⟨368, true, (44819/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 3, 40, 106, 32, 92, 86], ⟨468, true, (114527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 92, 35, 48, 33, 93, 87], ⟨478, true, (49163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [52, 4, 105, 108, 37, 45, 53], ⟨569, true, (146851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [77, 3, 105, 109, 77], ⟨36, false, (278581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [78, 4, 106, 110, 112, 17], ⟨56, true, (188509/1000000)⟩⟩]
def state47 : List Endpoint := [⟨56, true, (188509/1000000)⟩, ⟨36, false, (278581/1000000)⟩, ⟨569, true, (146851/1000000)⟩, ⟨478, true, (49163/500000)⟩, ⟨468, true, (114527/1000000)⟩, ⟨368, true, (44819/250000)⟩, ⟨567, true, (11111/100000)⟩, ⟨367, true, (73039/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [79, 5, 107, 111, 80, 44], ⟨356, false, (533959/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [78, 93, 40, 111, 108, 5, 47], ⟨678, true, (26217/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [78, 91, 34, 112, 25, 105, 16], ⟨278, true, (8033/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [57, 99, 105, 38, 25, 23, 43], ⟨79, true, (91483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [77, 96, 106, 46, 104, 51, 6], ⟨679, true, (69333/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [73, 15, 105, 106, 109, 21], ⟨246, true, (91339/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [74, 16, 106, 107, 17, 104, 19], ⟨346, true, (101331/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [75, 17, 107, 108, 79, 45], ⟨146, false, (4489/8000)⟩⟩]
def state48 : List Endpoint := [⟨146, false, (4489/8000)⟩, ⟨346, true, (101331/500000)⟩, ⟨246, true, (91339/500000)⟩, ⟨679, true, (69333/500000)⟩, ⟨79, true, (91483/500000)⟩, ⟨278, true, (8033/50000)⟩, ⟨678, true, (26217/200000)⟩, ⟨356, false, (533959/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨146, false, (4489/8000)⟩, ⟨346, true, (101331/500000)⟩, ⟨246, true, (91339/500000)⟩, ⟨679, true, (69333/500000)⟩, ⟨79, true, (91483/500000)⟩, ⟨278, true, (8033/50000)⟩, ⟨678, true, (26217/200000)⟩, ⟨356, false, (533959/1000000)⟩, ⟨56, true, (188509/1000000)⟩, ⟨36, false, (278581/1000000)⟩, ⟨478, true, (49163/500000)⟩, ⟨468, true, (114527/1000000)⟩, ⟨368, true, (44819/250000)⟩, ⟨567, true, (11111/100000)⟩, ⟨367, true, (73039/500000)⟩, ⟨356, true, (375901/1000000)⟩, ⟨467, true, (4273/40000)⟩, ⟨169, true, (83589/500000)⟩, ⟨78, true, (19137/125000)⟩, ⟨125, true, (216911/500000)⟩, ⟨235, true, (84181/250000)⟩, ⟨14, true, (13827/40000)⟩, ⟨39, true, (409483/1000000)⟩, ⟨347, true, (142143/1000000)⟩, ⟨137, true, (77623/500000)⟩, ⟨279, true, (42323/250000)⟩, ⟨256, true, (7993/62500)⟩, ⟨46, true, (52947/500000)⟩, ⟨167, true, (135143/1000000)⟩, ⟨48, true, (17679/125000)⟩, ⟨59, true, (119357/1000000)⟩, ⟨359, true, (2413/8000)⟩, ⟨129, true, (88141/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 25, 27, 28, 33, 34, 36, 37, 39, 41, 45, 48, 56, 57, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 57, 24, 23, 31, 58, 55], ⟨579, true, (28907/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 57, 63, 24, 75, 73, 33], ⟨127, true, (339441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [37, 58, 64, 25, 75, 4, 70], ⟨267, true, (25819/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [10, 16, 17, 67, 51, 12], ⟨37, false, (57093/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 17, 18, 68, 85, 12], ⟨57, true, (35449/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 33, 21, 62, 77, 7], ⟨247, true, (81199/500000)⟩⟩, ⟨.polynomial 47, [13, 48], ⟨235, false, (173779/250000)⟩⟩, ⟨.polynomial 49, [89, 34, 9], ⟨24, true, (95393/250000)⟩⟩]
def state49 : List Endpoint := [⟨24, true, (95393/250000)⟩, ⟨235, false, (173779/250000)⟩, ⟨247, true, (81199/500000)⟩, ⟨57, true, (35449/200000)⟩, ⟨37, false, (57093/100000)⟩, ⟨267, true, (25819/250000)⟩, ⟨127, true, (339441/1000000)⟩, ⟨579, true, (28907/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [90, 16, 34], ⟨25, true, (409397/1000000)⟩⟩, ⟨.polynomial 51, [91, 85, 6], ⟨27, true, (72319/250000)⟩⟩, ⟨.polynomial 52, [89, 37, 11], ⟨34, true, (100389/250000)⟩⟩, ⟨.polynomial 53, [90, 87, 25], ⟨37, true, (166039/500000)⟩⟩, ⟨.polynomial 54, [91, 87, 24], ⟨38, true, (91319/250000)⟩⟩, ⟨.polynomial 56, [91, 17, 69], ⟨49, true, (184483/500000)⟩⟩, ⟨.polynomial 80, [9, 32, 68], ⟨58, true, (423341/1000000)⟩⟩, ⟨.polynomial 81, [9, 40, 71], ⟨249, true, (42469/100000)⟩⟩]
def state50 : List Endpoint := [⟨249, true, (42469/100000)⟩, ⟨58, true, (423341/1000000)⟩, ⟨49, true, (184483/500000)⟩, ⟨38, true, (91319/250000)⟩, ⟨37, true, (166039/500000)⟩, ⟨34, true, (100389/250000)⟩, ⟨27, true, (72319/250000)⟩, ⟨25, true, (409397/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 58, [86, 21, 70], ⟨258, true, (17333/50000)⟩⟩, ⟨.polynomial 59, [86, 85, 34], ⟨129, true, (176589/500000)⟩⟩, ⟨.polynomial 60, [82, 80, 17], ⟨359, true, (75407/250000)⟩⟩, ⟨.polynomial 87, [79, 35, 32], ⟨456, true, (62187/200000)⟩⟩, ⟨.polynomial 62, [36, 76, 23], ⟨469, true, (338491/1000000)⟩⟩, ⟨.polynomial 63, [34, 75, 27], ⟨568, true, (67039/200000)⟩⟩, ⟨.polynomial 64, [102, 51, 9, 43, 71], ⟨18, true, (212669/1000000)⟩⟩, ⟨.polynomial 1, [104, 100, 103, 53, 69], ⟨15, true, (3771/31250)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (3771/31250)⟩, ⟨18, true, (212669/1000000)⟩, ⟨568, true, (67039/200000)⟩, ⟨469, true, (338491/1000000)⟩, ⟨456, true, (62187/200000)⟩, ⟨359, true, (75407/250000)⟩, ⟨129, true, (176589/500000)⟩, ⟨258, true, (17333/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 2, [105, 99, 103, 9, 71], ⟨56, true, (94319/500000)⟩⟩, ⟨.polynomial 4, [97, 93, 9, 94, 62], ⟨246, true, (22841/125000)⟩⟩, ⟨.polynomial 5, [107, 91, 13, 93, 75], ⟨358, true, (77581/500000)⟩⟩, ⟨.polynomial 65, [106, 0, 14, 42, 75], ⟨368, true, (179427/1000000)⟩⟩, ⟨.polynomial 66, [100, 44, 2, 85, 28], ⟨247, true, (81203/500000)⟩⟩, ⟨.polynomial 67, [20, 10, 59, 49, 77], ⟨259, true, (24193/125000)⟩⟩, ⟨.polynomial 10, [111, 85, 6, 11, 64], ⟨59, true, (373/3125)⟩⟩, ⟨.polynomial 68, [112, 44, 6, 95, 38], ⟨57, true, (177267/1000000)⟩⟩]
def state52 : List Endpoint := [⟨57, true, (177267/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨259, true, (24193/125000)⟩, ⟨247, true, (81203/500000)⟩, ⟨368, true, (179427/1000000)⟩, ⟨358, true, (77581/500000)⟩, ⟨246, true, (22841/125000)⟩, ⟨56, true, (94319/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 12, [104, 87, 14, 93, 71], ⟨149, true, (28361/200000)⟩⟩, ⟨.polynomial 13, [20, 92, 18, 98, 66], ⟨48, true, (4429/31250)⟩⟩, ⟨.polynomial 70, [60, 21, 12, 118, 17, 113, 82], ⟨268, true, (130223/1000000)⟩⟩, ⟨.polynomial 15, [55, 113, 99, 27, 105, 24, 80], ⟨237, true, (18867/125000)⟩⟩, ⟨.polynomial 82, [55, 111, 105, 21, 62, 13, 87], ⟨156, true, (3342/15625)⟩⟩, ⟨.polynomial 71, [106, 55, 34, 14, 35, 112, 88], ⟨167, true, (135577/1000000)⟩⟩, ⟨.polynomial 21, [59, 108, 95, 29, 116, 57, 79], ⟨17, true, (80121/500000)⟩⟩, ⟨.polynomial 72, [50, 122, 114, 111, 5, 108, 77], ⟨46, true, (105977/1000000)⟩⟩]
def state53 : List Endpoint := [⟨46, true, (105977/1000000)⟩, ⟨17, true, (80121/500000)⟩, ⟨167, true, (135577/1000000)⟩, ⟨156, true, (3342/15625)⟩, ⟨237, true, (18867/125000)⟩, ⟨268, true, (130223/1000000)⟩, ⟨48, true, (4429/31250)⟩, ⟨149, true, (28361/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨46, true, (105977/1000000)⟩, ⟨17, true, (80121/500000)⟩, ⟨167, true, (135577/1000000)⟩, ⟨156, true, (3342/15625)⟩, ⟨237, true, (18867/125000)⟩, ⟨268, true, (130223/1000000)⟩, ⟨48, true, (4429/31250)⟩, ⟨149, true, (28361/200000)⟩, ⟨57, true, (177267/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨259, true, (24193/125000)⟩, ⟨247, true, (81203/500000)⟩, ⟨368, true, (179427/1000000)⟩, ⟨358, true, (77581/500000)⟩, ⟨56, true, (94319/500000)⟩, ⟨568, true, (67039/200000)⟩, ⟨469, true, (338491/1000000)⟩, ⟨456, true, (62187/200000)⟩, ⟨359, true, (75407/250000)⟩, ⟨129, true, (176589/500000)⟩, ⟨49, true, (184483/500000)⟩, ⟨38, true, (91319/250000)⟩, ⟨37, true, (166039/500000)⟩, ⟨27, true, (72319/250000)⟩, ⟨235, false, (173779/250000)⟩, ⟨37, false, (57093/100000)⟩, ⟨579, true, (28907/250000)⟩, ⟨146, false, (4489/8000)⟩, ⟨478, true, (49163/500000)⟩, ⟨468, true, (114527/1000000)⟩, ⟨356, true, (375901/1000000)⟩, ⟨78, true, (19137/125000)⟩, ⟨14, true, (13827/40000)⟩, ⟨39, true, (409483/1000000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 26, 27, 28, 30, 33, 36, 39, 40, 50, 51, 55, 58, 61, 62, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 73, [0, 19, 16, 80, 20, 66, 39], ⟨69, true, (59477/500000)⟩⟩, ⟨.polynomial 24, [79, 66, 19, 80, 10, 71, 46], ⟨256, true, (127889/1000000)⟩⟩, ⟨.polynomial 25, [20, 25, 11, 6, 35, 69, 49], ⟨279, true, (169511/1000000)⟩⟩, ⟨.polynomial 74, [57, 73, 22, 33, 13, 63, 41], ⟨369, true, (49531/250000)⟩⟩, ⟨.polynomial 28, [82, 32, 17, 79, 25, 62, 46], ⟨347, true, (28469/200000)⟩⟩, ⟨.polynomial 75, [74, 77, 37, 10, 85, 34, 57], ⟨168, true, (11697/62500)⟩⟩, ⟨.polynomial 77, [85, 78, 11], ⟨28, true, (316223/1000000)⟩⟩, ⟨.polynomial 78, [86, 6, 72], ⟨29, true, (152477/500000)⟩⟩]
def state54 : List Endpoint := [⟨29, true, (152477/500000)⟩, ⟨28, true, (316223/1000000)⟩, ⟨168, true, (11697/62500)⟩, ⟨347, true, (28469/200000)⟩, ⟨369, true, (49531/250000)⟩, ⟨279, true, (169511/1000000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨69, true, (59477/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 34, [84, 80, 20], ⟨38, true, (365427/1000000)⟩⟩, ⟨.polynomial 35, [85, 8, 5], ⟨39, true, (205039/500000)⟩⟩, ⟨.polynomial 36, [85, 11, 66], ⟨14, true, (173121/500000)⟩⟩, ⟨.polynomial 83, [19, 42, 64], ⟨58, true, (423363/1000000)⟩⟩, ⟨.polynomial 37, [16, 79, 73], ⟨235, true, (42117/125000)⟩⟩, ⟨.polynomial 38, [24, 10, 68], ⟨249, true, (424917/1000000)⟩⟩, ⟨.polynomial 84, [12, 80, 17], ⟨125, true, (434777/1000000)⟩⟩, ⟨.polynomial 40, [81, 20, 9], ⟨128, true, (3283/8000)⟩⟩]
def state55 : List Endpoint := [⟨128, true, (3283/8000)⟩, ⟨125, true, (434777/1000000)⟩, ⟨249, true, (424917/1000000)⟩, ⟨235, true, (42117/125000)⟩, ⟨58, true, (423363/1000000)⟩, ⟨14, true, (173121/500000)⟩, ⟨39, true, (205039/500000)⟩, ⟨38, true, (365427/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 42, [11, 75, 71], ⟨349, true, (65669/200000)⟩⟩, ⟨.polynomial 85, [39, 63], ⟨78, true, (153263/1000000)⟩⟩, ⟨.polynomial 86, [5, 58], ⟨234, true, (109677/1000000)⟩⟩, ⟨.polynomial 88, [36, 46], ⟨145, true, (4387/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [71, 18, 34, 99, 94, 39, 74], ⟨169, true, (167409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 26, 93, 100, 96, 32, 49], ⟨467, true, (13363/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 87, 21, 101, 100, 9, 40], ⟨356, true, (187981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [72, 88, 22, 102, 45, 27, 82], ⟨367, true, (146207/1000000)⟩⟩]
def state56 : List Endpoint := [⟨367, true, (146207/1000000)⟩, ⟨356, true, (187981/500000)⟩, ⟨467, true, (13363/125000)⟩, ⟨169, true, (167409/1000000)⟩, ⟨145, true, (4387/31250)⟩, ⟨234, true, (109677/1000000)⟩, ⟨78, true, (153263/1000000)⟩, ⟨349, true, (65669/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [73, 89, 23, 103, 32, 91, 50], ⟨567, true, (2779/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [72, 2, 39, 101, 16, 38], ⟨368, true, (179521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 3, 40, 102, 32, 88, 83], ⟨468, true, (114663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 88, 35, 49, 33, 89, 84], ⟨478, true, (49179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [53, 4, 101, 104, 37, 46, 54], ⟨569, true, (146881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [75, 3, 101, 105, 75], ⟨36, false, (4349/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 4, 102, 106, 108, 18], ⟨56, true, (94321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [77, 5, 103, 107, 78, 44], ⟨356, false, (133483/250000)⟩⟩]
def state57 : List Endpoint := [⟨356, false, (133483/250000)⟩, ⟨56, true, (94321/500000)⟩, ⟨36, false, (4349/15625)⟩, ⟨569, true, (146881/1000000)⟩, ⟨478, true, (49179/500000)⟩, ⟨468, true, (114663/1000000)⟩, ⟨368, true, (179521/1000000)⟩, ⟨567, true, (2779/25000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [76, 90, 40, 107, 104, 5, 47], ⟨678, true, (131209/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [76, 89, 34, 108, 26, 101, 17], ⟨278, true, (40193/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [58, 95, 101, 38, 26, 24, 43], ⟨79, true, (91543/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [75, 93, 102, 46, 100, 51, 6], ⟨679, true, (138769/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [72, 15, 101, 102, 105, 22], ⟨246, true, (36553/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [73, 16, 102, 103, 18, 100, 20], ⟨346, true, (202741/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [74, 17, 103, 104, 77, 45], ⟨146, false, (561107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [74, 94, 98, 34, 110, 108, 58], ⟨127, true, (339567/1000000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (339567/1000000)⟩, ⟨146, false, (561107/1000000)⟩, ⟨346, true, (202741/1000000)⟩, ⟨246, true, (36553/200000)⟩, ⟨679, true, (138769/1000000)⟩, ⟨79, true, (91543/500000)⟩, ⟨278, true, (40193/250000)⟩, ⟨678, true, (131209/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨127, true, (339567/1000000)⟩, ⟨146, false, (561107/1000000)⟩, ⟨346, true, (202741/1000000)⟩, ⟨246, true, (36553/200000)⟩, ⟨679, true, (138769/1000000)⟩, ⟨79, true, (91543/500000)⟩, ⟨278, true, (40193/250000)⟩, ⟨678, true, (131209/1000000)⟩, ⟨356, false, (133483/250000)⟩, ⟨56, true, (94321/500000)⟩, ⟨36, false, (4349/15625)⟩, ⟨478, true, (49179/500000)⟩, ⟨468, true, (114663/1000000)⟩, ⟨368, true, (179521/1000000)⟩, ⟨567, true, (2779/25000)⟩, ⟨367, true, (146207/1000000)⟩, ⟨356, true, (187981/500000)⟩, ⟨467, true, (13363/125000)⟩, ⟨169, true, (167409/1000000)⟩, ⟨145, true, (4387/31250)⟩, ⟨78, true, (153263/1000000)⟩, ⟨125, true, (434777/1000000)⟩, ⟨235, true, (42117/125000)⟩, ⟨14, true, (173121/500000)⟩, ⟨39, true, (205039/500000)⟩, ⟨347, true, (28469/200000)⟩, ⟨279, true, (169511/1000000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨46, true, (105977/1000000)⟩, ⟨167, true, (135577/1000000)⟩, ⟨48, true, (4429/31250)⟩, ⟨59, true, (373/3125)⟩, ⟨359, true, (75407/250000)⟩, ⟨579, true, (28907/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 29, 30, 35, 37, 38, 40, 42, 46, 49, 58, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [35, 54, 58, 25, 69, 3, 64], ⟨267, true, (51643/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 15, 16, 61, 47, 11], ⟨37, false, (114159/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 16, 17, 62, 79, 11], ⟨57, true, (88671/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 32, 20, 58, 71, 6], ⟨247, true, (32503/200000)⟩⟩, ⟨.polynomial 47, [12, 45], ⟨235, false, (17377/25000)⟩⟩, ⟨.polynomial 49, [83, 33, 8], ⟨24, true, (190871/500000)⟩⟩, ⟨.polynomial 50, [84, 15, 33], ⟨25, true, (409531/1000000)⟩⟩, ⟨.polynomial 51, [85, 79, 6], ⟨27, true, (144643/500000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (144643/500000)⟩, ⟨25, true, (409531/1000000)⟩, ⟨24, true, (190871/500000)⟩, ⟨235, false, (17377/25000)⟩, ⟨247, true, (32503/200000)⟩, ⟨57, true, (88671/500000)⟩, ⟨37, false, (114159/200000)⟩, ⟨267, true, (51643/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [83, 36, 10], ⟨34, true, (200859/500000)⟩⟩, ⟨.polynomial 53, [84, 81, 24], ⟨37, true, (332207/1000000)⟩⟩, ⟨.polynomial 54, [85, 81, 23], ⟨38, true, (365521/1000000)⟩⟩, ⟨.polynomial 56, [85, 16, 65], ⟨49, true, (184543/500000)⟩⟩, ⟨.polynomial 80, [9, 32, 64], ⟨58, true, (84721/200000)⟩⟩, ⟨.polynomial 81, [9, 39, 67], ⟨249, true, (212513/500000)⟩⟩, ⟨.polynomial 58, [80, 20, 66], ⟨258, true, (86693/250000)⟩⟩, ⟨.polynomial 59, [80, 79, 33], ⟨129, true, (353409/1000000)⟩⟩]
def state60 : List Endpoint := [⟨129, true, (353409/1000000)⟩, ⟨258, true, (86693/250000)⟩, ⟨249, true, (212513/500000)⟩, ⟨58, true, (84721/200000)⟩, ⟨49, true, (184543/500000)⟩, ⟨38, true, (365521/1000000)⟩, ⟨37, true, (332207/1000000)⟩, ⟨34, true, (200859/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 87, [73, 33, 30], ⟨456, true, (38883/125000)⟩⟩, ⟨.polynomial 62, [34, 71, 21], ⟨469, true, (338673/1000000)⟩⟩, ⟨.polynomial 63, [32, 70, 25], ⟨568, true, (335369/1000000)⟩⟩, ⟨.polynomial 64, [95, 49, 8, 42, 66], ⟨18, true, (4263/20000)⟩⟩, ⟨.polynomial 2, [97, 91, 95, 7, 65], ⟨56, true, (188683/1000000)⟩⟩, ⟨.polynomial 4, [89, 85, 7, 86, 57], ⟨246, true, (182783/1000000)⟩⟩, ⟨.polynomial 5, [99, 83, 11, 85, 69], ⟨358, true, (155211/1000000)⟩⟩, ⟨.polynomial 65, [98, 0, 12, 39, 69], ⟨368, true, (11223/62500)⟩⟩]
def state61 : List Endpoint := [⟨368, true, (11223/62500)⟩, ⟨358, true, (155211/1000000)⟩, ⟨246, true, (182783/1000000)⟩, ⟨56, true, (188683/1000000)⟩, ⟨18, true, (4263/20000)⟩, ⟨568, true, (335369/1000000)⟩, ⟨469, true, (338673/1000000)⟩, ⟨456, true, (38883/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [92, 41, 2, 79, 25], ⟨247, true, (81259/500000)⟩⟩, ⟨.polynomial 67, [18, 57, 56, 47, 71], ⟨259, true, (193623/1000000)⟩⟩, ⟨.polynomial 68, [103, 40, 5, 86, 34], ⟨57, true, (177349/1000000)⟩⟩, ⟨.polynomial 12, [95, 80, 11, 46, 65], ⟨149, true, (3547/25000)⟩⟩, ⟨.polynomial 13, [17, 84, 15, 89, 62], ⟨48, true, (141819/1000000)⟩⟩, ⟨.polynomial 70, [56, 18, 10, 109, 14, 104, 75], ⟨268, true, (32573/250000)⟩⟩, ⟨.polynomial 15, [52, 104, 90, 24, 96, 21, 74], ⟨237, true, (151009/1000000)⟩⟩, ⟨.polynomial 82, [52, 102, 96, 18, 58, 11, 80], ⟨156, true, (107119/500000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (107119/500000)⟩, ⟨237, true, (151009/1000000)⟩, ⟨268, true, (32573/250000)⟩, ⟨48, true, (141819/1000000)⟩, ⟨149, true, (3547/25000)⟩, ⟨57, true, (177349/1000000)⟩, ⟨259, true, (193623/1000000)⟩, ⟨247, true, (81259/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 71, [97, 52, 31, 12, 32, 103, 81], ⟨167, true, (27147/200000)⟩⟩, ⟨.polynomial 21, [56, 99, 88, 26, 107, 54, 73], ⟨17, true, (32093/200000)⟩⟩, ⟨.polynomial 72, [46, 113, 105, 102, 5, 99, 71], ⟨46, true, (106003/1000000)⟩⟩, ⟨.polynomial 73, [0, 19, 17, 114, 23, 100, 74], ⟨69, true, (4761/40000)⟩⟩, ⟨.polynomial 25, [68, 28, 67, 5, 60, 102, 82], ⟨279, true, (16959/100000)⟩⟩, ⟨.polynomial 74, [90, 106, 21, 53, 11, 96, 75], ⟨369, true, (49567/250000)⟩⟩, ⟨.polynomial 28, [115, 49, 15, 112, 27, 95, 80], ⟨347, true, (71203/500000)⟩⟩, ⟨.polynomial 75, [107, 110, 62, 9, 118, 51, 90], ⟨168, true, (46831/250000)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (46831/250000)⟩, ⟨347, true, (71203/500000)⟩, ⟨369, true, (49567/250000)⟩, ⟨279, true, (16959/100000)⟩, ⟨69, true, (4761/40000)⟩, ⟨46, true, (106003/1000000)⟩, ⟨17, true, (32093/200000)⟩, ⟨167, true, (27147/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨168, true, (46831/250000)⟩, ⟨347, true, (71203/500000)⟩, ⟨369, true, (49567/250000)⟩, ⟨279, true, (16959/100000)⟩, ⟨69, true, (4761/40000)⟩, ⟨46, true, (106003/1000000)⟩, ⟨17, true, (32093/200000)⟩, ⟨167, true, (27147/200000)⟩, ⟨156, true, (107119/500000)⟩, ⟨237, true, (151009/1000000)⟩, ⟨268, true, (32573/250000)⟩, ⟨48, true, (141819/1000000)⟩, ⟨149, true, (3547/25000)⟩, ⟨57, true, (177349/1000000)⟩, ⟨247, true, (81259/500000)⟩, ⟨368, true, (11223/62500)⟩, ⟨358, true, (155211/1000000)⟩, ⟨56, true, (188683/1000000)⟩, ⟨568, true, (335369/1000000)⟩, ⟨469, true, (338673/1000000)⟩, ⟨456, true, (38883/125000)⟩, ⟨129, true, (353409/1000000)⟩, ⟨37, true, (332207/1000000)⟩, ⟨235, false, (17377/25000)⟩, ⟨37, false, (114159/200000)⟩, ⟨146, false, (561107/1000000)⟩, ⟨478, true, (49179/500000)⟩, ⟨78, true, (153263/1000000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨359, true, (75407/250000)⟩, ⟨579, true, (28907/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 24, 30, 35, 38, 41, 51, 60, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 77, [76, 69, 10], ⟨28, true, (79073/250000)⟩⟩, ⟨.polynomial 78, [77, 5, 63], ⟨29, true, (12201/40000)⟩⟩, ⟨.polynomial 34, [75, 71, 17], ⟨38, true, (5712/15625)⟩⟩, ⟨.polynomial 35, [76, 7, 5], ⟨39, true, (410293/1000000)⟩⟩, ⟨.polynomial 36, [76, 10, 57], ⟨14, true, (69293/200000)⟩⟩, ⟨.polynomial 83, [18, 32, 55], ⟨58, true, (105903/250000)⟩⟩, ⟨.polynomial 37, [15, 70, 64], ⟨235, true, (337009/1000000)⟩⟩, ⟨.polynomial 38, [21, 10, 59], ⟨249, true, (106277/250000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (106277/250000)⟩, ⟨235, true, (337009/1000000)⟩, ⟨58, true, (105903/250000)⟩, ⟨14, true, (69293/200000)⟩, ⟨39, true, (410293/1000000)⟩, ⟨38, true, (5712/15625)⟩, ⟨29, true, (12201/40000)⟩, ⟨28, true, (79073/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 84, [36, 71, 16], ⟨125, true, (435127/1000000)⟩⟩, ⟨.polynomial 40, [72, 19, 9], ⟨128, true, (51327/125000)⟩⟩, ⟨.polynomial 42, [11, 66, 62], ⟨349, true, (164203/500000)⟩⟩, ⟨.polynomial 85, [33, 54], ⟨78, true, (153323/1000000)⟩⟩, ⟨.polynomial 86, [5, 50], ⟨234, true, (1097/10000)⟩⟩, ⟨.polynomial 88, [33, 38], ⟨145, true, (140447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 42, 31, 90, 85, 35, 65], ⟨169, true, (167493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 25, 84, 91, 87, 29, 41], ⟨467, true, (10693/100000)⟩⟩]
def state65 : List Endpoint := [⟨467, true, (10693/100000)⟩, ⟨169, true, (167493/1000000)⟩, ⟨145, true, (140447/1000000)⟩, ⟨234, true, (1097/10000)⟩, ⟨78, true, (153323/1000000)⟩, ⟨349, true, (164203/500000)⟩, ⟨128, true, (51327/125000)⟩, ⟨125, true, (435127/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 78, 20, 92, 91, 9, 46], ⟨356, true, (187991/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 79, 21, 93, 39, 26, 73], ⟨367, true, (146253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 80, 22, 94, 31, 82, 49], ⟨567, true, (55587/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [63, 2, 36, 92, 16, 35], ⟨368, true, (89799/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 3, 37, 93, 31, 79, 74], ⟨468, true, (7169/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 79, 34, 43, 32, 80, 75], ⟨478, true, (1537/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [46, 4, 92, 95, 51, 52, 53], ⟨569, true, (146889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [66, 3, 92, 96, 66], ⟨36, false, (278259/1000000)⟩⟩]
def state66 : List Endpoint := [⟨36, false, (278259/1000000)⟩, ⟨569, true, (146889/1000000)⟩, ⟨478, true, (1537/15625)⟩, ⟨468, true, (7169/62500)⟩, ⟨368, true, (89799/500000)⟩, ⟨567, true, (55587/500000)⟩, ⟨367, true, (146253/1000000)⟩, ⟨356, true, (187991/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [67, 4, 93, 97, 99, 18], ⟨56, true, (47171/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 5, 94, 98, 69, 41], ⟨356, false, (133481/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [68, 81, 39, 98, 95, 5, 44], ⟨678, true, (26249/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [68, 80, 33, 99, 26, 92, 17], ⟨278, true, (160811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [51, 86, 92, 37, 26, 24, 57], ⟨79, true, (183127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 84, 93, 43, 91, 48, 6], ⟨679, true, (27761/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 15, 92, 93, 96, 22], ⟨246, true, (45699/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [65, 16, 93, 94, 18, 91, 20], ⟨346, true, (101383/500000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (101383/500000)⟩, ⟨246, true, (45699/250000)⟩, ⟨679, true, (27761/200000)⟩, ⟨79, true, (183127/1000000)⟩, ⟨278, true, (160811/1000000)⟩, ⟨678, true, (26249/200000)⟩, ⟨356, false, (133481/250000)⟩, ⟨56, true, (47171/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [66, 17, 94, 95, 69, 44], ⟨146, false, (112219/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 85, 89, 34, 101, 99, 54], ⟨127, true, (339613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [67, 86, 90, 35, 101, 3, 96], ⟨267, true, (10329/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 16, 17, 93, 79, 11], ⟨37, false, (114151/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 17, 18, 94, 111, 11], ⟨57, true, (17737/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 44, 21, 90, 103, 6], ⟨247, true, (40639/250000)⟩⟩, ⟨.polynomial 47, [12, 77], ⟨235, false, (69507/100000)⟩⟩, ⟨.polynomial 49, [115, 44, 8], ⟨24, true, (381799/1000000)⟩⟩]
def state68 : List Endpoint := [⟨24, true, (381799/1000000)⟩, ⟨235, false, (69507/100000)⟩, ⟨247, true, (40639/250000)⟩, ⟨57, true, (17737/100000)⟩, ⟨37, false, (114151/200000)⟩, ⟨267, true, (10329/100000)⟩, ⟨127, true, (339613/1000000)⟩, ⟨146, false, (112219/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨24, true, (381799/1000000)⟩, ⟨235, false, (69507/100000)⟩, ⟨247, true, (40639/250000)⟩, ⟨57, true, (17737/100000)⟩, ⟨37, false, (114151/200000)⟩, ⟨267, true, (10329/100000)⟩, ⟨127, true, (339613/1000000)⟩, ⟨146, false, (112219/200000)⟩, ⟨346, true, (101383/500000)⟩, ⟨679, true, (27761/200000)⟩, ⟨79, true, (183127/1000000)⟩, ⟨278, true, (160811/1000000)⟩, ⟨678, true, (26249/200000)⟩, ⟨356, false, (133481/250000)⟩, ⟨56, true, (47171/250000)⟩, ⟨478, true, (1537/15625)⟩, ⟨468, true, (7169/62500)⟩, ⟨368, true, (89799/500000)⟩, ⟨567, true, (55587/500000)⟩, ⟨367, true, (146253/1000000)⟩, ⟨356, true, (187991/500000)⟩, ⟨467, true, (10693/100000)⟩, ⟨169, true, (167493/1000000)⟩, ⟨145, true, (140447/1000000)⟩, ⟨78, true, (153323/1000000)⟩, ⟨125, true, (435127/1000000)⟩, ⟨235, true, (337009/1000000)⟩, ⟨14, true, (69293/200000)⟩, ⟨39, true, (410293/1000000)⟩, ⟨279, true, (16959/100000)⟩, ⟨46, true, (106003/1000000)⟩, ⟨48, true, (141819/1000000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨359, true, (75407/250000)⟩, ⟨579, true, (28907/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 33, 35, 36, 43, 45, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 50, [80, 14, 32], ⟨25, true, (409573/1000000)⟩⟩, ⟨.polynomial 51, [81, 75, 6], ⟨27, true, (28929/100000)⟩⟩, ⟨.polynomial 52, [79, 32, 10], ⟨34, true, (401769/1000000)⟩⟩, ⟨.polynomial 53, [80, 77, 22], ⟨37, true, (332253/1000000)⟩⟩, ⟨.polynomial 54, [81, 77, 21], ⟨38, true, (182799/500000)⟩⟩, ⟨.polynomial 56, [81, 15, 61], ⟨49, true, (369127/1000000)⟩⟩, ⟨.polynomial 80, [9, 30, 60], ⟨58, true, (423693/1000000)⟩⟩, ⟨.polynomial 81, [9, 36, 63], ⟨249, true, (212573/500000)⟩⟩]
def state69 : List Endpoint := [⟨249, true, (212573/500000)⟩, ⟨58, true, (423693/1000000)⟩, ⟨49, true, (369127/1000000)⟩, ⟨38, true, (182799/500000)⟩, ⟨37, true, (332253/1000000)⟩, ⟨34, true, (401769/1000000)⟩, ⟨27, true, (28929/100000)⟩, ⟨25, true, (409573/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 58, [76, 19, 62], ⟨258, true, (346811/1000000)⟩⟩, ⟨.polynomial 59, [76, 75, 31], ⟨129, true, (353493/1000000)⟩⟩, ⟨.polynomial 87, [69, 31, 28], ⟨456, true, (4861/15625)⟩⟩, ⟨.polynomial 62, [32, 67, 20], ⟨469, true, (67747/200000)⟩⟩, ⟨.polynomial 63, [30, 66, 24], ⟨568, true, (335419/1000000)⟩⟩, ⟨.polynomial 64, [91, 44, 8, 40, 62], ⟨18, true, (213321/1000000)⟩⟩, ⟨.polynomial 2, [93, 87, 91, 7, 61], ⟨56, true, (94349/500000)⟩⟩, ⟨.polynomial 4, [85, 81, 7, 82, 53], ⟨246, true, (182803/1000000)⟩⟩]
def state70 : List Endpoint := [⟨246, true, (182803/1000000)⟩, ⟨56, true, (94349/500000)⟩, ⟨18, true, (213321/1000000)⟩, ⟨568, true, (335419/1000000)⟩, ⟨469, true, (67747/200000)⟩, ⟨456, true, (4861/15625)⟩, ⟨129, true, (353493/1000000)⟩, ⟨258, true, (346811/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 5, [95, 79, 11, 81, 65], ⟨358, true, (77613/500000)⟩⟩, ⟨.polynomial 65, [94, 0, 12, 37, 65], ⟨368, true, (179613/1000000)⟩⟩, ⟨.polynomial 66, [88, 39, 2, 75, 25], ⟨247, true, (162557/1000000)⟩⟩, ⟨.polynomial 67, [18, 53, 52, 45, 67], ⟨259, true, (12103/62500)⟩⟩, ⟨.polynomial 68, [99, 38, 5, 82, 33], ⟨57, true, (44343/250000)⟩⟩, ⟨.polynomial 12, [91, 76, 11, 44, 61], ⟨149, true, (70961/500000)⟩⟩, ⟨.polynomial 13, [17, 80, 15, 85, 58], ⟨48, true, (141849/1000000)⟩⟩, ⟨.polynomial 70, [55, 18, 10, 105, 14, 100, 71], ⟨268, true, (65157/500000)⟩⟩]
def state71 : List Endpoint := [⟨268, true, (65157/500000)⟩, ⟨48, true, (141849/1000000)⟩, ⟨149, true, (70961/500000)⟩, ⟨57, true, (44343/250000)⟩, ⟨259, true, (12103/62500)⟩, ⟨247, true, (162557/1000000)⟩, ⟨368, true, (179613/1000000)⟩, ⟨358, true, (77613/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 15, [50, 100, 86, 24, 92, 21, 70], ⟨237, true, (75517/500000)⟩⟩, ⟨.polynomial 82, [50, 98, 92, 18, 57, 11, 76], ⟨156, true, (214363/1000000)⟩⟩, ⟨.polynomial 71, [93, 50, 31, 12, 32, 99, 77], ⟨167, true, (8487/62500)⟩⟩, ⟨.polynomial 21, [54, 95, 84, 26, 103, 52, 69], ⟨17, true, (40137/250000)⟩⟩, ⟨.polynomial 72, [44, 109, 101, 98, 5, 95, 67], ⟨46, true, (106011/1000000)⟩⟩, ⟨.polynomial 73, [0, 19, 17, 110, 23, 96, 70], ⟨69, true, (119049/1000000)⟩⟩, ⟨.polynomial 25, [64, 28, 63, 5, 58, 98, 78], ⟨279, true, (169619/1000000)⟩⟩, ⟨.polynomial 74, [86, 102, 21, 51, 11, 92, 71], ⟨369, true, (198319/1000000)⟩⟩]
def state72 : List Endpoint := [⟨369, true, (198319/1000000)⟩, ⟨279, true, (169619/1000000)⟩, ⟨69, true, (119049/1000000)⟩, ⟨46, true, (106011/1000000)⟩, ⟨17, true, (40137/250000)⟩, ⟨167, true, (8487/62500)⟩, ⟨156, true, (214363/1000000)⟩, ⟨237, true, (75517/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨369, true, (198319/1000000)⟩, ⟨279, true, (169619/1000000)⟩, ⟨69, true, (119049/1000000)⟩, ⟨46, true, (106011/1000000)⟩, ⟨17, true, (40137/250000)⟩, ⟨167, true, (8487/62500)⟩, ⟨156, true, (214363/1000000)⟩, ⟨237, true, (75517/500000)⟩, ⟨268, true, (65157/500000)⟩, ⟨48, true, (141849/1000000)⟩, ⟨149, true, (70961/500000)⟩, ⟨57, true, (44343/250000)⟩, ⟨247, true, (162557/1000000)⟩, ⟨368, true, (179613/1000000)⟩, ⟨358, true, (77613/500000)⟩, ⟨56, true, (94349/500000)⟩, ⟨568, true, (335419/1000000)⟩, ⟨469, true, (67747/200000)⟩, ⟨456, true, (4861/15625)⟩, ⟨129, true, (353493/1000000)⟩, ⟨38, true, (182799/500000)⟩, ⟨37, true, (332253/1000000)⟩, ⟨235, false, (69507/100000)⟩, ⟨37, false, (114151/200000)⟩, ⟨146, false, (112219/200000)⟩, ⟨478, true, (1537/15625)⟩, ⟨468, true, (7169/62500)⟩, ⟨14, true, (69293/200000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨359, true, (75407/250000)⟩, ⟨579, true, (28907/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 27, 28, 33, 36, 39, 47, 48, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 28, [75, 25, 14, 72, 20, 55, 40], ⟨347, true, (17803/125000)⟩⟩, ⟨.polynomial 75, [67, 70, 28, 9, 78, 27, 50], ⟨168, true, (187387/1000000)⟩⟩, ⟨.polynomial 76, [78, 17, 30], ⟨25, true, (409587/1000000)⟩⟩, ⟨.polynomial 77, [79, 72, 11], ⟨28, true, (158157/500000)⟩⟩, ⟨.polynomial 78, [80, 6, 66], ⟨29, true, (305049/1000000)⟩⟩, ⟨.polynomial 34, [78, 74, 18], ⟨38, true, (365613/1000000)⟩⟩, ⟨.polynomial 35, [79, 8, 6], ⟨39, true, (6412/15625)⟩⟩, ⟨.polynomial 36, [79, 11, 60], ⟨14, true, (86637/250000)⟩⟩]
def state73 : List Endpoint := [⟨14, true, (86637/250000)⟩, ⟨39, true, (6412/15625)⟩, ⟨38, true, (365613/1000000)⟩, ⟨29, true, (305049/1000000)⟩, ⟨28, true, (158157/500000)⟩, ⟨25, true, (409587/1000000)⟩, ⟨168, true, (187387/1000000)⟩, ⟨347, true, (17803/125000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 37, [15, 72, 66], ⟨235, true, (168517/500000)⟩⟩, ⟨.polynomial 38, [21, 10, 61], ⟨249, true, (53147/125000)⟩⟩, ⟨.polynomial 84, [38, 73, 16], ⟨125, true, (108813/250000)⟩⟩, ⟨.polynomial 40, [74, 19, 9], ⟨128, true, (410701/1000000)⟩⟩, ⟨.polynomial 42, [11, 68, 64], ⟨349, true, (41053/125000)⟩⟩, ⟨.polynomial 85, [34, 56], ⟨78, true, (2396/15625)⟩⟩, ⟨.polynomial 86, [5, 52], ⟨234, true, (109709/1000000)⟩⟩, ⟨.polynomial 88, [33, 39], ⟨145, true, (140469/1000000)⟩⟩]
def state74 : List Endpoint := [⟨145, true, (140469/1000000)⟩, ⟨234, true, (109709/1000000)⟩, ⟨78, true, (2396/15625)⟩, ⟨349, true, (41053/125000)⟩, ⟨128, true, (410701/1000000)⟩, ⟨125, true, (108813/250000)⟩, ⟨249, true, (53147/125000)⟩, ⟨235, true, (168517/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 44, 31, 92, 87, 35, 67], ⟨169, true, (167523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 25, 86, 93, 89, 29, 42], ⟨467, true, (106939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 80, 20, 94, 93, 9, 48], ⟨356, true, (375989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [65, 81, 21, 95, 40, 26, 75], ⟨367, true, (36567/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 82, 22, 96, 31, 84, 51], ⟨567, true, (55589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [65, 2, 36, 94, 15, 35], ⟨368, true, (89811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 3, 37, 95, 31, 81, 76], ⟨468, true, (57359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [67, 81, 34, 44, 32, 82, 77], ⟨478, true, (98371/1000000)⟩⟩]
def state75 : List Endpoint := [⟨478, true, (98371/1000000)⟩, ⟨468, true, (57359/500000)⟩, ⟨368, true, (89811/500000)⟩, ⟨567, true, (55589/500000)⟩, ⟨367, true, (36567/250000)⟩, ⟨356, true, (375989/1000000)⟩, ⟨467, true, (106939/1000000)⟩, ⟨169, true, (167523/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [47, 4, 94, 97, 53, 54, 55], ⟨569, true, (146891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [68, 3, 94, 98, 68], ⟨36, false, (55647/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 4, 95, 99, 70, 40], ⟨356, false, (266961/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [69, 82, 38, 99, 96, 4, 43], ⟨678, true, (16407/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [69, 81, 32, 100, 24, 93, 16], ⟨278, true, (6433/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [51, 87, 93, 36, 24, 22, 58], ⟨79, true, (183141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [68, 85, 94, 42, 92, 47, 5], ⟨679, true, (2169/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [65, 14, 93, 94, 97, 21], ⟨246, true, (182807/1000000)⟩⟩]
def state76 : List Endpoint := [⟨246, true, (182807/1000000)⟩, ⟨679, true, (2169/15625)⟩, ⟨79, true, (183141/1000000)⟩, ⟨278, true, (6433/40000)⟩, ⟨678, true, (16407/125000)⟩, ⟨356, false, (266961/500000)⟩, ⟨36, false, (55647/200000)⟩, ⟨569, true, (146891/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 15, 94, 95, 17, 92, 19], ⟨346, true, (8111/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [67, 16, 95, 96, 70, 43], ⟨146, false, (8767/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 86, 90, 33, 102, 100, 53], ⟨127, true, (33963/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [68, 87, 91, 34, 102, 3, 97], ⟨267, true, (103291/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 15, 16, 94, 80, 10], ⟨37, false, (570743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 16, 17, 95, 112, 52], ⟨57, true, (88689/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 43, 20, 91, 104, 6], ⟨247, true, (162571/1000000)⟩⟩, ⟨.polynomial 47, [12, 78], ⟨235, false, (695067/1000000)⟩⟩]
def state77 : List Endpoint := [⟨235, false, (695067/1000000)⟩, ⟨247, true, (162571/1000000)⟩, ⟨57, true, (88689/500000)⟩, ⟨37, false, (570743/1000000)⟩, ⟨267, true, (103291/1000000)⟩, ⟨127, true, (33963/100000)⟩, ⟨146, false, (8767/15625)⟩, ⟨346, true, (8111/40000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨235, false, (695067/1000000)⟩, ⟨247, true, (162571/1000000)⟩, ⟨57, true, (88689/500000)⟩, ⟨37, false, (570743/1000000)⟩, ⟨267, true, (103291/1000000)⟩, ⟨127, true, (33963/100000)⟩, ⟨346, true, (8111/40000)⟩, ⟨246, true, (182807/1000000)⟩, ⟨679, true, (2169/15625)⟩, ⟨79, true, (183141/1000000)⟩, ⟨278, true, (6433/40000)⟩, ⟨678, true, (16407/125000)⟩, ⟨356, false, (266961/500000)⟩, ⟨478, true, (98371/1000000)⟩, ⟨468, true, (57359/500000)⟩, ⟨368, true, (89811/500000)⟩, ⟨567, true, (55589/500000)⟩, ⟨367, true, (36567/250000)⟩, ⟨356, true, (375989/1000000)⟩, ⟨467, true, (106939/1000000)⟩, ⟨169, true, (167523/1000000)⟩, ⟨145, true, (140469/1000000)⟩, ⟨78, true, (2396/15625)⟩, ⟨125, true, (108813/250000)⟩, ⟨235, true, (168517/500000)⟩, ⟨14, true, (86637/250000)⟩, ⟨39, true, (6412/15625)⟩, ⟨25, true, (409587/1000000)⟩, ⟨46, true, (106011/1000000)⟩, ⟨48, true, (141849/1000000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨359, true, (75407/250000)⟩, ⟨579, true, (28907/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 31, 32, 33, 37, 43, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 49, [77, 28, 7], ⟨24, true, (190909/500000)⟩⟩, ⟨.polynomial 51, [78, 72, 5], ⟨27, true, (289291/1000000)⟩⟩, ⟨.polynomial 52, [76, 30, 8], ⟨34, true, (200893/500000)⟩⟩, ⟨.polynomial 53, [77, 74, 20], ⟨37, true, (83067/250000)⟩⟩, ⟨.polynomial 54, [78, 74, 19], ⟨38, true, (182811/500000)⟩⟩, ⟨.polynomial 56, [78, 14, 58], ⟨49, true, (369141/1000000)⟩⟩, ⟨.polynomial 80, [8, 28, 57], ⟨58, true, (211861/500000)⟩⟩, ⟨.polynomial 58, [72, 17, 58], ⟨258, true, (13873/40000)⟩⟩]
def state78 : List Endpoint := [⟨258, true, (13873/40000)⟩, ⟨58, true, (211861/500000)⟩, ⟨49, true, (369141/1000000)⟩, ⟨38, true, (182811/500000)⟩, ⟨37, true, (83067/250000)⟩, ⟨34, true, (200893/500000)⟩, ⟨27, true, (289291/1000000)⟩, ⟨24, true, (190909/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 59, [72, 71, 28], ⟨129, true, (353523/1000000)⟩⟩, ⟨.polynomial 62, [28, 62, 17], ⟨469, true, (67751/200000)⟩⟩, ⟨.polynomial 63, [26, 61, 21], ⟨568, true, (167717/500000)⟩⟩, ⟨.polynomial 64, [86, 40, 6, 36, 57], ⟨18, true, (213381/1000000)⟩⟩, ⟨.polynomial 2, [88, 82, 86, 5, 56], ⟨56, true, (94351/500000)⟩⟩, ⟨.polynomial 5, [89, 73, 8, 75, 59], ⟨358, true, (155231/1000000)⟩⟩, ⟨.polynomial 65, [88, 0, 9, 32, 59], ⟨368, true, (179627/1000000)⟩⟩, ⟨.polynomial 67, [42, 47, 46, 39, 60], ⟨259, true, (193657/1000000)⟩⟩]
def state79 : List Endpoint := [⟨259, true, (193657/1000000)⟩, ⟨368, true, (179627/1000000)⟩, ⟨358, true, (155231/1000000)⟩, ⟨56, true, (94351/500000)⟩, ⟨18, true, (213381/1000000)⟩, ⟨568, true, (167717/500000)⟩, ⟨469, true, (67751/200000)⟩, ⟨129, true, (353523/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 68, [92, 32, 3, 75, 28], ⟨57, true, (177379/1000000)⟩⟩, ⟨.polynomial 12, [84, 69, 8, 38, 55], ⟨149, true, (141937/1000000)⟩⟩, ⟨.polynomial 13, [13, 73, 11, 78, 52], ⟨48, true, (141859/1000000)⟩⟩, ⟨.polynomial 70, [49, 14, 8, 98, 11, 93, 64], ⟨268, true, (1629/12500)⟩⟩, ⟨.polynomial 15, [44, 93, 79, 19, 85, 17, 63], ⟨237, true, (75521/500000)⟩⟩, ⟨.polynomial 71, [85, 43, 25, 9, 26, 91, 69], ⟨167, true, (33953/250000)⟩⟩, ⟨.polynomial 21, [47, 87, 76, 49, 95, 45, 62], ⟨17, true, (80289/500000)⟩⟩, ⟨.polynomial 72, [37, 101, 93, 90, 4, 87, 60], ⟨46, true, (106013/1000000)⟩⟩]
def state80 : List Endpoint := [⟨46, true, (106013/1000000)⟩, ⟨17, true, (80289/500000)⟩, ⟨167, true, (33953/250000)⟩, ⟨237, true, (75521/500000)⟩, ⟨268, true, (1629/12500)⟩, ⟨48, true, (141859/1000000)⟩, ⟨149, true, (141937/1000000)⟩, ⟨57, true, (177379/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 73, [0, 15, 14, 102, 18, 88, 63], ⟨69, true, (59529/500000)⟩⟩, ⟨.polynomial 25, [57, 23, 56, 4, 51, 90, 70], ⟨279, true, (42407/250000)⟩⟩, ⟨.polynomial 74, [78, 94, 17, 44, 10, 84, 64], ⟨369, true, (198337/1000000)⟩⟩, ⟨.polynomial 28, [103, 40, 13, 100, 22, 83, 68], ⟨347, true, (14243/100000)⟩⟩, ⟨.polynomial 75, [95, 98, 53, 8, 106, 42, 78], ⟨168, true, (187409/1000000)⟩⟩, ⟨.polynomial 77, [106, 99, 9], ⟨28, true, (1977/6250)⟩⟩, ⟨.polynomial 78, [107, 5, 93], ⟨29, true, (152529/500000)⟩⟩, ⟨.polynomial 34, [105, 101, 16], ⟨38, true, (365627/1000000)⟩⟩]
def state81 : List Endpoint := [⟨38, true, (365627/1000000)⟩, ⟨29, true, (152529/500000)⟩, ⟨28, true, (1977/6250)⟩, ⟨168, true, (187409/1000000)⟩, ⟨347, true, (14243/100000)⟩, ⟨369, true, (198337/1000000)⟩, ⟨279, true, (42407/250000)⟩, ⟨69, true, (59529/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨38, true, (365627/1000000)⟩, ⟨29, true, (152529/500000)⟩, ⟨28, true, (1977/6250)⟩, ⟨168, true, (187409/1000000)⟩, ⟨347, true, (14243/100000)⟩, ⟨369, true, (198337/1000000)⟩, ⟨279, true, (42407/250000)⟩, ⟨69, true, (59529/500000)⟩, ⟨46, true, (106013/1000000)⟩, ⟨17, true, (80289/500000)⟩, ⟨167, true, (33953/250000)⟩, ⟨237, true, (75521/500000)⟩, ⟨268, true, (1629/12500)⟩, ⟨48, true, (141859/1000000)⟩, ⟨149, true, (141937/1000000)⟩, ⟨57, true, (177379/1000000)⟩, ⟨358, true, (155231/1000000)⟩, ⟨56, true, (94351/500000)⟩, ⟨568, true, (167717/500000)⟩, ⟨469, true, (67751/200000)⟩, ⟨129, true, (353523/1000000)⟩, ⟨37, true, (83067/250000)⟩, ⟨27, true, (289291/1000000)⟩, ⟨235, false, (695067/1000000)⟩, ⟨247, true, (162571/1000000)⟩, ⟨37, false, (570743/1000000)⟩, ⟨478, true, (98371/1000000)⟩, ⟨78, true, (2396/15625)⟩, ⟨256, true, (127889/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨359, true, (75407/250000)⟩, ⟨579, true, (28907/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 28, 30, 32, 33, 35, 45, 54, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 35, [68, 7, 5], ⟨39, true, (82079/200000)⟩⟩, ⟨.polynomial 83, [16, 28, 48], ⟨58, true, (423723/1000000)⟩⟩, ⟨.polynomial 37, [13, 62, 56], ⟨235, true, (168521/500000)⟩⟩, ⟨.polynomial 38, [27, 9, 52], ⟨249, true, (425199/1000000)⟩⟩, ⟨.polynomial 40, [63, 16, 7], ⟨128, true, (410729/1000000)⟩⟩, ⟨.polynomial 42, [9, 58, 54], ⟨349, true, (32843/100000)⟩⟩, ⟨.polynomial 85, [27, 47], ⟨78, true, (153351/1000000)⟩⟩, ⟨.polynomial 86, [4, 44], ⟨234, true, (109711/1000000)⟩⟩]
def state82 : List Endpoint := [⟨234, true, (109711/1000000)⟩, ⟨78, true, (153351/1000000)⟩, ⟨349, true, (32843/100000)⟩, ⟨128, true, (410729/1000000)⟩, ⟨249, true, (425199/1000000)⟩, ⟨235, true, (168521/500000)⟩, ⟨58, true, (423723/1000000)⟩, ⟨39, true, (82079/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [54, 36, 25, 78, 74, 28, 56], ⟨169, true, (167533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 21, 73, 79, 76, 33, 35], ⟨467, true, (106943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [54, 68, 17, 80, 79, 7, 40], ⟨356, true, (46999/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [55, 69, 18, 81, 32, 22, 64], ⟨367, true, (73137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 70, 19, 82, 27, 72, 43], ⟨567, true, (111179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [55, 2, 30, 81, 13, 29], ⟨368, true, (17963/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 3, 31, 82, 27, 69, 65], ⟨468, true, (57361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 69, 30, 36, 28, 70, 66], ⟨478, true, (98373/1000000)⟩⟩]
def state83 : List Endpoint := [⟨478, true, (98373/1000000)⟩, ⟨468, true, (57361/500000)⟩, ⟨368, true, (17963/100000)⟩, ⟨567, true, (111179/1000000)⟩, ⟨367, true, (73137/500000)⟩, ⟨356, true, (46999/125000)⟩, ⟨467, true, (106943/1000000)⟩, ⟨169, true, (167533/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [41, 4, 81, 84, 45, 46, 47], ⟨569, true, (36723/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [58, 3, 81, 85, 86, 15], ⟨56, true, (188703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [59, 4, 82, 86, 60, 34], ⟨356, false, (533921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [59, 71, 34, 86, 83, 4, 37], ⟨678, true, (131259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [59, 70, 29, 87, 22, 81, 15], ⟨278, true, (160829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [44, 75, 81, 32, 22, 20, 50], ⟨79, true, (91573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 74, 82, 46, 80, 41, 5], ⟨679, true, (138821/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [57, 14, 81, 82, 85, 19], ⟨246, true, (182811/1000000)⟩⟩]
def state84 : List Endpoint := [⟨246, true, (182811/1000000)⟩, ⟨679, true, (138821/1000000)⟩, ⟨79, true, (91573/500000)⟩, ⟨278, true, (160829/1000000)⟩, ⟨678, true, (131259/1000000)⟩, ⟨356, false, (533921/1000000)⟩, ⟨56, true, (188703/1000000)⟩, ⟨569, true, (36723/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨246, true, (182811/1000000)⟩, ⟨679, true, (138821/1000000)⟩, ⟨79, true, (91573/500000)⟩, ⟨278, true, (160829/1000000)⟩, ⟨678, true, (131259/1000000)⟩, ⟨356, false, (533921/1000000)⟩, ⟨56, true, (188703/1000000)⟩, ⟨478, true, (98373/1000000)⟩, ⟨468, true, (57361/500000)⟩, ⟨368, true, (17963/100000)⟩, ⟨567, true, (111179/1000000)⟩, ⟨367, true, (73137/500000)⟩, ⟨356, true, (46999/125000)⟩, ⟨467, true, (106943/1000000)⟩, ⟨169, true, (167533/1000000)⟩, ⟨234, true, (109711/1000000)⟩, ⟨78, true, (153351/1000000)⟩, ⟨349, true, (32843/100000)⟩, ⟨235, true, (168521/500000)⟩, ⟨39, true, (82079/200000)⟩, ⟨46, true, (106013/1000000)⟩, ⟨167, true, (33953/250000)⟩, ⟨149, true, (141937/1000000)⟩, ⟨27, true, (289291/1000000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨59, true, (373/3125)⟩, ⟨359, true, (75407/250000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 32, 34, 38, 46, 52, 53, 54, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [29, 14, 49, 50, 15, 47, 17], ⟨346, true, (101389/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [30, 15, 50, 51, 32, 23], ⟨146, false, (280543/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 12, 13, 47, 61, 8], ⟨57, true, (177381/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 24, 16, 44, 55, 3], ⟨247, true, (162577/1000000)⟩⟩, ⟨.polynomial 49, [64, 24, 4], ⟨24, true, (5966/15625)⟩⟩, ⟨.polynomial 52, [63, 25, 4], ⟨34, true, (401791/1000000)⟩⟩, ⟨.polynomial 53, [64, 61, 17], ⟨37, true, (166137/500000)⟩⟩, ⟨.polynomial 54, [65, 61, 16], ⟨38, true, (36563/100000)⟩⟩]
def state85 : List Endpoint := [⟨38, true, (36563/100000)⟩, ⟨37, true, (166137/500000)⟩, ⟨34, true, (401791/1000000)⟩, ⟨24, true, (5966/15625)⟩, ⟨247, true, (162577/1000000)⟩, ⟨57, true, (177381/1000000)⟩, ⟨146, false, (280543/500000)⟩, ⟨346, true, (101389/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 56, [65, 10, 48], ⟨49, true, (184573/500000)⟩⟩, ⟨.polynomial 80, [6, 25, 47], ⟨58, true, (105933/250000)⟩⟩, ⟨.polynomial 58, [61, 13, 48], ⟨258, true, (346829/1000000)⟩⟩, ⟨.polynomial 59, [61, 60, 25], ⟨129, true, (353533/1000000)⟩⟩, ⟨.polynomial 62, [25, 52, 13], ⟨469, true, (84691/250000)⟩⟩, ⟨.polynomial 63, [23, 51, 17], ⟨568, true, (167719/500000)⟩⟩, ⟨.polynomial 2, [73, 68, 72, 4, 48], ⟨56, true, (5897/31250)⟩⟩, ⟨.polynomial 5, [74, 61, 7, 63, 51], ⟨358, true, (4851/31250)⟩⟩]
def state86 : List Endpoint := [⟨358, true, (4851/31250)⟩, ⟨56, true, (5897/31250)⟩, ⟨568, true, (167719/500000)⟩, ⟨469, true, (84691/250000)⟩, ⟨129, true, (353533/1000000)⟩, ⟨258, true, (346829/1000000)⟩, ⟨58, true, (105933/250000)⟩, ⟨49, true, (184573/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 65, [74, 0, 8, 28, 51], ⟨368, true, (11227/62500)⟩⟩, ⟨.polynomial 13, [9, 59, 7, 63, 44], ⟨48, true, (70931/500000)⟩⟩, ⟨.polynomial 70, [42, 10, 4, 80, 7, 76, 53], ⟨268, true, (65161/500000)⟩⟩, ⟨.polynomial 15, [37, 76, 64, 14, 70, 13, 52], ⟨237, true, (30209/200000)⟩⟩, ⟨.polynomial 72, [28, 81, 74, 72, 2, 70, 50], ⟨46, true, (53007/500000)⟩⟩, ⟨.polynomial 73, [0, 9, 8, 82, 12, 71, 52], ⟨69, true, (119061/1000000)⟩⟩, ⟨.polynomial 25, [48, 45, 47, 2, 41, 73, 57], ⟨279, true, (5301/31250)⟩⟩, ⟨.polynomial 28, [82, 30, 7, 80, 15, 66, 55], ⟨347, true, (142433/1000000)⟩⟩]
def state87 : List Endpoint := [⟨347, true, (142433/1000000)⟩, ⟨279, true, (5301/31250)⟩, ⟨69, true, (119061/1000000)⟩, ⟨46, true, (53007/500000)⟩, ⟨237, true, (30209/200000)⟩, ⟨268, true, (65161/500000)⟩, ⟨48, true, (70931/500000)⟩, ⟨368, true, (11227/62500)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨347, true, (142433/1000000)⟩, ⟨279, true, (5301/31250)⟩, ⟨69, true, (119061/1000000)⟩, ⟨237, true, (30209/200000)⟩, ⟨268, true, (65161/500000)⟩, ⟨48, true, (70931/500000)⟩, ⟨368, true, (11227/62500)⟩, ⟨56, true, (5897/31250)⟩, ⟨129, true, (353533/1000000)⟩, ⟨37, true, (166137/500000)⟩, ⟨247, true, (162577/1000000)⟩, ⟨478, true, (98373/1000000)⟩, ⟨256, true, (127889/1000000)⟩, ⟨359, true, (75407/250000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 4, 5, 6, 7, 9, 12, 17, 20, 31, 48, 50, 52, 53, 61, 63, 64, 65, 68, 69, 70, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 76, [33, 7, 12], ⟨25, true, (409593/1000000)⟩⟩, ⟨.polynomial 77, [34, 29, 5], ⟨28, true, (158161/500000)⟩⟩, ⟨.polynomial 78, [35, 4, 25], ⟨29, true, (305061/1000000)⟩⟩, ⟨.polynomial 34, [34, 31, 9], ⟨38, true, (5713/15625)⟩⟩, ⟨.polynomial 37, [7, 29, 25], ⟨235, true, (67409/200000)⟩⟩, ⟨.polynomial 38, [15, 6, 23], ⟨249, true, (425209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [22, 18, 13, 39, 35, 14, 23], ⟨169, true, (167537/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [22, 0, 30, 31, 33, 1], ⟨246, true, (182813/1000000)⟩⟩]
def state88 : List Endpoint := [⟨246, true, (182813/1000000)⟩, ⟨169, true, (167537/1000000)⟩, ⟨249, true, (425209/1000000)⟩, ⟨235, true, (67409/200000)⟩, ⟨38, true, (5713/15625)⟩, ⟨29, true, (305061/1000000)⟩, ⟨28, true, (158161/500000)⟩, ⟨25, true, (409593/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [22, 26, 28, 8, 35, 34, 16], ⟨127, true, (169819/500000)⟩⟩]
def state89 : List Endpoint := [⟨127, true, (169819/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-5713/15625),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-70931/500000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-67409/200000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-353533/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-75407/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-182813/1000000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-98373/1000000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-166137/500000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-169819/500000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6]), (-1,[1])]
def factor25 : Polynomial := [(1,[7]), (-1,[0])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor30 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-305061/1000000),[])]
def factor31 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor32 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-158161/500000),[])]
def factor37 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-409593/1000000),[])]
def factor38 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (5713/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((5713/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (70931/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((70931/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (67409/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((67409/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (353533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((353533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨359, true, (75407/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((75407/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (182813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((182813/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (98373/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((98373/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (166137/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((166137/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (169819/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((169819/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨29, true, (305061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((305061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨28, true, (158161/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((158161/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (409593/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((409593/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((162543/1000000),(360591/1000000)), ((9059/50000),(65607/200000)), ((310483/500000),(396649/500000)), ((596193/1000000),(396649/500000)), ((61861/100000),(396649/500000)), ((625751/1000000),(79379/100000)), ((13037/62500),(65607/200000)), ((101649/500000),(360591/1000000)), ((251583/500000),(712623/1000000)), ((490261/1000000),(142757/200000)), ((450137/500000),1), ((350833/1000000),(111079/200000)), ((171151/500000),(253717/500000)), ((449519/500000),1)]

def box0 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(50863/100000)), ((1832/3125),(822323/1000000)), ((547023/1000000),(33827/40000)), ((88893/200000),(33827/40000)), ((550073/1000000),(13608/15625)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((197971/500000),(220/251)), ((21937/62500),(192253/250000)), ((389141/500000),1), ((20141/62500),(31657/55000)), ((14167/62500),(31657/55000)), ((725151/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129111/1000000)⟩, ⟨1,11,true,(20141/62500)⟩, ⟨2,2,true,(1832/3125)⟩, ⟨3,3,true,(232059/500000)⟩, ⟨4,1,false,(50863/100000)⟩, ⟨5,12,true,(14167/62500)⟩, ⟨6,2,false,(822323/1000000)⟩, ⟨6,3,true,(547023/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(50863/100000)), ((1832/3125),(822323/1000000)), ((547023/1000000),(33827/40000)), ((88893/200000),(33827/40000)), ((550073/1000000),(849759/1000000)), ((86137/500000),(547539/1000000)), ((156237/1000000),(415363/1000000)), ((197971/500000),(812057/1000000)), ((21937/62500),(377571/500000)), ((21347/25000),1), ((20141/62500),(31657/55000)), ((14167/62500),(544047/1000000)), ((780641/1000000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(21347/25000)⟩, ⟨7,12,false,(544047/1000000)⟩, ⟨8,5,false,(849759/1000000)⟩, ⟨8,13,true,(780641/1000000)⟩, ⟨9,6,false,(547539/1000000)⟩, ⟨10,8,false,(812057/1000000)⟩, ⟨11,9,false,(377571/500000)⟩, ⟨12,7,true,(156237/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((133437/1000000),(415363/1000000)), ((62683/500000),(50863/100000)), ((1832/3125),(822323/1000000)), ((547023/1000000),(33827/40000)), ((88893/200000),(822323/1000000)), ((550073/1000000),(849759/1000000)), ((174307/1000000),(86031/200000)), ((156237/1000000),(41009/100000)), ((206823/500000),(373479/500000)), ((4159/10000),(377571/500000)), ((21347/25000),1), ((20141/62500),(31657/55000)), ((14167/62500),(544047/1000000)), ((780641/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(41009/100000)⟩, ⟨14,6,true,(174307/1000000)⟩, ⟨15,6,false,(86031/200000)⟩, ⟨16,8,false,(373479/500000)⟩, ⟨17,9,true,(4159/10000)⟩, ⟨18,8,true,(206823/500000)⟩, ⟨19,4,false,(822323/1000000)⟩, ⟨20,0,true,(133437/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((133437/1000000),(41009/100000)), ((65453/500000),(86031/200000)), ((1832/3125),(822323/1000000)), ((547023/1000000),(822323/1000000)), ((547023/1000000),(822323/1000000)), ((70907/125000),(843869/1000000)), ((174307/1000000),(86031/200000)), ((156237/1000000),(41009/100000)), ((206823/500000),(373479/500000)), ((4159/10000),(377571/500000)), ((21347/25000),1), ((20141/62500),(31657/55000)), ((14167/62500),(544047/1000000)), ((780641/1000000),1)]
def cutGroup3 : List Cut := [⟨21,3,false,(843869/1000000)⟩, ⟨22,5,false,(843869/1000000)⟩, ⟨23,1,true,(65453/500000)⟩, ⟨24,1,false,(86031/200000)⟩, ⟨25,0,false,(41009/100000)⟩, ⟨26,3,false,(822323/1000000)⟩, ⟨26,4,true,(547023/1000000)⟩, ⟨27,5,true,(70907/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((67253/500000),(41009/100000)), ((34731/250000),(86031/200000)), ((604793/1000000),(822323/1000000)), ((547023/1000000),(822323/1000000)), ((547023/1000000),(822323/1000000)), ((597133/1000000),(843869/1000000)), ((174307/1000000),(86031/200000)), ((156237/1000000),(41009/100000)), ((226109/500000),(373479/500000)), ((437627/1000000),(377571/500000)), ((21347/25000),1), ((167127/500000),(31657/55000)), ((150919/500000),(544047/1000000)), ((780641/1000000),1)]
def cutGroup4 : List Cut := [⟨28,9,true,(437627/1000000)⟩, ⟨29,8,true,(226109/500000)⟩, ⟨0,0,true,(67253/500000)⟩, ⟨30,1,true,(34731/250000)⟩, ⟨1,11,true,(167127/500000)⟩, ⟨2,2,true,(604793/1000000)⟩, ⟨31,5,true,(597133/1000000)⟩, ⟨5,12,true,(150919/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((67253/500000),(41009/100000)), ((34731/250000),(86031/200000)), ((604793/1000000),(404727/500000)), ((569573/1000000),(822323/1000000)), ((547023/1000000),(822323/1000000)), ((597133/1000000),(821321/1000000)), ((174307/1000000),(86031/200000)), ((177919/1000000),(41009/100000)), ((226109/500000),(373479/500000)), ((437627/1000000),(72907/100000)), ((878529/1000000),1), ((167127/500000),(31657/55000)), ((150919/500000),(104139/200000)), ((858101/1000000),1)]
def cutGroup5 : List Cut := [⟨6,2,false,(404727/500000)⟩, ⟨6,3,true,(569573/1000000)⟩, ⟨6,10,true,(878529/1000000)⟩, ⟨7,12,false,(104139/200000)⟩, ⟨8,5,false,(821321/1000000)⟩, ⟨8,13,true,(858101/1000000)⟩, ⟨11,9,false,(72907/100000)⟩, ⟨12,7,true,(177919/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((17337/125000),(41009/100000)), ((34731/250000),(86031/200000)), ((604793/1000000),(404727/500000)), ((569573/1000000),(821321/1000000)), ((547023/1000000),(404727/500000)), ((597133/1000000),(821321/1000000)), ((2331/12500),(37231/100000)), ((177919/1000000),(194139/500000)), ((455771/1000000),(725837/1000000)), ((437627/1000000),(72907/100000)), ((878529/1000000),1), ((167127/500000),(31657/55000)), ((150919/500000),(104139/200000)), ((858101/1000000),1)]
def cutGroup6 : List Cut := [⟨13,7,false,(194139/500000)⟩, ⟨14,6,true,(2331/12500)⟩, ⟨15,6,false,(37231/100000)⟩, ⟨16,8,false,(725837/1000000)⟩, ⟨32,8,true,(455771/1000000)⟩, ⟨33,3,false,(821321/1000000)⟩, ⟨19,4,false,(404727/500000)⟩, ⟨20,0,true,(17337/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((17337/125000),(194139/500000)), ((34731/250000),(37231/100000)), ((604793/1000000),(404531/500000)), ((569573/1000000),(404531/500000)), ((569573/1000000),(404531/500000)), ((597133/1000000),(16333/20000)), ((2331/12500),(37231/100000)), ((177919/1000000),(194139/500000)), ((455771/1000000),(725837/1000000)), ((437627/1000000),(72907/100000)), ((878529/1000000),1), ((167127/500000),(31657/55000)), ((150919/500000),(104139/200000)), ((858101/1000000),1)]
def cutGroup7 : List Cut := [⟨34,2,false,(404531/500000)⟩, ⟨35,4,false,(404531/500000)⟩, ⟨21,3,false,(16333/20000)⟩, ⟨22,5,false,(16333/20000)⟩, ⟨24,1,false,(37231/100000)⟩, ⟨25,0,false,(194139/500000)⟩, ⟨26,3,false,(404531/500000)⟩, ⟨26,4,true,(569573/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((162543/1000000),(194139/500000)), ((168191/1000000),(37231/100000)), ((310483/500000),(404531/500000)), ((569573/1000000),(404531/500000)), ((569573/1000000),(404531/500000)), ((597133/1000000),(16333/20000)), ((2331/12500),(37231/100000)), ((177919/1000000),(194139/500000)), ((231981/500000),(725837/1000000)), ((464131/1000000),(72907/100000)), ((878529/1000000),1), ((350833/1000000),(31657/55000)), ((150919/500000),(104139/200000)), ((858101/1000000),1)]
def cutGroup8 : List Cut := [⟨28,9,true,(464131/1000000)⟩, ⟨29,8,true,(231981/500000)⟩, ⟨0,0,true,(138777/1000000)⟩, ⟨36,0,true,(162543/1000000)⟩, ⟨37,1,true,(78019/500000)⟩, ⟨30,1,true,(168191/1000000)⟩, ⟨1,11,true,(350833/1000000)⟩, ⟨2,2,true,(310483/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((162543/1000000),(194139/500000)), ((168191/1000000),(37231/100000)), ((310483/500000),(159409/200000)), ((596193/1000000),(404531/500000)), ((61861/100000),(404531/500000)), ((625751/1000000),(16333/20000)), ((2331/12500),(37231/100000)), ((177919/1000000),(194139/500000)), ((231981/500000),(725837/1000000)), ((464131/1000000),(72907/100000)), ((450137/500000),1), ((350833/1000000),(281851/500000)), ((171151/500000),(253717/500000)), ((858101/1000000),1)]
def cutGroup9 : List Cut := [⟨31,5,true,(625751/1000000)⟩, ⟨5,12,true,(171151/500000)⟩, ⟨6,2,false,(159409/200000)⟩, ⟨6,3,true,(596193/1000000)⟩, ⟨6,10,true,(450137/500000)⟩, ⟨6,11,false,(281851/500000)⟩, ⟨7,4,true,(61861/100000)⟩, ⟨7,12,false,(253717/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((162543/1000000),(194139/500000)), ((9059/50000),(37231/100000)), ((310483/500000),(159409/200000)), ((596193/1000000),(404531/500000)), ((61861/100000),(404531/500000)), ((625751/1000000),(160151/200000)), ((13037/62500),(65607/200000)), ((101649/500000),(360591/1000000)), ((231981/500000),(725837/1000000)), ((464131/1000000),(142757/200000)), ((450137/500000),1), ((350833/1000000),(281851/500000)), ((171151/500000),(253717/500000)), ((449519/500000),1)]
def cutGroup10 : List Cut := [⟨8,5,false,(160151/200000)⟩, ⟨8,13,true,(449519/500000)⟩, ⟨11,9,false,(142757/200000)⟩, ⟨12,7,true,(101649/500000)⟩, ⟨13,7,false,(360591/1000000)⟩, ⟨14,6,true,(13037/62500)⟩, ⟨15,1,true,(9059/50000)⟩, ⟨15,6,false,(65607/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((162543/1000000),(194139/500000)), ((9059/50000),(37231/100000)), ((310483/500000),(396649/500000)), ((596193/1000000),(160151/200000)), ((61861/100000),(396649/500000)), ((625751/1000000),(160151/200000)), ((13037/62500),(65607/200000)), ((101649/500000),(360591/1000000)), ((251583/500000),(712623/1000000)), ((23687/50000),(142757/200000)), ((450137/500000),1), ((350833/1000000),(111079/200000)), ((171151/500000),(253717/500000)), ((449519/500000),1)]
def cutGroup11 : List Cut := [⟨16,8,false,(712623/1000000)⟩, ⟨32,8,true,(251583/500000)⟩, ⟨38,9,true,(23687/50000)⟩, ⟨33,3,false,(160151/200000)⟩, ⟨19,4,false,(159409/200000)⟩, ⟨34,2,false,(396649/500000)⟩, ⟨34,11,false,(111079/200000)⟩, ⟨35,4,false,(396649/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨21,3,false,(79379/100000)⟩, ⟨22,5,false,(79379/100000)⟩, ⟨24,1,false,(65607/200000)⟩, ⟨25,0,false,(360591/1000000)⟩, ⟨26,3,false,(396649/500000)⟩, ⟨28,9,true,(490261/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  exact coordinate_bounds p hbox hs hstate89


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,8,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-130978896163/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3320667263/62500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((690102541/31250000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-45430155071/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((2896317793/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-67602791379/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-64627839287/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-57382958549/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-29397108763/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-73020361901/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-81436184977/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-25546394147/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-142095167631/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-9690664349/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-275259673299/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19586324589/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-14853392771/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-273172730037/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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
  have hf20 : SFact.Holds W (Bracket.fact (9,8,7) false) := by
    apply Bracket.fact_intro (9,8,7) false
    change sarea (W 9) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (9,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (9,8,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,8,7) true hp,ht20⟩
    have hl := p.domain.quad_checked (q := (4,5,9,8)) (ps := [7]) hts (by decide +kernel)
    have hu := Polynomial.le_of_corners [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), (1,[]), (1,[11, 12]), (-1,[11]), (-1,[10, 13]), (1,[3, 10])]
      (by decide +kernel) Stage0.terminalBox.lower Stage0.terminalBox.upper (coords a h b c e f X)
      (207822097663/500000000000) (fun i _ => hbox i) (by decide +kernel)
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (9,8,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨146, false, (9224833949/15625000000)⟩, ⟨139, false, (76802289517/125000000000)⟩, ⟨358, false, (19017125531/50000000000)⟩, ⟨135, false, (396649/500000)⟩, ⟨349, false, (37506099617/62500000000)⟩, ⟨345, false, (47612876261/125000000000)⟩, ⟨129, false, (47044013221/100000000000)⟩, ⟨128, false, (7505975939/10000000000)⟩, ⟨125, false, (69735611677/100000000000)⟩, ⟨124, false, (9921260743/12500000000)⟩, ⟨245, false, (55802729601/100000000000)⟩, ⟨235, false, (306059/500000)⟩, ⟨16, false, (41414221929/200000000000)⟩, ⟨58, false, (7209789231/10000000000)⟩, ⟨45, false, (1138393547/2000000000)⟩, ⟨38, false, (64391077949/125000000000)⟩, ⟨35, false, (396649/500000)⟩, ⟨34, false, (351928298843/500000000000)⟩, ⟨29, false, (392724664809/1000000000000)⟩, ⟨28, false, (21224676507/50000000000)⟩, ⟨27, false, (372825433983/1000000000000)⟩, ⟨26, false, (23657293737/200000000000)⟩, ⟨25, false, (495804650433/1000000000000)⟩, ⟨24, false, (100506808149/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (33311903249/100000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (5162858903/25000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (73020361901/250000000000)⟩, ⟨135, true, (15477395769/25000000000)⟩, ⟨349, true, (89065767107/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (50340053163/200000000000)⟩, ⟨134, true, (150575674429/250000000000)⟩, ⟨345, true, (103351/500000)⟩, ⟨289, true, (414827298477/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (118291157411/250000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (62766851223/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (45490225993/100000000000)⟩, ⟨249, true, (57725650221/125000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (151436396313/500000000000)⟩, ⟨239, true, (131678050189/500000000000)⟩, ⟨237, true, (143612644991/1000000000000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (174643411683/1000000000000)⟩, ⟨89, true, (192949830771/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (2983958173/12500000000)⟩, ⟨17, true, (1667743707/12500000000)⟩, ⟨58, true, (210552837237/500000000000)⟩, ⟨15, true, (410076569/2500000000)⟩, ⟨49, true, (159438378081/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (114447075071/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (9224833949/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((9224833949/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (76802289517/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((76802289517/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (19017125531/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((19017125531/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (396649/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((396649/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (37506099617/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((37506099617/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (47612876261/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((47612876261/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (47044013221/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((47044013221/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (7505975939/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((7505975939/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (69735611677/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((69735611677/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (9921260743/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((9921260743/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (55802729601/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((55802729601/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (306059/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((306059/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (41414221929/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((41414221929/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (7209789231/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((7209789231/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (1138393547/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1138393547/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (64391077949/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((64391077949/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (396649/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((396649/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (351928298843/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((351928298843/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (392724664809/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((392724664809/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (21224676507/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((21224676507/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (372825433983/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((372825433983/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (23657293737/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((23657293737/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (495804650433/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((495804650433/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (100506808149/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((100506808149/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (33311903249/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-33311903249/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (5162858903/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-5162858903/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (73020361901/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-73020361901/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (15477395769/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-15477395769/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (89065767107/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-89065767107/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (50340053163/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-50340053163/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (150575674429/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-150575674429/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (103351/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-103351/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (414827298477/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-414827298477/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (118291157411/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-118291157411/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (62766851223/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-62766851223/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (45490225993/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-45490225993/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (57725650221/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-57725650221/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (151436396313/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-151436396313/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (131678050189/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-131678050189/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,7) true (143612644991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-143612644991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (174643411683/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-174643411683/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (192949830771/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-192949830771/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (2983958173/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-2983958173/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,7) false (1667743707/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-1667743707/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (210552837237/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-210552837237/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,1) true (410076569/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-410076569/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (159438378081/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-159438378081/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (114447075071/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-114447075071/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,6,7⟩
def clause : Clause := [[(-1,[23, 67]), (1,[26, 37]), (-1,[27, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,6,8,9⟩
def clause : Clause := [[(-1,[26, 89]), (1,[28, 69]), (-1,[29, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(1,[35, 569]), (-1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(-1,[26, 468]), (1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,0,2,5,9⟩
def clause : Clause := [[(-1,[26, 569]), (-1,[56, 269]), (1,[69, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(-1,[246, 38]), (-1,[468, 23]), (1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(-1,[236, 59]), (1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(1,[125, 69]), (-1,[159, 26]), (-1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 6 3 1 8 9
def clause : Clause := [[(1,[138, 69]), (-1,[189, 36]), (-1,[389, 16]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 9 2 3 5 7
def clause : Clause := [[(1,[235, 79]), (-1,[357, 29]), (-1,[257, 39]), (-1,[237, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 5 0 6 7 9
def clause : Clause := [[(-1,[67, 259]), (1,[679, 25]), (-1,[79, 256]), (-1,[69, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 2 6 3 1 8 9
def clause : Clause := [[(-1,[138, 269]), (-1,[189, 236]), (-1,[389, 126]), (1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 5 6 7 8 9
def clause : Clause := [[(-1,[678, 459]), (-1,[789, 456]), (1,[689, 457]), (-1,[679, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(-1,[24]), (-1,[47]), (1,[27]), (1,[247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(-1,[25]), (1,[57]), (1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(1,[268]), (-1,[289]), (-1,[269]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(1,[368]), (-1,[389]), (-1,[369]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportQuad (9,2,0,1) [6] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (2,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.supportPent (1,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,2,0,1) [6] false 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 77, 63], ⟨268, false, (119247/500000)⟩⟩, ⟨.polynomial 1, [19, 78, 48], ⟨69, false, (8269/40000)⟩⟩, ⟨.polynomial 2, [17, 74, 65], ⟨368, false, (329129/1000000)⟩⟩, ⟨.polynomial 3, [73, 69, 32], ⟨14, true, (319419/1000000)⟩⟩, ⟨.polynomial 4, [63, 56, 42], ⟨235, true, (82403/250000)⟩⟩, ⟨.polynomial 5, [85, 69, 81, 77, 26], ⟨37, true, (73119/250000)⟩⟩, ⟨.polynomial 6, [83, 68, 81, 69, 4], ⟨28, true, (3739/12500)⟩⟩, ⟨.polynomial 7, [81, 70, 79, 74, 22], ⟨56, true, (100659/500000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (100659/500000)⟩, ⟨28, true, (3739/12500)⟩, ⟨37, true, (73119/250000)⟩, ⟨235, true, (82403/250000)⟩, ⟨14, true, (319419/1000000)⟩, ⟨368, false, (329129/1000000)⟩, ⟨69, false, (8269/40000)⟩, ⟨268, false, (119247/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 71, 80, 73, 23], ⟨16, true, (93467/1000000)⟩⟩, ⟨.polynomial 9, [81, 71, 80, 72, 7], ⟨38, true, (11861/31250)⟩⟩, ⟨.polynomial 9, [82, 72, 81, 73, 25], ⟨69, true, (152317/1000000)⟩⟩, ⟨.polynomial 10, [89, 66, 4, 67, 18], ⟨24, true, (36011/125000)⟩⟩, ⟨.polynomial 11, [72, 59, 70, 62, 18], ⟨236, true, (6701/62500)⟩⟩, ⟨.polynomial 12, [69, 60, 67, 63, 19], ⟨246, true, (228487/1000000)⟩⟩, ⟨.polynomial 13, [64, 60, 63, 61, 13], ⟨129, true, (346269/1000000)⟩⟩, ⟨.polynomial 13, [65, 61, 64, 62, 21], ⟨268, true, (21943/125000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (21943/125000)⟩, ⟨129, true, (346269/1000000)⟩, ⟨246, true, (228487/1000000)⟩, ⟨236, true, (6701/62500)⟩, ⟨24, true, (36011/125000)⟩, ⟨69, true, (152317/1000000)⟩, ⟨38, true, (11861/31250)⟩, ⟨16, true, (93467/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [90, 58, 6, 61, 33], ⟨358, true, (5079/25000)⟩⟩, ⟨.polynomial 15, [78, 48, 74, 59, 22], ⟨248, true, (29147/250000)⟩⟩, ⟨.polynomial 16, [74, 46, 4, 47, 18], ⟨247, true, (145313/1000000)⟩⟩, ⟨.polynomial 17, [62, 50, 61, 51, 24], ⟨468, true, (129573/1000000)⟩⟩, ⟨.polynomial 18, [62, 50, 61, 51, 25], ⟨489, true, (10969/100000)⟩⟩, ⟨.polynomial 19, [100, 59, 95, 73, 32], ⟨57, true, (147829/1000000)⟩⟩, ⟨.polynomial 20, [96, 47, 90, 59, 25], ⟨59, true, (17381/125000)⟩⟩, ⟨.polynomial 21, [15, 60, 0, 62, 39], ⟨569, true, (60999/500000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (60999/500000)⟩, ⟨59, true, (17381/125000)⟩, ⟨57, true, (147829/1000000)⟩, ⟨489, true, (10969/100000)⟩, ⟨468, true, (129573/1000000)⟩, ⟨247, true, (145313/1000000)⟩, ⟨248, true, (29147/250000)⟩, ⟨358, true, (5079/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [19, 49, 77, 61, 27], ⟨259, true, (49657/250000)⟩⟩, ⟨.polynomial 23, [85, 50, 10, 65, 33], ⟨139, true, (43077/125000)⟩⟩, ⟨.polynomial 24, [82, 51, 11, 59, 34], ⟨149, true, (24387/125000)⟩⟩, ⟨.polynomial 25, [76, 52, 12, 53, 35], ⟨189, true, (22851/100000)⟩⟩, ⟨.polynomial 26, [105, 8, 91, 14, 27], ⟨46, true, (17453/125000)⟩⟩, ⟨.polynomial 27, [106, 5, 21, 76, 27], ⟨256, true, (145451/1000000)⟩⟩, ⟨.polynomial 28, [28, 29, 93, 77, 107], ⟨689, false, (437137/1000000)⟩⟩, ⟨.polynomial 29, [21, 62, 98, 73, 33], ⟨48, true, (195773/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (195773/1000000)⟩, ⟨689, false, (437137/1000000)⟩, ⟨256, true, (145451/1000000)⟩, ⟨46, true, (17453/125000)⟩, ⟨189, true, (22851/100000)⟩, ⟨149, true, (24387/125000)⟩, ⟨139, true, (43077/125000)⟩, ⟨259, true, (49657/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [18, 22, 12, 112, 14, 104, 31], ⟨34, true, (14363/31250)⟩⟩, ⟨.polynomial 31, [28, 103, 71, 21, 85, 0, 47], ⟨237, true, (8801/50000)⟩⟩, ⟨.polynomial 32, [84, 103, 81, 30, 19, 5, 57], ⟨169, true, (214331/1000000)⟩⟩, ⟨.polynomial 33, [22, 12, 82, 109, 93, 27, 57], ⟨369, true, (133589/500000)⟩⟩, ⟨.polynomial 34, [61, 113, 21, 28, 11, 27, 34], ⟨125, true, (58607/125000)⟩⟩, ⟨.polynomial 35, [9, 109, 71, 28, 11, 100, 35], ⟨138, true, (191989/500000)⟩⟩, ⟨.polynomial 36, [69, 32, 21, 108, 80, 16, 43], ⟨78, true, (78553/500000)⟩⟩, ⟨.polynomial 37, [2, 102, 89, 106, 9, 104, 58], ⟨156, true, (69193/250000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (69193/250000)⟩, ⟨78, true, (78553/500000)⟩, ⟨138, true, (191989/500000)⟩, ⟨125, true, (58607/125000)⟩, ⟨369, true, (133589/500000)⟩, ⟨169, true, (214331/1000000)⟩, ⟨237, true, (8801/50000)⟩, ⟨34, true, (14363/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨156, true, (69193/250000)⟩, ⟨78, true, (78553/500000)⟩, ⟨138, true, (191989/500000)⟩, ⟨125, true, (58607/125000)⟩, ⟨369, true, (133589/500000)⟩, ⟨169, true, (214331/1000000)⟩, ⟨237, true, (8801/50000)⟩, ⟨48, true, (195773/1000000)⟩, ⟨689, false, (437137/1000000)⟩, ⟨256, true, (145451/1000000)⟩, ⟨46, true, (17453/125000)⟩, ⟨189, true, (22851/100000)⟩, ⟨149, true, (24387/125000)⟩, ⟨259, true, (49657/250000)⟩, ⟨59, true, (17381/125000)⟩, ⟨489, true, (10969/100000)⟩, ⟨468, true, (129573/1000000)⟩, ⟨247, true, (145313/1000000)⟩, ⟨248, true, (29147/250000)⟩, ⟨358, true, (5079/25000)⟩, ⟨268, true, (21943/125000)⟩, ⟨129, true, (346269/1000000)⟩, ⟨246, true, (228487/1000000)⟩, ⟨236, true, (6701/62500)⟩, ⟨69, true, (152317/1000000)⟩, ⟨38, true, (11861/31250)⟩, ⟨16, true, (93467/1000000)⟩, ⟨56, true, (100659/500000)⟩, ⟨235, true, (82403/250000)⟩, ⟨14, true, (319419/1000000)⟩, ⟨368, false, (329129/1000000)⟩, ⟨268, false, (119247/500000)⟩, ⟨139, false, (76802289517/125000000000)⟩, ⟨135, false, (396649/500000)⟩, ⟨349, false, (37506099617/62500000000)⟩, ⟨129, false, (47044013221/100000000000)⟩, ⟨125, false, (69735611677/100000000000)⟩, ⟨124, false, (9921260743/12500000000)⟩, ⟨245, false, (55802729601/100000000000)⟩, ⟨235, false, (306059/500000)⟩, ⟨16, false, (41414221929/200000000000)⟩, ⟨58, false, (7209789231/10000000000)⟩, ⟨45, false, (1138393547/2000000000)⟩, ⟨35, false, (396649/500000)⟩, ⟨29, false, (392724664809/1000000000000)⟩, ⟨28, false, (21224676507/50000000000)⟩, ⟨27, false, (372825433983/1000000000000)⟩, ⟨25, false, (495804650433/1000000000000)⟩, ⟨24, false, (100506808149/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (33311903249/100000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (15477395769/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (150575674429/250000000000)⟩, ⟨289, true, (414827298477/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (62766851223/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (57725650221/125000000000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (131678050189/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (114447075071/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 36, 37, 39, 41, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 82, 84, 86, 87, 88, 90, 91, 92, 94, 96, 98, 103, 104, 110, 111, 112, 114, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [61, 80, 70, 77, 6, 14, 39], ⟨79, true, (6077/40000)⟩⟩, ⟨.polynomial 39, [76, 19, 2, 23, 75, 18, 49], ⟨678, true, (119899/1000000)⟩⟩, ⟨.polynomial 40, [80, 71, 76, 30, 27, 11, 32], ⟨25, true, (349549/1000000)⟩⟩, ⟨.polynomial 41, [32, 73, 56, 0, 79, 6, 41], ⟨17, true, (47407/250000)⟩⟩, ⟨.polynomial 42, [79, 17, 3, 13, 28, 74, 51], ⟨679, true, (110397/1000000)⟩⟩, ⟨.polynomial 43, [68, 87, 12, 28, 30, 27, 36], ⟨34, true, (487901/1000000)⟩⟩, ⟨.polynomial 44, [68, 72, 56, 29, 66, 74, 38], ⟨256, true, (76083/500000)⟩⟩, ⟨.polynomial 45, [9, 73, 18, 30, 64, 75, 38], ⟨139, true, (361253/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (361253/1000000)⟩, ⟨256, true, (76083/500000)⟩, ⟨34, true, (487901/1000000)⟩, ⟨679, true, (110397/1000000)⟩, ⟨17, true, (47407/250000)⟩, ⟨25, true, (349549/1000000)⟩, ⟨678, true, (119899/1000000)⟩, ⟨79, true, (6077/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [68, 89, 22, 14, 85, 78, 51], ⟨279, true, (182643/1000000)⟩⟩, ⟨.polynomial 47, [3, 75, 19, 82, 87, 80, 53], ⟨346, true, (318527/1000000)⟩⟩, ⟨.polynomial 48, [88, 75, 84, 83, 35, 76, 54], ⟨368, true, (250479/1000000)⟩⟩, ⟨.polynomial 48, [89, 76, 85, 84, 36, 77, 41], ⟨29, true, (298877/1000000)⟩⟩, ⟨.polynomial 49, [38, 3, 87, 33, 8, 78, 56], ⟨167, true, (42593/250000)⟩⟩, ⟨.polynomial 50, [11, 67, 62, 69, 8, 68, 21], ⟨457, true, (108351/1000000)⟩⟩, ⟨.polynomial 51, [95, 26, 5, 43, 2, 67, 51], ⟨79, true, (177103/1000000)⟩⟩, ⟨.polynomial 52, [94, 67, 34, 91, 40, 1, 56], ⟨347, true, (86383/500000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (86383/500000)⟩, ⟨79, true, (177103/1000000)⟩, ⟨457, true, (108351/1000000)⟩, ⟨167, true, (42593/250000)⟩, ⟨29, true, (298877/1000000)⟩, ⟨368, true, (250479/1000000)⟩, ⟨346, true, (318527/1000000)⟩, ⟨279, true, (182643/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨347, true, (86383/500000)⟩, ⟨79, true, (177103/1000000)⟩, ⟨457, true, (108351/1000000)⟩, ⟨167, true, (42593/250000)⟩, ⟨368, true, (250479/1000000)⟩, ⟨346, true, (318527/1000000)⟩, ⟨279, true, (182643/1000000)⟩, ⟨139, true, (361253/1000000)⟩, ⟨256, true, (76083/500000)⟩, ⟨17, true, (47407/250000)⟩, ⟨156, true, (69193/250000)⟩, ⟨78, true, (78553/500000)⟩, ⟨369, true, (133589/500000)⟩, ⟨169, true, (214331/1000000)⟩, ⟨237, true, (8801/50000)⟩, ⟨689, false, (437137/1000000)⟩, ⟨46, true, (17453/125000)⟩, ⟨149, true, (24387/125000)⟩, ⟨259, true, (49657/250000)⟩, ⟨489, true, (10969/100000)⟩, ⟨468, true, (129573/1000000)⟩, ⟨248, true, (29147/250000)⟩, ⟨268, true, (21943/125000)⟩, ⟨246, true, (228487/1000000)⟩, ⟨236, true, (6701/62500)⟩, ⟨69, true, (152317/1000000)⟩, ⟨56, true, (100659/500000)⟩, ⟨14, true, (319419/1000000)⟩, ⟨368, false, (329129/1000000)⟩, ⟨268, false, (119247/500000)⟩, ⟨135, false, (396649/500000)⟩, ⟨349, false, (37506099617/62500000000)⟩, ⟨129, false, (47044013221/100000000000)⟩, ⟨125, false, (69735611677/100000000000)⟩, ⟨124, false, (9921260743/12500000000)⟩, ⟨16, false, (41414221929/200000000000)⟩, ⟨45, false, (1138393547/2000000000)⟩, ⟨35, false, (396649/500000)⟩, ⟨29, false, (392724664809/1000000000000)⟩, ⟨28, false, (21224676507/50000000000)⟩, ⟨27, false, (372825433983/1000000000000)⟩, ⟨25, false, (495804650433/1000000000000)⟩, ⟨24, false, (100506808149/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (33311903249/100000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (150575674429/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 16, 17, 20, 21, 22, 24, 26, 28, 29, 31, 32, 34, 36, 38, 39, 40, 43, 45, 46, 47, 49, 50, 51, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 74, 75, 76, 77, 80, 82, 83, 84, 86, 88, 90, 92, 94, 98, 99] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [44, 0, 7, 2, 50, 47, 30], ⟨479, true, (51151/500000)⟩⟩, ⟨.polynomial 54, [58, 59, 28, 23, 63, 21, 43], ⟨168, true, (26399/100000)⟩⟩, ⟨.polynomial 55, [63, 18, 25], ⟨24, true, (461111/1000000)⟩⟩, ⟨.polynomial 56, [0, 43, 62], ⟨247, true, (36257/200000)⟩⟩, ⟨.polynomial 57, [65, 30, 12], ⟨25, true, (111621/250000)⟩⟩, ⟨.polynomial 58, [0, 45, 61], ⟨57, true, (83329/500000)⟩⟩, ⟨.polynomial 59, [67, 64, 28], ⟨28, true, (45193/125000)⟩⟩, ⟨.polynomial 60, [68, 32, 60], ⟨29, true, (338317/1000000)⟩⟩]
def state7 : List Endpoint := [⟨29, true, (338317/1000000)⟩, ⟨28, true, (45193/125000)⟩, ⟨57, true, (83329/500000)⟩, ⟨25, true, (111621/250000)⟩, ⟨247, true, (36257/200000)⟩, ⟨24, true, (461111/1000000)⟩, ⟨168, true, (26399/100000)⟩, ⟨479, true, (51151/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [68, 24, 13], ⟨34, true, (551151/1000000)⟩⟩, ⟨.polynomial 62, [46, 3, 60], ⟨37, false, (13341/25000)⟩⟩, ⟨.polynomial 63, [70, 68, 14], ⟨38, true, (436479/1000000)⟩⟩, ⟨.polynomial 64, [70, 20, 58], ⟨14, true, (93907/250000)⟩⟩, ⟨.polynomial 65, [23, 13, 55], ⟨89, true, (427209/1000000)⟩⟩, ⟨.polynomial 66, [27, 69, 64], ⟨235, true, (18101/50000)⟩⟩, ⟨.polynomial 67, [38, 69, 63], ⟨123, true, (9163/31250)⟩⟩, ⟨.polynomial 68, [49, 38, 70], ⟨146, false, (236107/500000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (236107/500000)⟩, ⟨123, true, (9163/31250)⟩, ⟨235, true, (18101/50000)⟩, ⟨89, true, (427209/1000000)⟩, ⟨14, true, (93907/250000)⟩, ⟨38, true, (436479/1000000)⟩, ⟨37, false, (13341/25000)⟩, ⟨34, true, (551151/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 69, [12, 22, 15], ⟨249, true, (46623/100000)⟩⟩, ⟨.polynomial 70, [25, 72, 27], ⟨125, true, (260969/500000)⟩⟩, ⟨.polynomial 71, [73, 72, 21], ⟨127, true, (89093/250000)⟩⟩, ⟨.polynomial 72, [74, 72, 32], ⟨129, true, (400331/1000000)⟩⟩, ⟨.polynomial 73, [49, 73, 35], ⟨289, false, (582631/1000000)⟩⟩, ⟨.polynomial 74, [49, 33, 36], ⟨389, false, (31193/62500)⟩⟩, ⟨.polynomial 75, [2, 60], ⟨19, true, (108859/1000000)⟩⟩, ⟨.polynomial 76, [16, 63], ⟨278, true, (229781/1000000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (229781/1000000)⟩, ⟨19, true, (108859/1000000)⟩, ⟨389, false, (31193/62500)⟩, ⟨289, false, (582631/1000000)⟩, ⟨129, true, (400331/1000000)⟩, ⟨127, true, (89093/250000)⟩, ⟨125, true, (260969/500000)⟩, ⟨249, true, (46623/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨278, true, (229781/1000000)⟩, ⟨19, true, (108859/1000000)⟩, ⟨389, false, (31193/62500)⟩, ⟨289, false, (582631/1000000)⟩, ⟨129, true, (400331/1000000)⟩, ⟨127, true, (89093/250000)⟩, ⟨125, true, (260969/500000)⟩, ⟨249, true, (46623/100000)⟩, ⟨146, false, (236107/500000)⟩, ⟨123, true, (9163/31250)⟩, ⟨235, true, (18101/50000)⟩, ⟨89, true, (427209/1000000)⟩, ⟨14, true, (93907/250000)⟩, ⟨38, true, (436479/1000000)⟩, ⟨37, false, (13341/25000)⟩, ⟨34, true, (551151/1000000)⟩, ⟨29, true, (338317/1000000)⟩, ⟨28, true, (45193/125000)⟩, ⟨25, true, (111621/250000)⟩, ⟨247, true, (36257/200000)⟩, ⟨168, true, (26399/100000)⟩, ⟨256, true, (76083/500000)⟩, ⟨17, true, (47407/250000)⟩, ⟨46, true, (17453/125000)⟩, ⟨149, true, (24387/125000)⟩, ⟨259, true, (49657/250000)⟩, ⟨489, true, (10969/100000)⟩, ⟨248, true, (29147/250000)⟩, ⟨246, true, (228487/1000000)⟩, ⟨56, true, (100659/500000)⟩, ⟨349, false, (37506099617/62500000000)⟩, ⟨129, false, (47044013221/100000000000)⟩, ⟨125, false, (69735611677/100000000000)⟩, ⟨124, false, (9921260743/12500000000)⟩, ⟨16, false, (41414221929/200000000000)⟩, ⟨45, false, (1138393547/2000000000)⟩, ⟨29, false, (392724664809/1000000000000)⟩, ⟨28, false, (21224676507/50000000000)⟩, ⟨25, false, (495804650433/1000000000000)⟩, ⟨24, false, (100506808149/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (33311903249/100000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (150575674429/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 32, 33, 40, 41, 42, 43, 45, 47, 50, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 79, 81, 82, 83, 85] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 77, [13, 14], ⟨378, true, (208793/1000000)⟩⟩, ⟨.polynomial 78, [13, 36], ⟨15, true, (41657/250000)⟩⟩, ⟨.polynomial 79, [10, 36], ⟨14, false, (74007/125000)⟩⟩, ⟨.polynomial 80, [8, 34], ⟨279, true, (192489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,8, false⟩, [43, 32, 27, 57, 21, 31], ⟨268, true, (185959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [43, 26, 34, 58, 6, 9, 46], ⟨169, true, (3479/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, true⟩, [43, 1, 57, 59, 22, 17], ⟨69, true, (83857/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [44, 2, 58, 60, 46, 34], ⟨246, false, (256797/1000000)⟩⟩]
def state10 : List Endpoint := [⟨246, false, (256797/1000000)⟩, ⟨69, true, (83857/500000)⟩, ⟨169, true, (3479/15625)⟩, ⟨268, true, (185959/1000000)⟩, ⟨279, true, (192489/1000000)⟩, ⟨14, false, (74007/125000)⟩, ⟨15, true, (41657/250000)⟩, ⟨378, true, (208793/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 3, 59, 61, 60, 27, 51], ⟨467, true, (112341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [46, 4, 60, 62, 7, 15, 51], ⟨156, true, (140473/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, false⟩, [46, 58, 3, 63, 28, 35], ⟨256, true, (152767/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [8, 55, 33, 63, 26, 58], ⟨347, true, (2831/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [44, 2, 61, 1, 22, 21], ⟨236, true, (1758/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [44, 7, 61, 62, 63, 20], ⟨246, true, (114681/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 8, 62, 63, 47, 38], ⟨146, false, (110331/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [18, 55, 11, 15, 22, 41], ⟨479, true, (110659/1000000)⟩⟩]
def state11 : List Endpoint := [⟨479, true, (110659/1000000)⟩, ⟨146, false, (110331/250000)⟩, ⟨246, true, (114681/500000)⟩, ⟨236, true, (1758/15625)⟩, ⟨347, true, (2831/15625)⟩, ⟨256, true, (152767/1000000)⟩, ⟨156, true, (140473/500000)⟩, ⟨467, true, (112341/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨479, true, (110659/1000000)⟩, ⟨146, false, (110331/250000)⟩, ⟨246, true, (114681/500000)⟩, ⟨236, true, (1758/15625)⟩, ⟨347, true, (2831/15625)⟩, ⟨467, true, (112341/1000000)⟩, ⟨246, false, (256797/1000000)⟩, ⟨169, true, (3479/15625)⟩, ⟨378, true, (208793/1000000)⟩, ⟨389, false, (31193/62500)⟩, ⟨168, true, (26399/100000)⟩, ⟨349, false, (37506099617/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 7, 8, 10, 15, 18, 36, 46, 56, 60, 61, 62, 64, 65] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [11, 0, 14, 4, 3, 2, 16], ⟨267, true, (11773/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [10, 13, 15, 9, 16, 11, 8], ⟨167, true, (179103/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [3, 0, 7, 15, 8, 19], ⟨267, false, (2841/25000)⟩⟩]
def state12 : List Endpoint := [⟨267, false, (2841/25000)⟩, ⟨167, true, (179103/1000000)⟩, ⟨267, true, (11773/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 2) (u := 0) (low := (11773/100000)) (high := (2841/25000))
    hstate12 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmpp
