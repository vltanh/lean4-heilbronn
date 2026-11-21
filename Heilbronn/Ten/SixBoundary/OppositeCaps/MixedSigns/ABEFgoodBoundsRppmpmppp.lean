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

/-! The scalar contradiction of the AB/EF route BoundsRppmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmpmppp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (0,4,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (2,5,6) true) :: tb18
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

def seeds : List Endpoint := [⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720309/1000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨235, false, (720309/1000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨27, false, (138192953516923/251000000000000)⟩, ⟨26, false, (235669905029/1000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (34346151037/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (412811401053/1375000000000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (297541263141/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,5) true (5416969859/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((5416969859/10000000000))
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
    cap_seed hs (2,5,9) true (720309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((720309/1000000))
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
    cap_seed hs (2,3,9) true (720309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((720309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (1225245609/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((1225245609/1953125000))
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
    cap_seed hs (0,5,1) true (392088757/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((392088757/625000000))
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
    cap_seed hs (0,3,1) true (392088757/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((392088757/625000000))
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
    cap_seed hs (0,2,8) true (5498445916439/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5498445916439/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (138192953516923/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((138192953516923/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (235669905029/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((235669905029/1000000000000))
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
    cap_seed hs (0,2,3) true (299189707167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((299189707167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (34346151037/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-34346151037/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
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
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (1,[346, 25]), (-1,[46, 235]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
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
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (3,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [59, 55, 32], ⟨125, true, (40423/125000)⟩⟩, ⟨.polynomial 1, [87, 75, 84, 77, 26], ⟨18, true, (2104/15625)⟩⟩, ⟨.polynomial 2, [83, 72, 82, 74, 18], ⟨15, true, (111603/1000000)⟩⟩, ⟨.polynomial 3, [69, 64, 67, 65, 7], ⟨234, true, (54257/500000)⟩⟩, ⟨.polynomial 4, [67, 55, 64, 63, 9], ⟨246, true, (201/1600)⟩⟩, ⟨.polynomial 5, [86, 52, 82, 54, 25], ⟨358, true, (34519/250000)⟩⟩, ⟨.polynomial 6, [94, 43, 81, 68, 20], ⟨247, true, (121981/1000000)⟩⟩, ⟨.polynomial 7, [69, 46, 68, 48, 15], ⟨148, true, (112449/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (112449/1000000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨358, true, (34519/250000)⟩, ⟨246, true, (201/1600)⟩, ⟨234, true, (54257/500000)⟩, ⟨15, true, (111603/1000000)⟩, ⟨18, true, (2104/15625)⟩, ⟨125, true, (40423/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 46, 68, 47, 16], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [96, 54, 90, 67, 20], ⟨57, true, (201/1600)⟩⟩, ⟨.polynomial 10, [96, 46, 80, 72, 24], ⟨129, true, (98663/1000000)⟩⟩, ⟨.polynomial 11, [91, 42, 81, 57, 24], ⟨139, true, (21793/200000)⟩⟩, ⟨.polynomial 12, [89, 51, 85, 59, 12], ⟨48, true, (104097/1000000)⟩⟩, ⟨.polynomial 13, [73, 44, 2, 51, 18], ⟨149, true, (102341/1000000)⟩⟩, ⟨.polynomial 14, [81, 89, 59, 102, 72, 96, 29], ⟨237, true, (7207/62500)⟩⟩, ⟨.polynomial 15, [77, 83, 7, 100, 76, 86, 19], ⟨46, true, (100311/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (100311/1000000)⟩, ⟨237, true, (7207/62500)⟩, ⟨149, true, (102341/1000000)⟩, ⟨48, true, (104097/1000000)⟩, ⟨139, true, (21793/200000)⟩, ⟨129, true, (98663/1000000)⟩, ⟨57, true, (201/1600)⟩, ⟨489, true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 94, 10, 91, 63, 6, 19], ⟨78, true, (23293/250000)⟩⟩, ⟨.polynomial 17, [3, 100, 6, 4, 77, 15, 24], ⟨89, true, (76217/500000)⟩⟩, ⟨.polynomial 18, [17, 86, 73, 91, 77, 16, 39], ⟨156, true, (141077/1000000)⟩⟩, ⟨.polynomial 19, [78, 1, 70, 92, 75, 87, 40], ⟨569, true, (136127/1000000)⟩⟩, ⟨.polynomial 20, [75, 3, 73, 18, 74, 88, 41], ⟨167, true, (11787/125000)⟩⟩, ⟨.polynomial 21, [74, 3, 71, 89, 72, 4, 42], ⟨679, true, (24401/250000)⟩⟩, ⟨.polynomial 22, [66, 82, 49, 18, 10, 17, 29], ⟨369, true, (101783/1000000)⟩⟩, ⟨.polynomial 23, [105, 82, 7, 90, 102, 86, 47], ⟨346, true, (123721/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (123721/1000000)⟩, ⟨369, true, (101783/1000000)⟩, ⟨679, true, (24401/250000)⟩, ⟨167, true, (11787/125000)⟩, ⟨569, true, (136127/1000000)⟩, ⟨156, true, (141077/1000000)⟩, ⟨89, true, (76217/500000)⟩, ⟨78, true, (23293/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 81, 92, 91, 101, 83, 48], ⟨368, true, (59007/500000)⟩⟩, ⟨.polynomial 25, [101, 83, 62, 112, 100, 24, 33], ⟨17, true, (23759/200000)⟩⟩, ⟨.polynomial 26, [107, 60, 20, 101, 103, 66, 38], ⟨347, true, (126103/1000000)⟩⟩, ⟨.polynomial 27, [73, 95, 24, 2, 107, 56, 46], ⟨168, true, (157771/1000000)⟩⟩, ⟨.polynomial 28, [113, 12, 23], ⟨24, true, (39867/125000)⟩⟩, ⟨.polynomial 29, [108, 13, 5], ⟨34, true, (39629/125000)⟩⟩, ⟨.polynomial 30, [109, 98, 5], ⟨38, true, (152007/500000)⟩⟩, ⟨.polynomial 31, [106, 5, 68], ⟨14, true, (60959/200000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (60959/200000)⟩, ⟨38, true, (152007/500000)⟩, ⟨34, true, (39629/125000)⟩, ⟨24, true, (39867/125000)⟩, ⟨168, true, (157771/1000000)⟩, ⟨347, true, (126103/1000000)⟩, ⟨17, true, (23759/200000)⟩, ⟨368, true, (59007/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 90, 77], ⟨235, true, (4708/15625)⟩⟩, ⟨.polynomial 33, [26, 91, 73], ⟨245, true, (307981/1000000)⟩⟩, ⟨.polynomial 34, [93, 89, 15], ⟨125, true, (327077/1000000)⟩⟩, ⟨.polynomial 35, [94, 86, 15], ⟨259, true, (322127/1000000)⟩⟩, ⟨.polynomial 36, [91, 88, 8], ⟨128, true, (343771/1000000)⟩⟩, ⟨.polynomial 37, [90, 88, 15], ⟨279, true, (70901/250000)⟩⟩, ⟨.polynomial 38, [75, 73, 17], ⟨146, true, (35037/125000)⟩⟩, ⟨.polynomial 39, [123, 60], ⟨78, true, (71337/500000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (71337/500000)⟩, ⟨146, true, (35037/125000)⟩, ⟨279, true, (70901/250000)⟩, ⟨128, true, (343771/1000000)⟩, ⟨259, true, (322127/1000000)⟩, ⟨125, true, (327077/1000000)⟩, ⟨245, true, (307981/1000000)⟩, ⟨235, true, (4708/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨78, true, (71337/500000)⟩, ⟨146, true, (35037/125000)⟩, ⟨279, true, (70901/250000)⟩, ⟨128, true, (343771/1000000)⟩, ⟨259, true, (322127/1000000)⟩, ⟨125, true, (327077/1000000)⟩, ⟨245, true, (307981/1000000)⟩, ⟨235, true, (4708/15625)⟩, ⟨14, true, (60959/200000)⟩, ⟨38, true, (152007/500000)⟩, ⟨34, true, (39629/125000)⟩, ⟨24, true, (39867/125000)⟩, ⟨347, true, (126103/1000000)⟩, ⟨17, true, (23759/200000)⟩, ⟨369, true, (101783/1000000)⟩, ⟨167, true, (11787/125000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨48, true, (104097/1000000)⟩, ⟨139, true, (21793/200000)⟩, ⟨129, true, (98663/1000000)⟩, ⟨57, true, (201/1600)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨358, true, (34519/250000)⟩, ⟨246, true, (201/1600)⟩, ⟨234, true, (54257/500000)⟩, ⟨15, true, (111603/1000000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720309/1000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨235, false, (720309/1000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨27, false, (138192953516923/251000000000000)⟩, ⟨26, false, (235669905029/1000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 95, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121, 123, 125, 126, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [4, 51], ⟨59, true, (114433/1000000)⟩⟩, ⟨.polynomial 41, [89, 46], ⟨137, true, (53953/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 27, 18, 95, 11, 82, 71], ⟨368, true, (134271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [52, 76, 87, 96, 13, 29, 15], ⟨346, true, (146707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [51, 0, 20, 93, 89, 23, 21], ⟨169, true, (96169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 72, 26, 93, 23, 74, 66], ⟨478, true, (4711/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [51, 72, 92, 95, 24, 75, 29], ⟨468, true, (12191/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [51, 4, 90, 96, 53, 31], ⟨356, false, (536817/1000000)⟩⟩]
def state5 : List Endpoint := [⟨356, false, (536817/1000000)⟩, ⟨468, true, (12191/125000)⟩, ⟨478, true, (4711/50000)⟩, ⟨169, true, (96169/1000000)⟩, ⟨346, true, (146707/1000000)⟩, ⟨368, true, (134271/1000000)⟩, ⟨137, true, (53953/500000)⟩, ⟨59, true, (114433/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 5, 91, 97, 95, 20, 2], ⟨467, true, (49397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [53, 6, 92, 98, 48, 37], ⟨568, false, (315047/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [52, 72, 31, 97, 93, 3, 65], ⟨678, true, (118893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [52, 70, 24, 98, 22, 90], ⟨247, true, (31747/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [53, 71, 25, 99, 106, 46], ⟨127, false, (159629/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [54, 72, 26, 100, 105, 91, 16], ⟨278, true, (36939/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [53, 68, 14, 35, 109, 21, 94], ⟨237, true, (12927/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [53, 82, 90, 0, 20, 83], ⟨157, true, (101109/1000000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (101109/1000000)⟩, ⟨237, true, (12927/100000)⟩, ⟨278, true, (36939/250000)⟩, ⟨127, false, (159629/250000)⟩, ⟨247, true, (31747/250000)⟩, ⟨678, true, (118893/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨467, true, (49397/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [54, 83, 91, 1, 36, 35, 73], ⟨179, true, (5987/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 83, 91, 98, 19, 81, 0], ⟨679, true, (12167/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [54, 32, 90, 99, 112, 108, 103], ⟨16, true, (58507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 20, 93, 44, 23, 79, 76], ⟨569, true, (167011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 78, 22, 8, 114, 28, 105], ⟨17, true, (6467/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [53, 1, 93, 97, 27, 98], ⟨246, true, (129367/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [54, 2, 94, 98, 56, 85, 39], ⟨146, false, (153087/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [10, 38, 96, 97, 49, 93, 35], ⟨346, true, (8119/50000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (8119/50000)⟩, ⟨146, false, (153087/250000)⟩, ⟨246, true, (129367/1000000)⟩, ⟨17, true, (6467/40000)⟩, ⟨569, true, (167011/1000000)⟩, ⟨16, true, (58507/500000)⟩, ⟨679, true, (12167/100000)⟩, ⟨179, true, (5987/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨346, true, (8119/50000)⟩, ⟨146, false, (153087/250000)⟩, ⟨246, true, (129367/1000000)⟩, ⟨17, true, (6467/40000)⟩, ⟨569, true, (167011/1000000)⟩, ⟨16, true, (58507/500000)⟩, ⟨679, true, (12167/100000)⟩, ⟨157, true, (101109/1000000)⟩, ⟨278, true, (36939/250000)⟩, ⟨678, true, (118893/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨467, true, (49397/500000)⟩, ⟨356, false, (536817/1000000)⟩, ⟨169, true, (96169/1000000)⟩, ⟨368, true, (134271/1000000)⟩, ⟨137, true, (53953/500000)⟩, ⟨59, true, (114433/1000000)⟩, ⟨78, true, (71337/500000)⟩, ⟨146, true, (35037/125000)⟩, ⟨235, true, (4708/15625)⟩, ⟨347, true, (126103/1000000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨15, true, (111603/1000000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720309/1000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨26, false, (235669905029/1000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 31, 36, 40, 41, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 52, 58, 20, 60, 18, 13], ⟨167, true, (22991/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 8, 16, 62, 64, 56, 25], ⟨478, true, (47569/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, true⟩, [14, 52, 61, 63, 50, 49, 48], ⟨27, false, (52371/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 2, 14, 56, 75, 5], ⟨247, true, (65807/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [14, 13, 53, 54, 23, 78, 77], ⟨237, true, (66153/500000)⟩⟩, ⟨.polynomial 42, [86, 47], ⟨58, true, (397761/1000000)⟩⟩, ⟨.polynomial 43, [89, 27, 8], ⟨24, true, (161339/500000)⟩⟩, ⟨.polynomial 44, [87, 28, 7], ⟨34, true, (355691/1000000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (355691/1000000)⟩, ⟨24, true, (161339/500000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨237, true, (66153/500000)⟩, ⟨247, true, (65807/500000)⟩, ⟨27, false, (52371/100000)⟩, ⟨478, true, (47569/500000)⟩, ⟨167, true, (22991/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [88, 13, 68], ⟨13, true, (151507/500000)⟩⟩, ⟨.polynomial 46, [89, 85, 23], ⟨38, true, (320271/1000000)⟩⟩, ⟨.polynomial 47, [89, 13, 63], ⟨14, true, (13907/40000)⟩⟩, ⟨.polynomial 48, [6, 80, 72], ⟨235, true, (159153/500000)⟩⟩, ⟨.polynomial 49, [8, 81, 68], ⟨245, true, (158807/500000)⟩⟩, ⟨.polynomial 50, [82, 21, 62], ⟨258, true, (83439/250000)⟩⟩, ⟨.polynomial 51, [84, 80, 18], ⟨259, true, (353011/1000000)⟩⟩, ⟨.polynomial 52, [83, 82, 14], ⟨127, true, (60191/200000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (60191/200000)⟩, ⟨259, true, (353011/1000000)⟩, ⟨258, true, (83439/250000)⟩, ⟨245, true, (158807/500000)⟩, ⟨235, true, (159153/500000)⟩, ⟨14, true, (13907/40000)⟩, ⟨38, true, (320271/1000000)⟩, ⟨13, true, (151507/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [83, 82, 22], ⟨279, true, (30767/100000)⟩⟩, ⟨.polynomial 54, [67, 66, 26], ⟨568, true, (304893/1000000)⟩⟩, ⟨.polynomial 55, [9, 12, 8, 44, 61], ⟨18, true, (184787/1000000)⟩⟩, ⟨.polynomial 2, [100, 97, 10, 35, 60], ⟨15, true, (122367/1000000)⟩⟩, ⟨.polynomial 56, [101, 96, 100, 14, 62], ⟨56, true, (184319/1000000)⟩⟩, ⟨.polynomial 4, [8, 87, 92, 91, 52], ⟨246, true, (13061/100000)⟩⟩, ⟨.polynomial 5, [103, 85, 12, 87, 66], ⟨358, true, (117/800)⟩⟩, ⟨.polynomial 57, [14, 86, 13, 87, 67], ⟨138, true, (225531/1000000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (225531/1000000)⟩, ⟨358, true, (117/800)⟩, ⟨246, true, (13061/100000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨15, true, (122367/1000000)⟩, ⟨18, true, (184787/1000000)⟩, ⟨568, true, (304893/1000000)⟩, ⟨279, true, (30767/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [49, 47, 95, 87, 53], ⟨248, true, (5857/62500)⟩⟩, ⟨.polynomial 8, [0, 79, 96, 80, 59], ⟨489, true, (106169/1000000)⟩⟩, ⟨.polynomial 59, [98, 37, 4, 79, 27], ⟨247, true, (131803/1000000)⟩⟩, ⟨.polynomial 60, [108, 77, 6, 88, 39], ⟨57, true, (76081/500000)⟩⟩, ⟨.polynomial 10, [112, 50, 106, 100, 67], ⟨129, true, (49917/500000)⟩⟩, ⟨.polynomial 11, [20, 80, 107, 91, 67], ⟨139, true, (4501/40000)⟩⟩, ⟨.polynomial 12, [20, 85, 24, 93, 57], ⟨48, true, (129043/1000000)⟩⟩, ⟨.polynomial 13, [102, 82, 2, 85, 62], ⟨149, true, (25623/250000)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (25623/250000)⟩, ⟨48, true, (129043/1000000)⟩, ⟨139, true, (4501/40000)⟩, ⟨129, true, (49917/500000)⟩, ⟨57, true, (76081/500000)⟩, ⟨247, true, (131803/1000000)⟩, ⟨489, true, (106169/1000000)⟩, ⟨248, true, (5857/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [102, 22, 14, 117, 18, 112, 75], ⟨268, true, (105453/1000000)⟩⟩, ⟨.polynomial 14, [21, 112, 94, 26, 102, 25, 73], ⟨237, true, (67167/500000)⟩⟩, ⟨.polynomial 62, [108, 51, 101, 24, 0, 110, 79], ⟨367, true, (889/8000)⟩⟩, ⟨.polynomial 17, [3, 117, 6, 4, 106, 16, 68], ⟨89, true, (195587/1000000)⟩⟩, ⟨.polynomial 19, [106, 0, 102, 30, 21, 112, 81], ⟨569, true, (22009/125000)⟩⟩, ⟨.polynomial 20, [105, 54, 104, 18, 21, 113, 82], ⟨167, true, (58459/500000)⟩⟩, ⟨.polynomial 24, [118, 24, 114, 26, 28, 108, 85], ⟨368, true, (17137/125000)⟩⟩, ⟨.polynomial 63, [7, 113, 10, 39, 110, 99, 72], ⟨369, true, (26011/250000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (26011/250000)⟩, ⟨368, true, (17137/125000)⟩, ⟨167, true, (58459/500000)⟩, ⟨569, true, (22009/125000)⟩, ⟨89, true, (195587/1000000)⟩, ⟨367, true, (889/8000)⟩, ⟨237, true, (67167/500000)⟩, ⟨268, true, (105453/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨369, true, (26011/250000)⟩, ⟨368, true, (17137/125000)⟩, ⟨167, true, (58459/500000)⟩, ⟨569, true, (22009/125000)⟩, ⟨367, true, (889/8000)⟩, ⟨237, true, (67167/500000)⟩, ⟨268, true, (105453/1000000)⟩, ⟨149, true, (25623/250000)⟩, ⟨48, true, (129043/1000000)⟩, ⟨139, true, (4501/40000)⟩, ⟨57, true, (76081/500000)⟩, ⟨247, true, (131803/1000000)⟩, ⟨489, true, (106169/1000000)⟩, ⟨248, true, (5857/62500)⟩, ⟨138, true, (225531/1000000)⟩, ⟨358, true, (117/800)⟩, ⟨246, true, (13061/100000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨15, true, (122367/1000000)⟩, ⟨568, true, (304893/1000000)⟩, ⟨279, true, (30767/100000)⟩, ⟨14, true, (13907/40000)⟩, ⟨38, true, (320271/1000000)⟩, ⟨13, true, (151507/500000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨27, false, (52371/100000)⟩, ⟨478, true, (47569/500000)⟩, ⟨17, true, (6467/40000)⟩, ⟨568, false, (315047/500000)⟩, ⟨467, true, (49397/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720309/1000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 29, 30, 31, 34, 37, 38, 43, 50, 51, 57, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [82, 26, 15, 80, 22, 58, 40], ⟨347, true, (66763/500000)⟩⟩, ⟨.polynomial 27, [64, 78, 19, 2, 24, 20, 47], ⟨168, true, (35847/200000)⟩⟩, ⟨.polynomial 64, [85, 79, 8], ⟨28, true, (291453/1000000)⟩⟩, ⟨.polynomial 65, [49, 13, 65], ⟨37, false, (600513/1000000)⟩⟩, ⟨.polynomial 66, [85, 82, 8], ⟨37, true, (2377/8000)⟩⟩, ⟨.polynomial 30, [86, 82, 6], ⟨38, true, (40387/125000)⟩⟩, ⟨.polynomial 32, [11, 76, 68], ⟨235, true, (160167/500000)⟩⟩, ⟨.polynomial 33, [18, 77, 65], ⟨245, true, (317803/1000000)⟩⟩]
def state13 : List Endpoint := [⟨245, true, (317803/1000000)⟩, ⟨235, true, (160167/500000)⟩, ⟨38, true, (40387/125000)⟩, ⟨37, true, (2377/8000)⟩, ⟨37, false, (600513/1000000)⟩, ⟨28, true, (291453/1000000)⟩, ⟨168, true, (35847/200000)⟩, ⟨347, true, (66763/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [79, 75, 11], ⟨259, true, (45259/125000)⟩⟩, ⟨.polynomial 36, [78, 15, 7], ⟨128, true, (47211/125000)⟩⟩, ⟨.polynomial 67, [72, 14, 62], ⟨356, true, (2377/8000)⟩⟩, ⟨.polynomial 38, [66, 40, 13], ⟨146, true, (38589/125000)⟩⟩, ⟨.polynomial 40, [3, 61], ⟨59, true, (128623/1000000)⟩⟩, ⟨.polynomial 68, [7, 9], ⟨378, true, (66717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [39, 82, 92, 97, 8, 88, 0], ⟨368, true, (1763/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 21, 92, 98, 95, 26, 41], ⟨467, true, (100617/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (100617/1000000)⟩, ⟨368, true, (1763/12500)⟩, ⟨378, true, (66717/500000)⟩, ⟨59, true, (128623/1000000)⟩, ⟨146, true, (38589/125000)⟩, ⟨356, true, (2377/8000)⟩, ⟨128, true, (47211/125000)⟩, ⟨259, true, (45259/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 5, 33, 97, 24, 80, 73], ⟨468, true, (105663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 6, 34, 98, 96, 26, 70], ⟨169, true, (19451/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [64, 80, 28, 13, 68, 67], ⟨27, false, (104441/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 81, 29, 14, 27, 83, 76], ⟨478, true, (96963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 82, 30, 15, 99, 29, 73], ⟨179, true, (96513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [66, 6, 98, 102, 67, 36], ⟨356, false, (535437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [65, 80, 32, 102, 99, 5, 41], ⟨678, true, (124351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [65, 78, 50, 103, 20, 36, 13], ⟨278, true, (154103/1000000)⟩⟩]
def state15 : List Endpoint := [⟨278, true, (154103/1000000)⟩, ⟨678, true, (124351/1000000)⟩, ⟨356, false, (535437/1000000)⟩, ⟨179, true, (96513/1000000)⟩, ⟨478, true, (96963/1000000)⟩, ⟨27, false, (104441/200000)⟩, ⟨169, true, (19451/200000)⟩, ⟨468, true, (105663/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 79, 51, 104, 18, 88, 38], ⟨378, true, (138461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 86, 94, 100, 45, 85, 4], ⟨679, true, (25069/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 26, 93, 101, 110, 49, 105], ⟨16, true, (24023/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 15, 96, 43, 18, 83, 80], ⟨569, true, (7549/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [63, 82, 48, 39, 112, 49, 107], ⟨17, true, (182587/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [63, 1, 96, 100, 21, 101], ⟨246, true, (26127/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [64, 2, 97, 101, 66, 89, 37], ⟨146, false, (612329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 85, 91, 30, 92, 19, 13], ⟨167, true, (118419/1000000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (118419/1000000)⟩, ⟨146, false, (612329/1000000)⟩, ⟨246, true, (26127/200000)⟩, ⟨17, true, (182587/1000000)⟩, ⟨569, true, (7549/40000)⟩, ⟨16, true, (24023/200000)⟩, ⟨679, true, (25069/200000)⟩, ⟨378, true, (138461/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨167, true, (118419/1000000)⟩, ⟨146, false, (612329/1000000)⟩, ⟨246, true, (26127/200000)⟩, ⟨17, true, (182587/1000000)⟩, ⟨569, true, (7549/40000)⟩, ⟨16, true, (24023/200000)⟩, ⟨679, true, (25069/200000)⟩, ⟨378, true, (138461/1000000)⟩, ⟨278, true, (154103/1000000)⟩, ⟨678, true, (124351/1000000)⟩, ⟨356, false, (535437/1000000)⟩, ⟨478, true, (96963/1000000)⟩, ⟨27, false, (104441/200000)⟩, ⟨169, true, (19451/200000)⟩, ⟨467, true, (100617/1000000)⟩, ⟨368, true, (1763/12500)⟩, ⟨59, true, (128623/1000000)⟩, ⟨235, true, (160167/500000)⟩, ⟨367, true, (889/8000)⟩, ⟨149, true, (25623/250000)⟩, ⟨48, true, (129043/1000000)⟩, ⟨139, true, (4501/40000)⟩, ⟨489, true, (106169/1000000)⟩, ⟨248, true, (5857/62500)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 25, 36, 39, 40, 41, 44, 45, 49, 56, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 47, 18, 57, 77, 24], ⟨57, true, (30511/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [11, 48, 19, 58, 22, 49, 14], ⟨179, true, (9713/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 2, 16, 52, 70, 4], ⟨247, true, (133877/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [29, 12, 49, 50, 20, 73, 72], ⟨237, true, (27573/200000)⟩⟩, ⟨.polynomial 45, [80, 9, 60], ⟨13, true, (61223/200000)⟩⟩, ⟨.polynomial 46, [81, 77, 20], ⟨38, true, (1022/3125)⟩⟩, ⟨.polynomial 47, [81, 9, 56], ⟨14, true, (368587/1000000)⟩⟩, ⟨.polynomial 48, [3, 72, 64], ⟨235, true, (64773/200000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (64773/200000)⟩, ⟨14, true, (368587/1000000)⟩, ⟨38, true, (1022/3125)⟩, ⟨13, true, (61223/200000)⟩, ⟨237, true, (27573/200000)⟩, ⟨247, true, (133877/1000000)⟩, ⟨179, true, (9713/100000)⟩, ⟨57, true, (30511/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [5, 73, 61], ⟨245, true, (319877/1000000)⟩⟩, ⟨.polynomial 50, [74, 17, 55], ⟨258, true, (340103/1000000)⟩⟩, ⟨.polynomial 51, [76, 72, 14], ⟨259, true, (14989/40000)⟩⟩, ⟨.polynomial 52, [75, 74, 11], ⟨127, true, (304419/1000000)⟩⟩, ⟨.polynomial 53, [75, 74, 18], ⟨279, true, (62269/200000)⟩⟩, ⟨.polynomial 69, [27, 62, 19], ⟨469, true, (159481/500000)⟩⟩, ⟨.polynomial 54, [61, 60, 23], ⟨568, true, (310351/1000000)⟩⟩, ⟨.polynomial 70, [10, 35, 9, 8, 57], ⟨18, true, (102689/500000)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (102689/500000)⟩, ⟨568, true, (310351/1000000)⟩, ⟨469, true, (159481/500000)⟩, ⟨279, true, (62269/200000)⟩, ⟨127, true, (304419/1000000)⟩, ⟨259, true, (14989/40000)⟩, ⟨258, true, (340103/1000000)⟩, ⟨245, true, (319877/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 2, [93, 90, 11, 32, 55], ⟨15, true, (64081/500000)⟩⟩, ⟨.polynomial 3, [88, 40, 86, 85, 47], ⟨234, true, (6797/62500)⟩⟩, ⟨.polynomial 4, [9, 80, 85, 84, 49], ⟨246, true, (65451/500000)⟩⟩, ⟨.polynomial 5, [96, 78, 13, 80, 61], ⟨358, true, (14759/100000)⟩⟩, ⟨.polynomial 57, [15, 79, 14, 80, 62], ⟨138, true, (229903/1000000)⟩⟩, ⟨.polynomial 58, [3, 43, 88, 80, 50], ⟨248, true, (23439/250000)⟩⟩, ⟨.polynomial 8, [0, 73, 89, 74, 56], ⟨489, true, (4247/40000)⟩⟩, ⟨.polynomial 59, [91, 37, 4, 73, 24], ⟨247, true, (66959/500000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (66959/500000)⟩, ⟨489, true, (4247/40000)⟩, ⟨248, true, (23439/250000)⟩, ⟨138, true, (229903/1000000)⟩, ⟨358, true, (14759/100000)⟩, ⟨246, true, (65451/500000)⟩, ⟨234, true, (6797/62500)⟩, ⟨15, true, (64081/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 10, [103, 43, 98, 92, 61], ⟨129, true, (99853/1000000)⟩⟩, ⟨.polynomial 11, [20, 73, 99, 83, 61], ⟨139, true, (22597/200000)⟩⟩, ⟨.polynomial 12, [20, 78, 51, 85, 54], ⟨48, true, (130259/1000000)⟩⟩, ⟨.polynomial 13, [94, 75, 2, 78, 58], ⟨149, true, (20499/200000)⟩⟩, ⟨.polynomial 61, [94, 22, 13, 108, 18, 104, 69], ⟨268, true, (13437/125000)⟩⟩, ⟨.polynomial 62, [99, 56, 92, 23, 25, 101, 72], ⟨367, true, (113041/1000000)⟩⟩, ⟨.polynomial 20, [94, 57, 93, 14, 18, 102, 73], ⟨167, true, (121393/1000000)⟩⟩, ⟨.polynomial 27, [89, 103, 14, 46, 26, 16, 72], ⟨168, true, (36773/200000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (36773/200000)⟩, ⟨167, true, (121393/1000000)⟩, ⟨367, true, (113041/1000000)⟩, ⟨268, true, (13437/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨48, true, (130259/1000000)⟩, ⟨139, true, (22597/200000)⟩, ⟨129, true, (99853/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 64, [110, 104, 3], ⟨28, true, (36687/125000)⟩⟩, ⟨.polynomial 66, [109, 106, 3], ⟨37, true, (299041/1000000)⟩⟩, ⟨.polynomial 33, [10, 99, 87], ⟨245, true, (159959/500000)⟩⟩, ⟨.polynomial 71, [99, 98, 4], ⟨127, true, (307393/1000000)⟩⟩, ⟨.polynomial 36, [100, 7, 4], ⟨128, true, (384361/1000000)⟩⟩, ⟨.polynomial 67, [94, 7, 84], ⟨356, true, (299041/1000000)⟩⟩, ⟨.polynomial 38, [88, 52, 7], ⟨146, true, (31501/100000)⟩⟩, ⟨.polynomial 40, [28, 83], ⟨59, true, (66559/500000)⟩⟩]
def state21 : List Endpoint := [⟨59, true, (66559/500000)⟩, ⟨146, true, (31501/100000)⟩, ⟨356, true, (299041/1000000)⟩, ⟨128, true, (384361/1000000)⟩, ⟨127, true, (307393/1000000)⟩, ⟨245, true, (159959/500000)⟩, ⟨37, true, (299041/1000000)⟩, ⟨28, true, (36687/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨59, true, (66559/500000)⟩, ⟨146, true, (31501/100000)⟩, ⟨356, true, (299041/1000000)⟩, ⟨128, true, (384361/1000000)⟩, ⟨127, true, (307393/1000000)⟩, ⟨245, true, (159959/500000)⟩, ⟨37, true, (299041/1000000)⟩, ⟨28, true, (36687/125000)⟩, ⟨167, true, (121393/1000000)⟩, ⟨367, true, (113041/1000000)⟩, ⟨268, true, (13437/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨48, true, (130259/1000000)⟩, ⟨139, true, (22597/200000)⟩, ⟨247, true, (66959/500000)⟩, ⟨489, true, (4247/40000)⟩, ⟨248, true, (23439/250000)⟩, ⟨138, true, (229903/1000000)⟩, ⟨358, true, (14759/100000)⟩, ⟨246, true, (65451/500000)⟩, ⟨568, true, (310351/1000000)⟩, ⟨469, true, (159481/500000)⟩, ⟨279, true, (62269/200000)⟩, ⟨259, true, (14989/40000)⟩, ⟨235, true, (64773/200000)⟩, ⟨14, true, (368587/1000000)⟩, ⟨38, true, (1022/3125)⟩, ⟨179, true, (9713/100000)⟩, ⟨57, true, (30511/200000)⟩, ⟨17, true, (182587/1000000)⟩, ⟨378, true, (138461/1000000)⟩, ⟨478, true, (96963/1000000)⟩, ⟨27, false, (104441/200000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 25, 26, 27, 29, 32, 33, 34, 38, 39, 43, 47, 51, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [32, 70, 80, 85, 26, 76, 30], ⟨368, true, (17847/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 11, 80, 86, 83, 15, 32], ⟨467, true, (2027/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 4, 35, 85, 14, 69, 62], ⟨468, true, (4247/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 5, 36, 86, 84, 16, 59], ⟨169, true, (19471/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [53, 69, 32, 10, 57, 56], ⟨27, false, (261019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [54, 70, 33, 11, 17, 72, 65], ⟨478, true, (97097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [54, 5, 85, 89, 55, 24], ⟨356, false, (535211/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [53, 68, 35, 89, 86, 4, 27], ⟨678, true, (15651/125000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (15651/125000)⟩, ⟨356, false, (535211/1000000)⟩, ⟨478, true, (97097/1000000)⟩, ⟨27, false, (261019/500000)⟩, ⟨169, true, (19471/200000)⟩, ⟨468, true, (4247/40000)⟩, ⟨467, true, (2027/20000)⟩, ⟨368, true, (17847/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [53, 66, 37, 90, 15, 24, 11], ⟨278, true, (38807/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [54, 67, 38, 91, 35, 76, 26], ⟨378, true, (139503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 74, 81, 87, 32, 73, 37], ⟨679, true, (125981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 12, 82, 30, 34, 70, 67], ⟨569, true, (195271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 33, 81, 31, 98, 37, 93], ⟨16, true, (122303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 70, 35, 27, 99, 38, 94], ⟨17, true, (191101/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [54, 2, 83, 87, 19, 88], ⟨246, true, (32727/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [55, 3, 84, 88, 57, 77, 26], ⟨146, false, (76541/125000)⟩⟩]
def state23 : List Endpoint := [⟨146, false, (76541/125000)⟩, ⟨246, true, (32727/250000)⟩, ⟨17, true, (191101/1000000)⟩, ⟨16, true, (122303/1000000)⟩, ⟨569, true, (195271/1000000)⟩, ⟨679, true, (125981/1000000)⟩, ⟨378, true, (139503/1000000)⟩, ⟨278, true, (38807/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 71, 25, 81, 100, 49], ⟨57, true, (152619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [10, 72, 26, 82, 30, 73, 13], ⟨179, true, (97229/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 26, 16, 76, 93, 3], ⟨247, true, (539/4000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [54, 11, 73, 74, 43, 96, 95], ⟨237, true, (1111/8000)⟩⟩, ⟨.polynomial 45, [103, 7, 84], ⟨13, true, (308303/1000000)⟩⟩, ⟨.polynomial 46, [104, 100, 20], ⟨38, true, (41097/125000)⟩⟩, ⟨.polynomial 47, [104, 8, 80], ⟨14, true, (377101/1000000)⟩⟩, ⟨.polynomial 48, [3, 95, 88], ⟨235, true, (2599/8000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (2599/8000)⟩, ⟨14, true, (377101/1000000)⟩, ⟨38, true, (41097/125000)⟩, ⟨13, true, (308303/1000000)⟩, ⟨237, true, (1111/8000)⟩, ⟨247, true, (539/4000)⟩, ⟨179, true, (97229/1000000)⟩, ⟨57, true, (152619/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨235, true, (2599/8000)⟩, ⟨14, true, (377101/1000000)⟩, ⟨38, true, (41097/125000)⟩, ⟨13, true, (308303/1000000)⟩, ⟨237, true, (1111/8000)⟩, ⟨247, true, (539/4000)⟩, ⟨179, true, (97229/1000000)⟩, ⟨57, true, (152619/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨17, true, (191101/1000000)⟩, ⟨569, true, (195271/1000000)⟩, ⟨679, true, (125981/1000000)⟩, ⟨378, true, (139503/1000000)⟩, ⟨278, true, (38807/250000)⟩, ⟨678, true, (15651/125000)⟩, ⟨478, true, (97097/1000000)⟩, ⟨27, false, (261019/500000)⟩, ⟨467, true, (2027/20000)⟩, ⟨368, true, (17847/125000)⟩, ⟨59, true, (66559/500000)⟩, ⟨127, true, (307393/1000000)⟩, ⟨48, true, (130259/1000000)⟩, ⟨489, true, (4247/40000)⟩, ⟨248, true, (23439/250000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 28, 36, 39, 40, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [5, 62, 52], ⟨245, true, (1283/4000)⟩⟩, ⟨.polynomial 50, [63, 14, 46], ⟨258, true, (85307/250000)⟩⟩, ⟨.polynomial 51, [65, 61, 12], ⟨259, true, (381271/1000000)⟩⟩, ⟨.polynomial 53, [63, 62, 14], ⟨279, true, (311981/1000000)⟩⟩, ⟨.polynomial 69, [21, 52, 15], ⟨469, true, (320331/1000000)⟩⟩, ⟨.polynomial 54, [51, 50, 19], ⟨568, true, (38901/125000)⟩⟩, ⟨.polynomial 70, [9, 27, 8, 7, 47], ⟨18, true, (42127/200000)⟩⟩, ⟨.polynomial 2, [81, 78, 10, 26, 45], ⟨15, true, (65109/500000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (65109/500000)⟩, ⟨18, true, (42127/200000)⟩, ⟨568, true, (38901/125000)⟩, ⟨469, true, (320331/1000000)⟩, ⟨279, true, (311981/1000000)⟩, ⟨259, true, (381271/1000000)⟩, ⟨258, true, (85307/250000)⟩, ⟨245, true, (1283/4000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [76, 31, 74, 73, 38], ⟨234, true, (108767/1000000)⟩⟩, ⟨.polynomial 4, [8, 68, 73, 72, 40], ⟨246, true, (26203/200000)⟩⟩, ⟨.polynomial 5, [84, 67, 12, 68, 51], ⟨358, true, (73967/500000)⟩⟩, ⟨.polynomial 72, [14, 0, 13, 67, 51], ⟨138, true, (231227/1000000)⟩⟩, ⟨.polynomial 58, [3, 34, 76, 69, 41], ⟨248, true, (93759/1000000)⟩⟩, ⟨.polynomial 59, [78, 30, 3, 62, 21], ⟨247, true, (67383/500000)⟩⟩, ⟨.polynomial 11, [17, 61, 85, 70, 49], ⟨139, true, (113309/1000000)⟩⟩, ⟨.polynomial 12, [17, 66, 40, 72, 43], ⟨48, true, (130571/1000000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (130571/1000000)⟩, ⟨139, true, (113309/1000000)⟩, ⟨247, true, (67383/500000)⟩, ⟨248, true, (93759/1000000)⟩, ⟨138, true, (231227/1000000)⟩, ⟨358, true, (73967/500000)⟩, ⟨246, true, (26203/200000)⟩, ⟨234, true, (108767/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 61, [79, 18, 10, 93, 14, 89, 56], ⟨268, true, (21581/200000)⟩⟩, ⟨.polynomial 62, [84, 44, 77, 19, 21, 86, 59], ⟨367, true, (7097/62500)⟩⟩, ⟨.polynomial 20, [79, 45, 78, 11, 38, 87, 60], ⟨167, true, (4917/40000)⟩⟩, ⟨.polynomial 27, [75, 88, 11, 37, 22, 13, 59], ⟨168, true, (185591/1000000)⟩⟩, ⟨.polynomial 64, [95, 89, 3], ⟨28, true, (58781/200000)⟩⟩, ⟨.polynomial 66, [94, 91, 3], ⟨37, true, (9361/31250)⟩⟩, ⟨.polynomial 33, [8, 84, 74], ⟨245, true, (160383/500000)⟩⟩, ⟨.polynomial 71, [84, 83, 4], ⟨127, true, (12357/40000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (12357/40000)⟩, ⟨245, true, (160383/500000)⟩, ⟨37, true, (9361/31250)⟩, ⟨28, true, (58781/200000)⟩, ⟨168, true, (185591/1000000)⟩, ⟨167, true, (4917/40000)⟩, ⟨367, true, (7097/62500)⟩, ⟨268, true, (21581/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [85, 7, 4], ⟨128, true, (6039/15625)⟩⟩, ⟨.polynomial 67, [80, 7, 71], ⟨356, true, (9361/31250)⟩⟩, ⟨.polynomial 38, [75, 43, 7], ⟨146, true, (12691/40000)⟩⟩, ⟨.polynomial 40, [24, 70], ⟨59, true, (135443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [44, 88, 98, 103, 30, 94, 40], ⟨368, true, (143287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 12, 98, 104, 101, 15, 44], ⟨467, true, (25383/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 4, 54, 103, 14, 87, 81], ⟨468, true, (26577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 5, 55, 104, 102, 16, 78], ⟨169, true, (48713/500000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (48713/500000)⟩, ⟨468, true, (26577/250000)⟩, ⟨467, true, (25383/250000)⟩, ⟨368, true, (143287/1000000)⟩, ⟨59, true, (135443/1000000)⟩, ⟨146, true, (12691/40000)⟩, ⟨356, true, (9361/31250)⟩, ⟨128, true, (6039/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [72, 87, 39, 10, 76, 75], ⟨27, false, (52201/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 88, 40, 11, 17, 90, 84], ⟨478, true, (97131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [73, 5, 103, 107, 74, 23], ⟨356, false, (535153/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [72, 87, 42, 107, 104, 4, 29], ⟨678, true, (62677/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [72, 85, 45, 108, 15, 23, 11], ⟨278, true, (3111/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [73, 86, 46, 109, 39, 94, 25], ⟨378, true, (139887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 92, 99, 105, 34, 91, 44], ⟨679, true, (12609/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 12, 100, 29, 36, 89, 86], ⟨569, true, (124/625)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (124/625)⟩, ⟨679, true, (12609/100000)⟩, ⟨378, true, (139887/1000000)⟩, ⟨278, true, (3111/20000)⟩, ⟨678, true, (62677/500000)⟩, ⟨356, false, (535153/1000000)⟩, ⟨478, true, (97131/1000000)⟩, ⟨27, false, (52201/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨569, true, (124/625)⟩, ⟨679, true, (12609/100000)⟩, ⟨378, true, (139887/1000000)⟩, ⟨278, true, (3111/20000)⟩, ⟨678, true, (62677/500000)⟩, ⟨356, false, (535153/1000000)⟩, ⟨478, true, (97131/1000000)⟩, ⟨27, false, (52201/100000)⟩, ⟨169, true, (48713/500000)⟩, ⟨467, true, (25383/250000)⟩, ⟨368, true, (143287/1000000)⟩, ⟨59, true, (135443/1000000)⟩, ⟨127, true, (12357/40000)⟩, ⟨245, true, (160383/500000)⟩, ⟨167, true, (4917/40000)⟩, ⟨367, true, (7097/62500)⟩, ⟨48, true, (130571/1000000)⟩, ⟨139, true, (113309/1000000)⟩, ⟨247, true, (67383/500000)⟩, ⟨248, true, (93759/1000000)⟩, ⟨246, true, (26203/200000)⟩, ⟨469, true, (320331/1000000)⟩, ⟨279, true, (311981/1000000)⟩, ⟨235, true, (2599/8000)⟩, ⟨14, true, (377101/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 17, 21, 22, 24, 25, 26, 27, 30, 35, 36, 40, 41, 48, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 21, 59, 20, 75, 24, 70], ⟨16, true, (15401/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 49, 23, 19, 76, 25, 71], ⟨17, true, (97169/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [33, 2, 61, 65, 15, 66], ⟨246, true, (131017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 49, 18, 58, 76, 29], ⟨57, true, (38159/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 50, 19, 59, 21, 51, 12], ⟨179, true, (48649/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [30, 19, 14, 54, 70, 2], ⟨247, true, (134973/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [34, 10, 51, 52, 29, 73, 72], ⟨237, true, (13913/100000)⟩⟩, ⟨.polynomial 45, [79, 6, 61], ⟨13, true, (38651/125000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (38651/125000)⟩, ⟨237, true, (13913/100000)⟩, ⟨247, true, (134973/1000000)⟩, ⟨179, true, (48649/500000)⟩, ⟨57, true, (38159/250000)⟩, ⟨246, true, (131017/1000000)⟩, ⟨17, true, (97169/500000)⟩, ⟨16, true, (15401/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [80, 76, 18], ⟨38, true, (329287/1000000)⟩⟩, ⟨.polynomial 47, [80, 7, 58], ⟨14, true, (190169/500000)⟩⟩, ⟨.polynomial 48, [3, 72, 65], ⟨235, true, (32513/100000)⟩⟩, ⟨.polynomial 49, [5, 73, 63], ⟨245, true, (320973/1000000)⟩⟩, ⟨.polynomial 50, [74, 15, 57], ⟨258, true, (6831/20000)⟩⟩, ⟨.polynomial 51, [76, 72, 13], ⟨259, true, (961/2500)⟩⟩, ⟨.polynomial 53, [74, 73, 15], ⟨279, true, (31209/100000)⟩⟩, ⟨.polynomial 69, [24, 63, 16], ⟨469, true, (160311/500000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (160311/500000)⟩, ⟨279, true, (31209/100000)⟩, ⟨259, true, (961/2500)⟩, ⟨258, true, (6831/20000)⟩, ⟨245, true, (320973/1000000)⟩, ⟨235, true, (32513/100000)⟩, ⟨14, true, (190169/500000)⟩, ⟨38, true, (329287/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [62, 61, 20], ⟨568, true, (155677/500000)⟩⟩, ⟨.polynomial 70, [9, 33, 8, 7, 58], ⟨18, true, (8501/40000)⟩⟩, ⟨.polynomial 2, [91, 88, 10, 29, 56], ⟨15, true, (65627/500000)⟩⟩, ⟨.polynomial 4, [7, 78, 83, 82, 50], ⟨246, true, (32761/250000)⟩⟩, ⟨.polynomial 5, [93, 77, 11, 78, 61], ⟨358, true, (29607/200000)⟩⟩, ⟨.polynomial 72, [13, 0, 12, 77, 61], ⟨138, true, (115849/500000)⟩⟩, ⟨.polynomial 59, [87, 31, 2, 71, 47], ⟨247, true, (134977/1000000)⟩⟩, ⟨.polynomial 11, [15, 70, 93, 79, 58], ⟨139, true, (113443/1000000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (113443/1000000)⟩, ⟨247, true, (134977/1000000)⟩, ⟨138, true, (115849/500000)⟩, ⟨358, true, (29607/200000)⟩, ⟨246, true, (32761/250000)⟩, ⟨15, true, (65627/500000)⟩, ⟨18, true, (8501/40000)⟩, ⟨568, true, (155677/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 12, [15, 75, 51, 81, 54], ⟨48, true, (130663/1000000)⟩⟩, ⟨.polynomial 61, [88, 16, 8, 101, 12, 97, 65], ⟨268, true, (27003/250000)⟩⟩, ⟨.polynomial 62, [93, 55, 86, 17, 19, 94, 68], ⟨367, true, (22739/200000)⟩⟩, ⟨.polynomial 20, [88, 56, 87, 9, 39, 95, 69], ⟨167, true, (123561/1000000)⟩⟩, ⟨.polynomial 27, [84, 96, 9, 38, 20, 11, 68], ⟨168, true, (23279/125000)⟩⟩, ⟨.polynomial 64, [103, 97, 3], ⟨28, true, (73503/250000)⟩⟩, ⟨.polynomial 66, [102, 99, 3], ⟨37, true, (59939/200000)⟩⟩, ⟨.polynomial 71, [92, 91, 3], ⟨127, true, (309561/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (309561/1000000)⟩, ⟨37, true, (59939/200000)⟩, ⟨28, true, (73503/250000)⟩, ⟨168, true, (23279/125000)⟩, ⟨167, true, (123561/1000000)⟩, ⟨367, true, (22739/200000)⟩, ⟨268, true, (27003/250000)⟩, ⟨48, true, (130663/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [93, 6, 3], ⟨128, true, (96811/250000)⟩⟩, ⟨.polynomial 67, [88, 6, 79], ⟨356, true, (59939/200000)⟩⟩, ⟨.polynomial 38, [83, 43, 6], ⟨146, true, (318093/1000000)⟩⟩, ⟨.polynomial 40, [21, 78], ⟨59, true, (27311/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [43, 96, 105, 110, 27, 102, 38], ⟨368, true, (143449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 11, 105, 111, 108, 14, 43], ⟨467, true, (50789/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 4, 64, 110, 13, 95, 89], ⟨468, true, (106347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 5, 65, 111, 109, 15, 86], ⟨169, true, (19491/200000)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (19491/200000)⟩, ⟨468, true, (106347/1000000)⟩, ⟨467, true, (50789/500000)⟩, ⟨368, true, (143449/1000000)⟩, ⟨59, true, (27311/200000)⟩, ⟨146, true, (318093/1000000)⟩, ⟨356, true, (59939/200000)⟩, ⟨128, true, (96811/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨169, true, (19491/200000)⟩, ⟨468, true, (106347/1000000)⟩, ⟨467, true, (50789/500000)⟩, ⟨368, true, (143449/1000000)⟩, ⟨59, true, (27311/200000)⟩, ⟨146, true, (318093/1000000)⟩, ⟨128, true, (96811/250000)⟩, ⟨127, true, (309561/1000000)⟩, ⟨37, true, (59939/200000)⟩, ⟨28, true, (73503/250000)⟩, ⟨167, true, (123561/1000000)⟩, ⟨367, true, (22739/200000)⟩, ⟨48, true, (130663/1000000)⟩, ⟨139, true, (113443/1000000)⟩, ⟨247, true, (134977/1000000)⟩, ⟨138, true, (115849/500000)⟩, ⟨358, true, (29607/200000)⟩, ⟨246, true, (32761/250000)⟩, ⟨568, true, (155677/500000)⟩, ⟨469, true, (160311/500000)⟩, ⟨279, true, (31209/100000)⟩, ⟨259, true, (961/2500)⟩, ⟨235, true, (32513/100000)⟩, ⟨14, true, (190169/500000)⟩, ⟨38, true, (329287/1000000)⟩, ⟨179, true, (48649/500000)⟩, ⟨57, true, (38159/250000)⟩, ⟨17, true, (97169/500000)⟩, ⟨248, true, (93759/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 30, 31, 35, 36, 38, 59, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [44, 59, 26, 8, 48, 47], ⟨27, false, (522003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [45, 60, 27, 9, 13, 62, 56], ⟨478, true, (97141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [45, 5, 74, 78, 46, 18], ⟨356, false, (16723/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [44, 59, 29, 78, 75, 4, 21], ⟨678, true, (62691/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [44, 57, 31, 79, 13, 32, 10], ⟨278, true, (155657/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [45, 58, 32, 80, 29, 66, 20], ⟨378, true, (14001/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 64, 71, 77, 26, 63, 31], ⟨679, true, (31529/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [44, 12, 72, 24, 28, 61, 58], ⟨569, true, (199819/1000000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (199819/1000000)⟩, ⟨679, true, (31529/250000)⟩, ⟨378, true, (14001/100000)⟩, ⟨278, true, (155657/1000000)⟩, ⟨678, true, (62691/500000)⟩, ⟨356, false, (16723/31250)⟩, ⟨478, true, (97141/1000000)⟩, ⟨27, false, (522003/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 27, 71, 25, 87, 31, 82], ⟨16, true, (3861/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 61, 29, 23, 88, 32, 83], ⟨17, true, (24441/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 60, 21, 69, 87, 40], ⟨57, true, (477/3125)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [8, 61, 22, 70, 24, 62, 11], ⟨179, true, (48663/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [41, 22, 14, 65, 81, 29], ⟨247, true, (135029/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [45, 9, 62, 63, 35, 84, 83], ⟨237, true, (139191/1000000)⟩⟩, ⟨.polynomial 45, [90, 5, 72], ⟨13, true, (19347/62500)⟩⟩, ⟨.polynomial 46, [91, 87, 18], ⟨38, true, (329449/1000000)⟩⟩]
def state36 : List Endpoint := [⟨38, true, (329449/1000000)⟩, ⟨13, true, (19347/62500)⟩, ⟨237, true, (139191/1000000)⟩, ⟨247, true, (135029/1000000)⟩, ⟨179, true, (48663/500000)⟩, ⟨57, true, (477/3125)⟩, ⟨17, true, (24441/125000)⟩, ⟨16, true, (3861/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [91, 6, 69], ⟨14, true, (47691/125000)⟩⟩, ⟨.polynomial 48, [3, 83, 76], ⟨235, true, (325191/1000000)⟩⟩, ⟨.polynomial 49, [5, 84, 74], ⟨245, true, (321029/1000000)⟩⟩, ⟨.polynomial 50, [85, 14, 68], ⟨258, true, (341657/1000000)⟩⟩, ⟨.polynomial 51, [87, 83, 12], ⟨259, true, (385819/1000000)⟩⟩, ⟨.polynomial 53, [85, 84, 14], ⟨279, true, (78029/250000)⟩⟩, ⟨.polynomial 69, [24, 74, 15], ⟨469, true, (160347/500000)⟩⟩, ⟨.polynomial 54, [73, 72, 19], ⟨568, true, (155691/500000)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (155691/500000)⟩, ⟨469, true, (160347/500000)⟩, ⟨279, true, (78029/250000)⟩, ⟨259, true, (385819/1000000)⟩, ⟨258, true, (341657/1000000)⟩, ⟨245, true, (321029/1000000)⟩, ⟨235, true, (325191/1000000)⟩, ⟨14, true, (47691/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 70, [9, 36, 8, 7, 69], ⟨18, true, (213201/1000000)⟩⟩, ⟨.polynomial 2, [102, 99, 10, 29, 67], ⟨15, true, (16467/125000)⟩⟩, ⟨.polynomial 4, [7, 89, 94, 93, 61], ⟨246, true, (131051/1000000)⟩⟩, ⟨.polynomial 5, [104, 88, 11, 89, 72], ⟨358, true, (148067/1000000)⟩⟩, ⟨.polynomial 72, [13, 0, 12, 88, 72], ⟨138, true, (231857/1000000)⟩⟩, ⟨.polynomial 59, [98, 31, 2, 82, 58], ⟨247, true, (13503/100000)⟩⟩, ⟨.polynomial 11, [15, 81, 104, 90, 69], ⟨139, true, (56747/500000)⟩⟩, ⟨.polynomial 12, [15, 86, 62, 92, 65], ⟨48, true, (32673/250000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (32673/250000)⟩, ⟨139, true, (56747/500000)⟩, ⟨247, true, (13503/100000)⟩, ⟨138, true, (231857/1000000)⟩, ⟨358, true, (148067/1000000)⟩, ⟨246, true, (131051/1000000)⟩, ⟨15, true, (16467/125000)⟩, ⟨18, true, (213201/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨48, true, (32673/250000)⟩, ⟨139, true, (56747/500000)⟩, ⟨247, true, (13503/100000)⟩, ⟨138, true, (231857/1000000)⟩, ⟨358, true, (148067/1000000)⟩, ⟨246, true, (131051/1000000)⟩, ⟨15, true, (16467/125000)⟩, ⟨18, true, (213201/1000000)⟩, ⟨568, true, (155691/500000)⟩, ⟨469, true, (160347/500000)⟩, ⟨279, true, (78029/250000)⟩, ⟨259, true, (385819/1000000)⟩, ⟨258, true, (341657/1000000)⟩, ⟨235, true, (325191/1000000)⟩, ⟨14, true, (47691/125000)⟩, ⟨38, true, (329449/1000000)⟩, ⟨13, true, (19347/62500)⟩, ⟨237, true, (139191/1000000)⟩, ⟨179, true, (48663/500000)⟩, ⟨57, true, (477/3125)⟩, ⟨17, true, (24441/125000)⟩, ⟨378, true, (14001/100000)⟩, ⟨478, true, (97141/1000000)⟩, ⟨27, false, (522003/1000000)⟩, ⟨467, true, (50789/500000)⟩, ⟨368, true, (143449/1000000)⟩, ⟨127, true, (309561/1000000)⟩, ⟨248, true, (93759/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 26, 30, 31, 34, 35, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 61, [66, 15, 8, 79, 12, 75, 43], ⟨268, true, (21609/200000)⟩⟩, ⟨.polynomial 62, [71, 33, 64, 16, 18, 72, 46], ⟨367, true, (14217/125000)⟩⟩, ⟨.polynomial 20, [66, 34, 65, 9, 28, 73, 47], ⟨167, true, (61903/500000)⟩⟩, ⟨.polynomial 27, [62, 74, 9, 28, 19, 11, 46], ⟨168, true, (7459/40000)⟩⟩, ⟨.polynomial 64, [81, 75, 3], ⟨28, true, (58809/200000)⟩⟩, ⟨.polynomial 66, [80, 77, 3], ⟨37, true, (37467/125000)⟩⟩, ⟨.polynomial 71, [70, 69, 3], ⟨127, true, (154903/500000)⟩⟩, ⟨.polynomial 36, [71, 6, 3], ⟨128, true, (1211/3125)⟩⟩]
def state39 : List Endpoint := [⟨128, true, (1211/3125)⟩, ⟨127, true, (154903/500000)⟩, ⟨37, true, (37467/125000)⟩, ⟨28, true, (58809/200000)⟩, ⟨168, true, (7459/40000)⟩, ⟨167, true, (61903/500000)⟩, ⟨367, true, (14217/125000)⟩, ⟨268, true, (21609/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [66, 6, 57], ⟨356, true, (37467/125000)⟩⟩, ⟨.polynomial 38, [61, 33, 6], ⟨146, true, (19899/62500)⟩⟩, ⟨.polynomial 40, [21, 56], ⟨59, true, (137059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [34, 74, 83, 88, 26, 80, 32], ⟨368, true, (143501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 11, 83, 89, 86, 14, 34], ⟨467, true, (10159/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 4, 42, 88, 13, 73, 67], ⟨468, true, (106359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 5, 43, 89, 87, 15, 64], ⟨169, true, (48733/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [58, 73, 34, 9, 62, 61], ⟨27, false, (522001/1000000)⟩⟩]
def state40 : List Endpoint := [⟨27, false, (522001/1000000)⟩, ⟨169, true, (48733/500000)⟩, ⟨468, true, (106359/1000000)⟩, ⟨467, true, (10159/100000)⟩, ⟨368, true, (143501/1000000)⟩, ⟨59, true, (137059/1000000)⟩, ⟨146, true, (19899/62500)⟩, ⟨356, true, (37467/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 74, 35, 10, 16, 76, 70], ⟨478, true, (19429/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [59, 5, 88, 92, 60, 21], ⟨356, false, (53513/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [58, 73, 37, 92, 89, 4, 26], ⟨678, true, (125389/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [58, 71, 39, 93, 14, 46, 11], ⟨278, true, (9731/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [59, 72, 40, 94, 35, 80, 23], ⟨378, true, (2801/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 78, 85, 91, 31, 77, 39], ⟨679, true, (31531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 12, 86, 27, 33, 75, 72], ⟨569, true, (200437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [58, 32, 85, 28, 101, 37, 96], ⟨16, true, (123679/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (123679/1000000)⟩, ⟨569, true, (200437/1000000)⟩, ⟨679, true, (31531/250000)⟩, ⟨378, true, (2801/20000)⟩, ⟨278, true, (9731/62500)⟩, ⟨678, true, (125389/1000000)⟩, ⟨356, false, (53513/100000)⟩, ⟨478, true, (19429/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [59, 75, 34, 26, 102, 38, 97], ⟨17, true, (97981/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 74, 23, 83, 101, 54], ⟨57, true, (76321/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [8, 75, 24, 84, 27, 76, 11], ⟨179, true, (97337/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [55, 24, 14, 79, 95, 32], ⟨247, true, (135043/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [59, 9, 76, 77, 41, 98, 97], ⟨237, true, (69603/500000)⟩⟩, ⟨.polynomial 45, [104, 5, 86], ⟨13, true, (309679/1000000)⟩⟩, ⟨.polynomial 46, [105, 101, 18], ⟨38, true, (329501/1000000)⟩⟩, ⟨.polynomial 47, [105, 6, 83], ⟨14, true, (190981/500000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (190981/500000)⟩, ⟨38, true, (329501/1000000)⟩, ⟨13, true, (309679/1000000)⟩, ⟨237, true, (69603/500000)⟩, ⟨247, true, (135043/1000000)⟩, ⟨179, true, (97337/1000000)⟩, ⟨57, true, (76321/500000)⟩, ⟨17, true, (97981/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨14, true, (190981/500000)⟩, ⟨38, true, (329501/1000000)⟩, ⟨13, true, (309679/1000000)⟩, ⟨237, true, (69603/500000)⟩, ⟨247, true, (135043/1000000)⟩, ⟨179, true, (97337/1000000)⟩, ⟨57, true, (76321/500000)⟩, ⟨17, true, (97981/500000)⟩, ⟨569, true, (200437/1000000)⟩, ⟨679, true, (31531/250000)⟩, ⟨378, true, (2801/20000)⟩, ⟨278, true, (9731/62500)⟩, ⟨678, true, (125389/1000000)⟩, ⟨478, true, (19429/200000)⟩, ⟨27, false, (522001/1000000)⟩, ⟨467, true, (10159/100000)⟩, ⟨368, true, (143501/1000000)⟩, ⟨59, true, (137059/1000000)⟩, ⟨127, true, (154903/500000)⟩, ⟨48, true, (32673/250000)⟩, ⟨248, true, (93759/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 25, 32, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 48, [3, 58, 51], ⟨235, true, (162603/500000)⟩⟩, ⟨.polynomial 49, [5, 59, 49], ⟨245, true, (321043/1000000)⟩⟩, ⟨.polynomial 50, [60, 13, 43], ⟨258, true, (5339/15625)⟩⟩, ⟨.polynomial 51, [62, 58, 11], ⟨259, true, (386437/1000000)⟩⟩, ⟨.polynomial 53, [60, 59, 13], ⟨279, true, (78031/250000)⟩⟩, ⟨.polynomial 69, [20, 49, 14], ⟨469, true, (160357/500000)⟩⟩, ⟨.polynomial 54, [48, 47, 18], ⟨568, true, (311389/1000000)⟩⟩, ⟨.polynomial 70, [9, 26, 8, 7, 44], ⟨18, true, (213443/1000000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (213443/1000000)⟩, ⟨568, true, (311389/1000000)⟩, ⟨469, true, (160357/500000)⟩, ⟨279, true, (78031/250000)⟩, ⟨259, true, (386437/1000000)⟩, ⟨258, true, (5339/15625)⟩, ⟨245, true, (321043/1000000)⟩, ⟨235, true, (162603/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 2, [77, 74, 10, 25, 42], ⟨15, true, (2639/20000)⟩⟩, ⟨.polynomial 4, [7, 64, 69, 68, 36], ⟨246, true, (131053/1000000)⟩⟩, ⟨.polynomial 5, [79, 63, 11, 64, 47], ⟨358, true, (148077/1000000)⟩⟩, ⟨.polynomial 72, [13, 0, 12, 63, 47], ⟨138, true, (231911/1000000)⟩⟩, ⟨.polynomial 59, [73, 27, 2, 57, 33], ⟨247, true, (33761/250000)⟩⟩, ⟨.polynomial 11, [15, 56, 79, 65, 44], ⟨139, true, (113513/1000000)⟩⟩, ⟨.polynomial 12, [15, 61, 37, 67, 40], ⟨48, true, (130701/1000000)⟩⟩, ⟨.polynomial 61, [74, 16, 8, 87, 12, 83, 51], ⟨268, true, (13507/125000)⟩⟩]
def state44 : List Endpoint := [⟨268, true, (13507/125000)⟩, ⟨48, true, (130701/1000000)⟩, ⟨139, true, (113513/1000000)⟩, ⟨247, true, (33761/250000)⟩, ⟨138, true, (231911/1000000)⟩, ⟨358, true, (148077/1000000)⟩, ⟨246, true, (131053/1000000)⟩, ⟨15, true, (2639/20000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [79, 41, 72, 17, 19, 80, 54], ⟨367, true, (113749/1000000)⟩⟩, ⟨.polynomial 20, [74, 42, 73, 9, 35, 81, 55], ⟨167, true, (15487/125000)⟩⟩, ⟨.polynomial 27, [70, 82, 9, 34, 20, 11, 54], ⟨168, true, (186569/1000000)⟩⟩, ⟨.polynomial 64, [89, 83, 3], ⟨28, true, (36757/125000)⟩⟩, ⟨.polynomial 66, [88, 85, 3], ⟨37, true, (299749/1000000)⟩⟩, ⟨.polynomial 71, [78, 77, 3], ⟨127, true, (38737/125000)⟩⟩, ⟨.polynomial 36, [79, 6, 3], ⟨128, true, (3101/8000)⟩⟩, ⟨.polynomial 67, [74, 6, 65], ⟨356, true, (299749/1000000)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (299749/1000000)⟩, ⟨128, true, (3101/8000)⟩, ⟨127, true, (38737/125000)⟩, ⟨37, true, (299749/1000000)⟩, ⟨28, true, (36757/125000)⟩, ⟨168, true, (186569/1000000)⟩, ⟨167, true, (15487/125000)⟩, ⟨367, true, (113749/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 38, [69, 39, 6], ⟨146, true, (159243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [39, 81, 90, 95, 26, 87, 35], ⟨368, true, (143517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 10, 90, 96, 93, 13, 39], ⟨467, true, (101593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 3, 49, 95, 12, 80, 74], ⟨468, true, (106363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 4, 50, 96, 94, 14, 71], ⟨169, true, (9747/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 80, 35, 8, 14, 82, 76], ⟨478, true, (48573/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [65, 4, 94, 98, 66, 19], ⟨356, false, (66891/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [64, 79, 37, 98, 95, 3, 24], ⟨678, true, (125391/1000000)⟩⟩]
def state46 : List Endpoint := [⟨678, true, (125391/1000000)⟩, ⟨356, false, (66891/125000)⟩, ⟨478, true, (48573/500000)⟩, ⟨169, true, (9747/100000)⟩, ⟨468, true, (106363/1000000)⟩, ⟨467, true, (101593/1000000)⟩, ⟨368, true, (143517/1000000)⟩, ⟨146, true, (159243/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [64, 77, 39, 99, 12, 52, 9], ⟨278, true, (15571/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [65, 78, 40, 100, 34, 86, 21], ⟨378, true, (4377/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 84, 91, 97, 29, 83, 39], ⟨679, true, (126127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 10, 92, 25, 31, 81, 78], ⟨569, true, (100349/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 30, 91, 26, 107, 36, 102], ⟨16, true, (4949/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 81, 32, 24, 108, 37, 103], ⟨17, true, (196119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 80, 21, 89, 107, 60], ⟨57, true, (152643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [8, 81, 22, 90, 25, 82, 10], ⟨179, true, (97341/1000000)⟩⟩]
def state47 : List Endpoint := [⟨179, true, (97341/1000000)⟩, ⟨57, true, (152643/1000000)⟩, ⟨17, true, (196119/1000000)⟩, ⟨16, true, (4949/40000)⟩, ⟨569, true, (100349/500000)⟩, ⟨679, true, (126127/1000000)⟩, ⟨378, true, (4377/31250)⟩, ⟨278, true, (15571/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨179, true, (97341/1000000)⟩, ⟨57, true, (152643/1000000)⟩, ⟨17, true, (196119/1000000)⟩, ⟨16, true, (4949/40000)⟩, ⟨569, true, (100349/500000)⟩, ⟨679, true, (126127/1000000)⟩, ⟨378, true, (4377/31250)⟩, ⟨278, true, (15571/100000)⟩, ⟨678, true, (125391/1000000)⟩, ⟨356, false, (66891/125000)⟩, ⟨478, true, (48573/500000)⟩, ⟨467, true, (101593/1000000)⟩, ⟨368, true, (143517/1000000)⟩, ⟨127, true, (38737/125000)⟩, ⟨167, true, (15487/125000)⟩, ⟨48, true, (130701/1000000)⟩, ⟨246, true, (131053/1000000)⟩, ⟨235, true, (162603/500000)⟩, ⟨27, false, (522001/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨56, true, (184319/1000000)⟩, ⟨58, true, (397761/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 18, 22, 25, 30, 39, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [19, 14, 11, 40, 56, 16], ⟨247, true, (135047/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [23, 9, 37, 38, 18, 59, 58], ⟨237, true, (139209/1000000)⟩⟩, ⟨.polynomial 45, [65, 5, 47], ⟨13, true, (12389/40000)⟩⟩, ⟨.polynomial 46, [66, 62, 15], ⟨38, true, (329517/1000000)⟩⟩, ⟨.polynomial 47, [66, 6, 44], ⟨14, true, (382119/1000000)⟩⟩, ⟨.polynomial 48, [3, 58, 51], ⟨235, true, (325209/1000000)⟩⟩, ⟨.polynomial 50, [59, 13, 42], ⟨258, true, (34171/100000)⟩⟩, ⟨.polynomial 51, [61, 57, 11], ⟨259, true, (193349/500000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (193349/500000)⟩, ⟨258, true, (34171/100000)⟩, ⟨235, true, (325209/1000000)⟩, ⟨14, true, (382119/1000000)⟩, ⟨38, true, (329517/1000000)⟩, ⟨13, true, (12389/40000)⟩, ⟨237, true, (139209/1000000)⟩, ⟨247, true, (135047/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [59, 58, 13], ⟨279, true, (312127/1000000)⟩⟩, ⟨.polynomial 69, [20, 48, 14], ⟨469, true, (4009/12500)⟩⟩, ⟨.polynomial 54, [47, 46, 18], ⟨568, true, (311391/1000000)⟩⟩, ⟨.polynomial 70, [8, 26, 7, 6, 43], ⟨18, true, (26691/125000)⟩⟩, ⟨.polynomial 5, [76, 60, 8, 61, 44], ⟨358, true, (148081/1000000)⟩⟩, ⟨.polynomial 72, [10, 0, 9, 60, 44], ⟨138, true, (231929/1000000)⟩⟩, ⟨.polynomial 11, [11, 52, 75, 61, 43], ⟨139, true, (1419/12500)⟩⟩, ⟨.polynomial 12, [11, 57, 36, 63, 39], ⟨48, true, (8169/62500)⟩⟩]
def state49 : List Endpoint := [⟨48, true, (8169/62500)⟩, ⟨139, true, (1419/12500)⟩, ⟨138, true, (231929/1000000)⟩, ⟨358, true, (148081/1000000)⟩, ⟨18, true, (26691/125000)⟩, ⟨568, true, (311391/1000000)⟩, ⟨469, true, (4009/12500)⟩, ⟨279, true, (312127/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [70, 12, 5, 83, 9, 79, 47], ⟨268, true, (108059/1000000)⟩⟩, ⟨.polynomial 62, [75, 40, 68, 13, 15, 76, 50], ⟨367, true, (14219/125000)⟩⟩, ⟨.polynomial 20, [70, 41, 69, 6, 31, 77, 51], ⟨167, true, (123929/1000000)⟩⟩, ⟨.polynomial 66, [82, 79, 1], ⟨37, true, (37469/125000)⟩⟩, ⟨.polynomial 71, [72, 71, 1], ⟨127, true, (309929/1000000)⟩⟩, ⟨.polynomial 67, [67, 3, 58], ⟨356, true, (37469/125000)⟩⟩, ⟨.polynomial 38, [62, 33, 3], ⟨146, true, (159261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [41, 74, 83, 88, 19, 80, 29], ⟨368, true, (71761/500000)⟩⟩]
def state50 : List Endpoint := [⟨368, true, (71761/500000)⟩, ⟨146, true, (159261/500000)⟩, ⟨356, true, (37469/125000)⟩, ⟨127, true, (309929/1000000)⟩, ⟨37, true, (37469/125000)⟩, ⟨167, true, (123929/1000000)⟩, ⟨367, true, (14219/125000)⟩, ⟨268, true, (108059/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 7, 83, 89, 86, 23, 34], ⟨467, true, (50797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 3, 45, 88, 86, 10, 63], ⟨169, true, (1523/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [57, 72, 27, 6, 61, 60], ⟨27, false, (261/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [57, 67, 29, 89, 23, 75, 13], ⟨378, true, (35017/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 73, 80, 86, 19, 72, 28], ⟨679, true, (7883/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 6, 81, 45, 21, 70, 67], ⟨569, true, (100403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 20, 80, 46, 96, 25, 91], ⟨16, true, (61871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 70, 22, 30, 97, 26, 92], ⟨17, true, (12261/62500)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (12261/62500)⟩, ⟨16, true, (61871/500000)⟩, ⟨569, true, (100403/500000)⟩, ⟨679, true, (7883/62500)⟩, ⟨378, true, (35017/250000)⟩, ⟨27, false, (261/500)⟩, ⟨169, true, (1523/15625)⟩, ⟨467, true, (50797/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨17, true, (12261/62500)⟩, ⟨16, true, (61871/500000)⟩, ⟨569, true, (100403/500000)⟩, ⟨679, true, (7883/62500)⟩, ⟨378, true, (35017/250000)⟩, ⟨27, false, (261/500)⟩, ⟨169, true, (1523/15625)⟩, ⟨467, true, (50797/500000)⟩, ⟨368, true, (71761/500000)⟩, ⟨127, true, (309929/1000000)⟩, ⟨167, true, (123929/1000000)⟩, ⟨367, true, (14219/125000)⟩, ⟨48, true, (8169/62500)⟩, ⟨139, true, (1419/12500)⟩, ⟨235, true, (325209/1000000)⟩, ⟨678, true, (125391/1000000)⟩, ⟨356, false, (66891/125000)⟩, ⟨478, true, (48573/500000)⟩, ⟨246, true, (131053/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨568, false, (315047/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 16, 17, 26, 40, 41, 42, 48, 51, 54, 55, 57, 59, 60, 64, 65, 68, 69, 70, 72, 73, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [16, 28, 11, 35, 13, 29, 6], ⟨179, true, (97343/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [20, 11, 8, 31, 44, 19], ⟨247, true, (16881/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [22, 17, 29, 30, 16, 47, 46], ⟨237, true, (13921/100000)⟩⟩, ⟨.polynomial 45, [53, 4, 37], ⟨13, true, (154871/500000)⟩⟩, ⟨.polynomial 46, [54, 50, 12], ⟨38, true, (164761/500000)⟩⟩, ⟨.polynomial 47, [54, 5, 35], ⟨14, true, (11943/31250)⟩⟩, ⟨.polynomial 48, [3, 46, 41], ⟨235, true, (32521/100000)⟩⟩, ⟨.polynomial 49, [5, 47, 39], ⟨245, true, (40131/125000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (40131/125000)⟩, ⟨235, true, (32521/100000)⟩, ⟨14, true, (11943/31250)⟩, ⟨38, true, (164761/500000)⟩, ⟨13, true, (154871/500000)⟩, ⟨237, true, (13921/100000)⟩, ⟨247, true, (16881/125000)⟩, ⟨179, true, (97343/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 51, [49, 45, 10], ⟨259, true, (193403/500000)⟩⟩, ⟨.polynomial 53, [47, 46, 12], ⟨279, true, (4877/15625)⟩⟩, ⟨.polynomial 70, [6, 22, 5, 4, 35], ⟨18, true, (213559/1000000)⟩⟩, ⟨.polynomial 4, [3, 48, 53, 52, 33], ⟨246, true, (65527/500000)⟩⟩, ⟨.polynomial 20, [51, 33, 50, 1, 21, 58, 38], ⟨167, true, (123941/1000000)⟩⟩, ⟨.polynomial 38, [43, 20, 0], ⟨146, true, (63707/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [19, 52, 61, 66, 9, 58, 18], ⟨368, true, (35881/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [39, 49, 54, 60, 5, 48, 14], ⟨679, true, (126129/1000000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (126129/1000000)⟩, ⟨368, true, (35881/250000)⟩, ⟨146, true, (63707/200000)⟩, ⟨167, true, (123941/1000000)⟩, ⟨246, true, (65527/500000)⟩, ⟨18, true, (213559/1000000)⟩, ⟨279, true, (4877/15625)⟩, ⟨259, true, (193403/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨679, true, (126129/1000000)⟩, ⟨368, true, (35881/250000)⟩, ⟨146, true, (63707/200000)⟩, ⟨246, true, (65527/500000)⟩, ⟨259, true, (193403/500000)⟩, ⟨235, true, (32521/100000)⟩, ⟨237, true, (13921/100000)⟩, ⟨478, true, (48573/500000)⟩, ⟨78, true, (71337/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 4, 7, 9, 13, 33, 37, 39, 42, 44, 45, 46, 47, 51, 52, 53, 54, 55, 57, 58, 61, 62, 63, 64, 65, 66, 67, 69, 70] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [9, 2, 19, 3, 4, 14, 12], ⟨569, true, (4017/20000)⟩⟩, ⟨.polynomial 46, [28, 24, 2], ⟨38, true, (82381/250000)⟩⟩, ⟨.polynomial 51, [22, 19, 1], ⟨259, true, (7737/20000)⟩⟩, ⟨.polynomial 53, [21, 20, 3], ⟨279, true, (312129/1000000)⟩⟩, ⟨.polynomial 62, [26, 12, 22, 2, 10, 27, 14], ⟨367, true, (56877/500000)⟩⟩, ⟨.polynomial 66, [32, 29, 0], ⟨37, true, (149877/500000)⟩⟩, ⟨.polynomial 67, [21, 1, 17], ⟨356, true, (149877/500000)⟩⟩]
def state54 : List Endpoint := [⟨356, true, (149877/500000)⟩, ⟨37, true, (149877/500000)⟩, ⟨367, true, (56877/500000)⟩, ⟨279, true, (312129/1000000)⟩, ⟨259, true, (7737/20000)⟩, ⟨38, true, (82381/250000)⟩, ⟨569, true, (4017/20000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-82381/250000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-32521/100000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-7737/20000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-48573/500000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-149877/500000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-149877/500000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-312129/1000000),[])]
def factor18 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[7]), (-1,[0])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (82381/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((82381/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨235, true, (32521/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((32521/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (7737/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((7737/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (48573/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((48573/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨37, true, (149877/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((149877/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (149877/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((149877/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (312129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((312129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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

def terminalBox : Box := [((131183/1000000),(81049/200000)), ((63039/500000),(128067/250000)), ((297437/500000),(834831/1000000)), ((503977/1000000),(834831/1000000)), ((512751/1000000),(834831/1000000)), ((139411/250000),(868817/1000000)), ((218901/1000000),(10723/20000)), ((39511/250000),(81049/200000)), ((442987/1000000),(14877/20000)), ((198381/500000),(6099/8000)), ((83867/100000),1), ((274419/1000000),(31657/55000)), ((63039/500000),(112657/250000)), ((759487/1000000),1)]

def box0 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(104093/200000)), ((1832/3125),(33827/40000)), ((88893/200000),(33827/40000)), ((509473/1000000),(33827/40000)), ((550073/1000000),(13608/15625)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((197971/500000),(220/251)), ((21937/62500),(192253/250000)), ((389141/500000),1), ((50931/200000),(31657/55000)), ((62683/500000),(18353/40000)), ((150093/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129111/1000000)⟩, ⟨1,11,true,(50931/200000)⟩, ⟨2,2,true,(1832/3125)⟩, ⟨3,1,false,(104093/200000)⟩, ⟨4,12,false,(265887/500000)⟩, ⟨4,13,true,(150093/200000)⟩, ⟨5,4,true,(509473/1000000)⟩, ⟨5,12,false,(18353/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(104093/200000)), ((1832/3125),(168529/200000)), ((239711/500000),(33827/40000)), ((509473/1000000),(33827/40000)), ((550073/1000000),(870889/1000000)), ((86137/500000),(567383/1000000)), ((76271/500000),(413269/1000000)), ((197971/500000),(83563/100000)), ((21937/62500),(383953/500000)), ((164161/200000),1), ((50931/200000),(31657/55000)), ((62683/500000),(18353/40000)), ((150093/200000),1)]
def cutGroup1 : List Cut := [⟨6,2,false,(168529/200000)⟩, ⟨6,3,true,(239711/500000)⟩, ⟨6,10,true,(164161/200000)⟩, ⟨7,5,false,(870889/1000000)⟩, ⟨8,8,false,(83563/100000)⟩, ⟨9,9,false,(383953/500000)⟩, ⟨10,7,true,(76271/500000)⟩, ⟨11,7,false,(413269/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(104093/200000)), ((1832/3125),(168529/200000)), ((239711/500000),(33827/40000)), ((509473/1000000),(168529/200000)), ((550073/1000000),(870889/1000000)), ((109183/500000),(34009/62500)), ((76271/500000),(413269/1000000)), ((87499/200000),(187993/250000)), ((37537/100000),(383953/500000)), ((164161/200000),1), ((50931/200000),(31657/55000)), ((62683/500000),(18353/40000)), ((150093/200000),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(86331/500000)⟩, ⟨13,6,true,(109183/500000)⟩, ⟨14,8,false,(187993/250000)⟩, ⟨15,9,true,(184811/500000)⟩, ⟨16,6,false,(34009/62500)⟩, ⟨17,8,true,(87499/200000)⟩, ⟨18,9,true,(37537/100000)⟩, ⟨19,4,false,(168529/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((16207/125000),(413269/1000000)), ((62779/500000),(104093/200000)), ((1832/3125),(168529/200000)), ((239711/500000),(168529/200000)), ((509473/1000000),(168529/200000)), ((110433/200000),(108793/125000)), ((109183/500000),(34009/62500)), ((76271/500000),(413269/1000000)), ((87499/200000),(187993/250000)), ((389843/1000000),(383953/500000)), ((164161/200000),1), ((50931/200000),(31657/55000)), ((62779/500000),(18353/40000)), ((150093/200000),1)]
def cutGroup3 : List Cut := [⟨20,0,true,(16207/125000)⟩, ⟨21,5,false,(108793/125000)⟩, ⟨22,12,true,(62779/500000)⟩, ⟨23,1,true,(62779/500000)⟩, ⟨24,0,false,(413269/1000000)⟩, ⟨25,3,false,(168529/200000)⟩, ⟨26,5,true,(110433/200000)⟩, ⟨27,9,true,(389843/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129691/1000000),(413269/1000000)), ((62779/500000),(103487/200000)), ((5893/10000),(418739/500000)), ((239711/500000),(168529/200000)), ((255383/500000),(168529/200000)), ((110433/200000),(108793/125000)), ((109183/500000),(34009/62500)), ((76271/500000),(413269/1000000)), ((87499/200000),(187993/250000)), ((389843/1000000),(383953/500000)), ((164161/200000),1), ((270417/1000000),(31657/55000)), ((62779/500000),(91159/200000)), ((37693/50000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(129691/1000000)⟩, ⟨1,11,true,(270417/1000000)⟩, ⟨2,2,true,(5893/10000)⟩, ⟨3,1,false,(103487/200000)⟩, ⟨4,13,true,(37693/50000)⟩, ⟨5,4,true,(255383/500000)⟩, ⟨5,12,false,(91159/200000)⟩, ⟨6,2,false,(418739/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129691/1000000),(413269/1000000)), ((62779/500000),(103487/200000)), ((5893/10000),(418739/500000)), ((496859/1000000),(168529/200000)), ((255383/500000),(168529/200000)), ((110433/200000),(870309/1000000)), ((109279/500000),(34009/62500)), ((156473/1000000),(408591/1000000)), ((87499/200000),(46777/62500)), ((389843/1000000),(765207/1000000)), ((415733/500000),1), ((270417/1000000),(31657/55000)), ((62779/500000),(91159/200000)), ((37693/50000),1)]
def cutGroup5 : List Cut := [⟨6,3,true,(496859/1000000)⟩, ⟨6,10,true,(415733/500000)⟩, ⟨7,5,false,(870309/1000000)⟩, ⟨9,9,false,(765207/1000000)⟩, ⟨10,7,true,(156473/1000000)⟩, ⟨11,7,false,(408591/1000000)⟩, ⟨13,6,true,(109279/500000)⟩, ⟨14,8,false,(46777/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16329/125000),(408591/1000000)), ((12589/100000),(103487/200000)), ((5893/10000),(418739/500000)), ((496859/1000000),(168529/200000)), ((255383/500000),(418739/500000)), ((110433/200000),(108671/125000)), ((109279/500000),(134959/250000)), ((156473/1000000),(408591/1000000)), ((437687/1000000),(46777/62500)), ((389843/1000000),(765207/1000000)), ((415733/500000),1), ((270417/1000000),(31657/55000)), ((12589/100000),(91159/200000)), ((37693/50000),1)]
def cutGroup6 : List Cut := [⟨16,6,false,(134959/250000)⟩, ⟨17,8,true,(437687/1000000)⟩, ⟨19,4,false,(418739/500000)⟩, ⟨20,0,true,(16329/125000)⟩, ⟨21,5,false,(108671/125000)⟩, ⟨22,12,true,(12589/100000)⟩, ⟨23,1,true,(12589/100000)⟩, ⟨24,0,false,(408591/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((130693/1000000),(408591/1000000)), ((125901/1000000),(103487/200000)), ((297437/500000),(418739/500000)), ((496859/1000000),(418739/500000)), ((255383/500000),(418739/500000)), ((55577/100000),(108671/125000)), ((109279/500000),(134959/250000)), ((156473/1000000),(408591/1000000)), ((437687/1000000),(46777/62500)), ((39263/100000),(765207/1000000)), ((415733/500000),1), ((274419/1000000),(31657/55000)), ((125901/1000000),(91159/200000)), ((37693/50000),1)]
def cutGroup7 : List Cut := [⟨25,3,false,(418739/500000)⟩, ⟨26,5,true,(55577/100000)⟩, ⟨27,9,true,(39263/100000)⟩, ⟨0,0,true,(130693/1000000)⟩, ⟨28,1,true,(125901/1000000)⟩, ⟨1,11,true,(274419/1000000)⟩, ⟨2,2,true,(297437/500000)⟩, ⟨29,12,true,(125901/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((130693/1000000),(408591/1000000)), ((125901/1000000),(128067/250000)), ((297437/500000),(834831/1000000)), ((503977/1000000),(418739/500000)), ((512751/1000000),(418739/500000)), ((55577/100000),(173861/200000)), ((109279/500000),(134959/250000)), ((156473/1000000),(408591/1000000)), ((437687/1000000),(46777/62500)), ((39263/100000),(765207/1000000)), ((83867/100000),1), ((274419/1000000),(31657/55000)), ((125901/1000000),(112657/250000)), ((759487/1000000),1)]
def cutGroup8 : List Cut := [⟨3,1,false,(128067/250000)⟩, ⟨4,13,true,(759487/1000000)⟩, ⟨5,4,true,(512751/1000000)⟩, ⟨5,12,false,(112657/250000)⟩, ⟨6,2,false,(834831/1000000)⟩, ⟨6,3,true,(503977/1000000)⟩, ⟨6,10,true,(83867/100000)⟩, ⟨7,5,false,(173861/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((130693/1000000),(408591/1000000)), ((125901/1000000),(128067/250000)), ((297437/500000),(834831/1000000)), ((503977/1000000),(418739/500000)), ((512751/1000000),(418739/500000)), ((55577/100000),(173861/200000)), ((218901/1000000),(10723/20000)), ((39511/250000),(81049/200000)), ((43803/100000),(14877/20000)), ((39263/100000),(6099/8000)), ((83867/100000),1), ((274419/1000000),(31657/55000)), ((125901/1000000),(112657/250000)), ((759487/1000000),1)]
def cutGroup9 : List Cut := [⟨30,6,false,(859/1600)⟩, ⟨9,9,false,(6099/8000)⟩, ⟨10,7,true,(39511/250000)⟩, ⟨11,7,false,(81049/200000)⟩, ⟨13,6,true,(218901/1000000)⟩, ⟨14,8,false,(14877/20000)⟩, ⟨16,6,false,(10723/20000)⟩, ⟨17,8,true,(43803/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((131183/1000000),(81049/200000)), ((63039/500000),(128067/250000)), ((297437/500000),(834831/1000000)), ((503977/1000000),(834831/1000000)), ((512751/1000000),(834831/1000000)), ((139411/250000),(868817/1000000)), ((218901/1000000),(10723/20000)), ((39511/250000),(81049/200000)), ((43803/100000),(14877/20000)), ((39263/100000),(6099/8000)), ((83867/100000),1), ((274419/1000000),(31657/55000)), ((63039/500000),(112657/250000)), ((759487/1000000),1)]
def cutGroup10 : List Cut := [⟨19,4,false,(834831/1000000)⟩, ⟨20,0,true,(131183/1000000)⟩, ⟨21,5,false,(868817/1000000)⟩, ⟨22,12,true,(63039/500000)⟩, ⟨23,1,true,(63039/500000)⟩, ⟨24,0,false,(81049/200000)⟩, ⟨25,3,false,(834831/1000000)⟩, ⟨26,5,true,(139411/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨27,9,true,(198381/500000)⟩, ⟨31,8,true,(442987/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  exact coordinate_bounds p hbox hs hstate54


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-86218197721/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1754545371/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((381392783/62500000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-143055965639/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((6260452677/85937500000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((560307379/12500000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5088812973/200000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2472508759/20000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-43189727451/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-283907605099/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((11279317643/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((1201930721/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-209051603/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (0,4,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (2,5,6) true) :: tb18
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

def seeds : List Endpoint := [⟨139, false, (155145625567/250000000000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨356, false, (61593/100000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨345, false, (473684826213/1000000000000)⟩, ⟨128, false, (4575155721107/5500000000000)⟩, ⟨127, false, (316424765487/500000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨239, false, (708753/1000000)⟩, ⟨123, false, (615776655201/1000000000000)⟩, ⟨235, false, (708753/1000000)⟩, ⟨58, false, (198843149441/250000000000)⟩, ⟨15, false, (307899864927/500000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (34994982081/200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74304677743/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (512841124723/1000000000000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (6059173957/27500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (784521583099/2200000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (88237114489/250000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (155145625567/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((155145625567/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (24881697811/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24881697811/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (61593/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((61593/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (199122858369/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((199122858369/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (473684826213/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((473684826213/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (4575155721107/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((4575155721107/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (316424765487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((316424765487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (708753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((708753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (436961/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((436961/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (216133028273/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((216133028273/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (679047701479/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((679047701479/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (708753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((708753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (615776655201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((615776655201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (708753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((708753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (198843149441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((198843149441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (307899864927/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((307899864927/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (368817/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((368817/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (338833251853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((338833251853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (784430097851/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((784430097851/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1204384403771/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1204384403771/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (834831/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((834831/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (381938354983/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((381938354983/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (270876705647/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((270876705647/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (48438776409/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((48438776409/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (128597008587/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((128597008587/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (34994982081/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-34994982081/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (74304677743/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-74304677743/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (523524141509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-523524141509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (512841124723/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-512841124723/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (165169/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-165169/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,8,9) true (6059173957/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-6059173957/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (784521583099/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-784521583099/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (88237114489/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-88237114489/250000000000))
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
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 53, 30], ⟨125, true, (180487/500000)⟩⟩, ⟨.polynomial 1, [79, 68, 77, 71, 20], ⟨56, true, (7139/40000)⟩⟩, ⟨.polynomial 2, [66, 61, 64, 62, 7], ⟨234, true, (5439/50000)⟩⟩, ⟨.polynomial 3, [64, 54, 61, 60, 10], ⟨246, true, (127673/1000000)⟩⟩, ⟨.polynomial 4, [82, 51, 78, 53, 25], ⟨358, true, (144819/1000000)⟩⟩, ⟨.polynomial 5, [89, 42, 76, 65, 21], ⟨247, true, (61337/500000)⟩⟩, ⟨.polynomial 6, [3, 37, 64, 53, 9], ⟨248, true, (46867/500000)⟩⟩, ⟨.polynomial 7, [0, 45, 65, 46, 17], ⟨489, true, (21577/200000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (21577/200000)⟩, ⟨248, true, (46867/500000)⟩, ⟨247, true, (61337/500000)⟩, ⟨358, true, (144819/1000000)⟩, ⟨246, true, (127673/1000000)⟩, ⟨234, true, (5439/50000)⟩, ⟨56, true, (7139/40000)⟩, ⟨125, true, (180487/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 36, 6, 52, 10], ⟨57, true, (16467/125000)⟩⟩, ⟨.polynomial 9, [91, 45, 78, 69, 25], ⟨129, true, (12403/125000)⟩⟩, ⟨.polynomial 10, [87, 39, 79, 56, 10], ⟨15, true, (24053/200000)⟩⟩, ⟨.polynomial 10, [88, 40, 80, 57, 26], ⟨139, true, (121199/1000000)⟩⟩, ⟨.polynomial 11, [86, 51, 82, 59, 13], ⟨48, true, (65331/500000)⟩⟩, ⟨.polynomial 12, [71, 42, 3, 51, 20], ⟨149, true, (104083/1000000)⟩⟩, ⟨.polynomial 13, [71, 88, 41, 99, 69, 90, 34], ⟨268, true, (93241/1000000)⟩⟩, ⟨.polynomial 14, [80, 86, 59, 99, 71, 94, 32], ⟨237, true, (62507/500000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (62507/500000)⟩, ⟨268, true, (93241/1000000)⟩, ⟨149, true, (104083/1000000)⟩, ⟨48, true, (65331/500000)⟩, ⟨139, true, (121199/1000000)⟩, ⟨15, true, (24053/200000)⟩, ⟨129, true, (12403/125000)⟩, ⟨57, true, (16467/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [61, 87, 44, 95, 60, 88, 33], ⟨367, true, (3109/31250)⟩⟩, ⟨.polynomial 16, [56, 92, 12, 88, 64, 8, 21], ⟨78, true, (109073/1000000)⟩⟩, ⟨.polynomial 17, [75, 84, 69, 88, 72, 85, 40], ⟨569, true, (161627/1000000)⟩⟩, ⟨.polynomial 18, [71, 85, 69, 86, 70, 1, 41], ⟨679, true, (57443/500000)⟩⟩, ⟨.polynomial 19, [63, 78, 45, 17, 8, 16, 29], ⟨369, true, (20851/200000)⟩⟩, ⟨.polynomial 20, [97, 76, 88, 86, 95, 78, 45], ⟨368, true, (121061/1000000)⟩⟩, ⟨.polynomial 21, [95, 78, 59, 105, 93, 21, 32], ⟨17, true, (125859/1000000)⟩⟩, ⟨.polynomial 22, [57, 105, 90, 83, 10, 76, 28], ⟨46, true, (51297/500000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (51297/500000)⟩, ⟨17, true, (125859/1000000)⟩, ⟨368, true, (121061/1000000)⟩, ⟨369, true, (20851/200000)⟩, ⟨679, true, (57443/500000)⟩, ⟨569, true, (161627/1000000)⟩, ⟨78, true, (109073/1000000)⟩, ⟨367, true, (3109/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [102, 57, 19, 95, 98, 64, 38], ⟨347, true, (65351/500000)⟩⟩, ⟨.polynomial 24, [71, 93, 14, 8, 102, 53, 45], ⟨167, true, (103733/1000000)⟩⟩, ⟨.polynomial 25, [72, 93, 15, 4, 103, 53, 46], ⟨168, true, (84501/500000)⟩⟩, ⟨.polynomial 26, [108, 3, 23], ⟨24, true, (323267/1000000)⟩⟩, ⟨.polynomial 27, [109, 95, 13], ⟨28, true, (279241/1000000)⟩⟩, ⟨.polynomial 28, [49, 20, 73], ⟨37, false, (122019/200000)⟩⟩, ⟨.polynomial 29, [106, 98, 13], ⟨37, true, (17843/62500)⟩⟩, ⟨.polynomial 30, [107, 98, 9], ⟨38, true, (307061/1000000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (307061/1000000)⟩, ⟨37, true, (17843/62500)⟩, ⟨37, false, (122019/200000)⟩, ⟨28, true, (279241/1000000)⟩, ⟨24, true, (323267/1000000)⟩, ⟨168, true, (84501/500000)⟩, ⟨167, true, (103733/1000000)⟩, ⟨347, true, (65351/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [103, 9, 69], ⟨14, true, (311859/1000000)⟩⟩, ⟨.polynomial 32, [17, 89, 77], ⟨235, true, (155507/500000)⟩⟩, ⟨.polynomial 33, [28, 90, 74], ⟨245, true, (154337/500000)⟩⟩, ⟨.polynomial 34, [92, 86, 16], ⟨259, true, (347627/1000000)⟩⟩, ⟨.polynomial 35, [89, 21, 9], ⟨128, true, (355243/1000000)⟩⟩, ⟨.polynomial 36, [89, 88, 17], ⟨279, true, (150443/500000)⟩⟩, ⟨.polynomial 37, [82, 21, 66], ⟨356, true, (17843/62500)⟩⟩, ⟨.polynomial 38, [76, 74, 13], ⟨146, true, (289733/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (289733/1000000)⟩, ⟨356, true, (17843/62500)⟩, ⟨279, true, (150443/500000)⟩, ⟨128, true, (355243/1000000)⟩, ⟨259, true, (347627/1000000)⟩, ⟨245, true, (154337/500000)⟩, ⟨235, true, (155507/500000)⟩, ⟨14, true, (311859/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (289733/1000000)⟩, ⟨356, true, (17843/62500)⟩, ⟨279, true, (150443/500000)⟩, ⟨128, true, (355243/1000000)⟩, ⟨259, true, (347627/1000000)⟩, ⟨245, true, (154337/500000)⟩, ⟨235, true, (155507/500000)⟩, ⟨14, true, (311859/1000000)⟩, ⟨38, true, (307061/1000000)⟩, ⟨37, true, (17843/62500)⟩, ⟨37, false, (122019/200000)⟩, ⟨28, true, (279241/1000000)⟩, ⟨24, true, (323267/1000000)⟩, ⟨167, true, (103733/1000000)⟩, ⟨347, true, (65351/500000)⟩, ⟨46, true, (51297/500000)⟩, ⟨17, true, (125859/1000000)⟩, ⟨369, true, (20851/200000)⟩, ⟨149, true, (104083/1000000)⟩, ⟨48, true, (65331/500000)⟩, ⟨139, true, (121199/1000000)⟩, ⟨129, true, (12403/125000)⟩, ⟨57, true, (16467/125000)⟩, ⟨489, true, (21577/200000)⟩, ⟨248, true, (46867/500000)⟩, ⟨358, true, (144819/1000000)⟩, ⟨246, true, (127673/1000000)⟩, ⟨234, true, (5439/50000)⟩, ⟨56, true, (7139/40000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨128, false, (4575155721107/5500000000000)⟩, ⟨127, false, (316424765487/500000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨239, false, (708753/1000000)⟩, ⟨123, false, (615776655201/1000000000000)⟩, ⟨235, false, (708753/1000000)⟩, ⟨58, false, (198843149441/250000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74304677743/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (512841124723/1000000000000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (6059173957/27500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 72, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 96, 97, 98, 100, 102, 103, 104, 106, 107, 108, 109, 111, 116, 117, 118, 120, 121, 122, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [85, 47], ⟨78, true, (3617/25000)⟩⟩, ⟨.polynomial 40, [5, 50], ⟨59, true, (129133/1000000)⟩⟩, ⟨.polynomial 41, [10, 12], ⟨378, true, (3873/31250)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [51, 71, 82, 89, 11, 77, 0], ⟨368, true, (70019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 5, 32, 86, 23, 68, 61], ⟨468, true, (105879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 6, 33, 87, 85, 25, 58], ⟨169, true, (24757/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 68, 28, 15, 25, 70, 63], ⟨478, true, (19439/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [51, 3, 85, 89, 52, 32], ⟨356, false, (526589/1000000)⟩⟩]
def state5 : List Endpoint := [⟨356, false, (526589/1000000)⟩, ⟨478, true, (19439/200000)⟩, ⟨169, true, (24757/250000)⟩, ⟨468, true, (105879/1000000)⟩, ⟨368, true, (70019/500000)⟩, ⟨378, true, (3873/31250)⟩, ⟨59, true, (129133/1000000)⟩, ⟨78, true, (3617/25000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 4, 86, 90, 89, 22, 1], ⟨467, true, (100117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [53, 5, 87, 91, 49, 38], ⟨568, false, (601991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [52, 68, 32, 91, 88, 5, 61], ⟨678, true, (121029/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [52, 66, 27, 92, 23, 84], ⟨247, true, (25651/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [53, 67, 28, 93, 23, 36, 15], ⟨278, true, (150093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [53, 63, 12, 35, 101, 19, 87], ⟨237, true, (132657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [53, 76, 84, 0, 35, 34, 67], ⟨179, true, (24379/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 76, 84, 90, 17, 75, 0], ⟨679, true, (62539/500000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (62539/500000)⟩, ⟨179, true, (24379/250000)⟩, ⟨237, true, (132657/1000000)⟩, ⟨278, true, (150093/1000000)⟩, ⟨247, true, (25651/200000)⟩, ⟨678, true, (121029/1000000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨467, true, (100117/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 33, 83, 91, 103, 99, 96], ⟨16, true, (58703/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 17, 86, 43, 21, 73, 70], ⟨569, true, (178333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 72, 20, 6, 105, 25, 98], ⟨17, true, (168351/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [52, 1, 86, 90, 24, 91], ⟨246, true, (131567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [53, 2, 87, 91, 55, 79, 38], ⟨146, false, (302247/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [53, 34, 89, 90, 48, 86, 35], ⟨346, true, (8569/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 76, 82, 36, 83, 22, 16], ⟨167, true, (731/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 0, 14, 78, 96, 3], ⟨247, true, (67591/500000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (67591/500000)⟩, ⟨167, true, (731/6250)⟩, ⟨346, true, (8569/50000)⟩, ⟨146, false, (302247/500000)⟩, ⟨246, true, (131567/1000000)⟩, ⟨17, true, (168351/1000000)⟩, ⟨569, true, (178333/1000000)⟩, ⟨16, true, (58703/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨247, true, (67591/500000)⟩, ⟨167, true, (731/6250)⟩, ⟨346, true, (8569/50000)⟩, ⟨146, false, (302247/500000)⟩, ⟨246, true, (131567/1000000)⟩, ⟨17, true, (168351/1000000)⟩, ⟨569, true, (178333/1000000)⟩, ⟨16, true, (58703/500000)⟩, ⟨679, true, (62539/500000)⟩, ⟨278, true, (150093/1000000)⟩, ⟨678, true, (121029/1000000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨467, true, (100117/1000000)⟩, ⟨356, false, (526589/1000000)⟩, ⟨478, true, (19439/200000)⟩, ⟨368, true, (70019/500000)⟩, ⟨59, true, (129133/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨235, true, (155507/500000)⟩, ⟨46, true, (51297/500000)⟩, ⟨149, true, (104083/1000000)⟩, ⟨48, true, (65331/500000)⟩, ⟨489, true, (21577/200000)⟩, ⟨248, true, (46867/500000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨128, false, (4575155721107/5500000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨58, false, (198843149441/250000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74304677743/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (6059173957/27500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 20, 22, 23, 30, 39, 42, 43, 47, 48, 53, 54, 55, 57, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [11, 10, 41, 42, 18, 63, 62], ⟨237, true, (136831/1000000)⟩⟩, ⟨.polynomial 42, [72, 36], ⟨58, true, (199797/500000)⟩⟩, ⟨.polynomial 43, [74, 21, 6], ⟨24, true, (327161/1000000)⟩⟩, ⟨.polynomial 44, [73, 22, 5], ⟨34, true, (183487/500000)⟩⟩, ⟨.polynomial 45, [74, 11, 54], ⟨13, true, (151703/500000)⟩⟩, ⟨.polynomial 46, [75, 71, 20], ⟨38, true, (163019/500000)⟩⟩, ⟨.polynomial 47, [75, 11, 51], ⟨14, true, (354351/1000000)⟩⟩, ⟨.polynomial 48, [6, 65, 58], ⟨235, true, (322831/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (322831/1000000)⟩, ⟨14, true, (354351/1000000)⟩, ⟨38, true, (163019/500000)⟩, ⟨13, true, (151703/500000)⟩, ⟨34, true, (183487/500000)⟩, ⟨24, true, (327161/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨237, true, (136831/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [8, 66, 56], ⟨245, true, (160591/500000)⟩⟩, ⟨.polynomial 50, [67, 18, 50], ⟨258, true, (336093/1000000)⟩⟩, ⟨.polynomial 51, [69, 65, 16], ⟨259, true, (364333/1000000)⟩⟩, ⟨.polynomial 52, [68, 67, 12], ⟨127, true, (3787/12500)⟩⟩, ⟨.polynomial 53, [68, 67, 20], ⟨279, true, (155539/500000)⟩⟩, ⟨.polynomial 54, [55, 54, 23], ⟨568, true, (307029/1000000)⟩⟩, ⟨.polynomial 55, [9, 35, 8, 7, 51], ⟨18, true, (101571/500000)⟩⟩, ⟨.polynomial 56, [86, 83, 10, 31, 49], ⟨15, true, (5289/40000)⟩⟩]
def state9 : List Endpoint := [⟨15, true, (5289/40000)⟩, ⟨18, true, (101571/500000)⟩, ⟨568, true, (307029/1000000)⟩, ⟨279, true, (155539/500000)⟩, ⟨127, true, (3787/12500)⟩, ⟨259, true, (364333/1000000)⟩, ⟨258, true, (336093/1000000)⟩, ⟨245, true, (160591/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [87, 82, 86, 14, 51], ⟨56, true, (185779/1000000)⟩⟩, ⟨.polynomial 2, [81, 40, 79, 78, 43], ⟨234, true, (109027/1000000)⟩⟩, ⟨.polynomial 3, [9, 73, 78, 77, 45], ⟨246, true, (16651/125000)⟩⟩, ⟨.polynomial 4, [90, 72, 13, 73, 56], ⟨358, true, (15499/100000)⟩⟩, ⟨.polynomial 57, [15, 0, 14, 72, 56], ⟨138, true, (260787/1000000)⟩⟩, ⟨.polynomial 6, [3, 43, 81, 74, 46], ⟨248, true, (479/5000)⟩⟩, ⟨.polynomial 7, [0, 68, 82, 69, 52], ⟨489, true, (13521/125000)⟩⟩, ⟨.polynomial 58, [84, 35, 4, 68, 26], ⟨247, true, (67717/500000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (67717/500000)⟩, ⟨489, true, (13521/125000)⟩, ⟨248, true, (479/5000)⟩, ⟨138, true, (260787/1000000)⟩, ⟨358, true, (15499/100000)⟩, ⟨246, true, (16651/125000)⟩, ⟨234, true, (109027/1000000)⟩, ⟨56, true, (185779/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [95, 66, 7, 75, 37], ⟨57, true, (9711/62500)⟩⟩, ⟨.polynomial 9, [98, 45, 93, 86, 57], ⟨129, true, (100621/1000000)⟩⟩, ⟨.polynomial 11, [20, 73, 24, 79, 50], ⟨48, true, (14917/100000)⟩⟩, ⟨.polynomial 12, [87, 70, 1, 73, 54], ⟨149, true, (104267/1000000)⟩⟩, ⟨.polynomial 13, [87, 22, 14, 102, 18, 98, 64], ⟨268, true, (26991/250000)⟩⟩, ⟨.polynomial 14, [21, 98, 80, 26, 87, 25, 62], ⟨237, true, (139563/1000000)⟩⟩, ⟨.polynomial 59, [93, 47, 86, 24, 0, 96, 68], ⟨367, true, (2881/25000)⟩⟩, ⟨.polynomial 17, [90, 96, 86, 29, 20, 97, 69], ⟨569, true, (185859/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (185859/1000000)⟩, ⟨367, true, (2881/25000)⟩, ⟨237, true, (139563/1000000)⟩, ⟨268, true, (26991/250000)⟩, ⟨149, true, (104267/1000000)⟩, ⟨48, true, (14917/100000)⟩, ⟨129, true, (100621/1000000)⟩, ⟨57, true, (9711/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [89, 49, 88, 17, 20, 98, 70], ⟨167, true, (15361/125000)⟩⟩, ⟨.polynomial 18, [89, 98, 20, 99, 88, 50, 71], ⟨679, true, (127667/1000000)⟩⟩, ⟨.polynomial 20, [104, 24, 100, 26, 28, 93, 74], ⟨368, true, (71231/500000)⟩⟩, ⟨.polynomial 23, [106, 49, 15, 104, 29, 83, 66], ⟨347, true, (35263/250000)⟩⟩, ⟨.polynomial 25, [88, 102, 20, 1, 31, 22, 72], ⟨168, true, (192469/1000000)⟩⟩, ⟨.polynomial 27, [109, 103, 8], ⟨28, true, (73491/250000)⟩⟩, ⟨.polynomial 28, [74, 13, 89], ⟨37, false, (117291/200000)⟩⟩, ⟨.polynomial 29, [109, 106, 8], ⟨37, true, (7531/25000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (7531/25000)⟩, ⟨37, false, (117291/200000)⟩, ⟨28, true, (73491/250000)⟩, ⟨168, true, (192469/1000000)⟩, ⟨347, true, (35263/250000)⟩, ⟨368, true, (71231/500000)⟩, ⟨679, true, (127667/1000000)⟩, ⟨167, true, (15361/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨37, true, (7531/25000)⟩, ⟨37, false, (117291/200000)⟩, ⟨28, true, (73491/250000)⟩, ⟨168, true, (192469/1000000)⟩, ⟨347, true, (35263/250000)⟩, ⟨368, true, (71231/500000)⟩, ⟨679, true, (127667/1000000)⟩, ⟨167, true, (15361/125000)⟩, ⟨569, true, (185859/1000000)⟩, ⟨367, true, (2881/25000)⟩, ⟨237, true, (139563/1000000)⟩, ⟨268, true, (26991/250000)⟩, ⟨149, true, (104267/1000000)⟩, ⟨48, true, (14917/100000)⟩, ⟨57, true, (9711/62500)⟩, ⟨247, true, (67717/500000)⟩, ⟨489, true, (13521/125000)⟩, ⟨248, true, (479/5000)⟩, ⟨138, true, (260787/1000000)⟩, ⟨358, true, (15499/100000)⟩, ⟨246, true, (16651/125000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨568, true, (307029/1000000)⟩, ⟨14, true, (354351/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨17, true, (168351/1000000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨467, true, (100117/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨128, false, (4575155721107/5500000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨58, false, (198843149441/250000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74304677743/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 26, 33, 38, 45, 51, 52, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [74, 70, 5], ⟨38, true, (164231/500000)⟩⟩, ⟨.polynomial 32, [11, 64, 57], ⟨235, true, (325563/1000000)⟩⟩, ⟨.polynomial 33, [17, 65, 55], ⟨245, true, (160717/500000)⟩⟩, ⟨.polynomial 34, [67, 63, 11], ⟨259, true, (371859/1000000)⟩⟩, ⟨.polynomial 61, [66, 65, 11], ⟨127, true, (38611/125000)⟩⟩, ⟨.polynomial 35, [67, 16, 8], ⟨128, true, (393433/1000000)⟩⟩, ⟨.polynomial 36, [67, 66, 12], ⟨279, true, (313667/1000000)⟩⟩, ⟨.polynomial 37, [63, 16, 54], ⟨356, true, (7531/25000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (7531/25000)⟩, ⟨279, true, (313667/1000000)⟩, ⟨128, true, (393433/1000000)⟩, ⟨127, true, (38611/125000)⟩, ⟨259, true, (371859/1000000)⟩, ⟨245, true, (160717/500000)⟩, ⟨235, true, (325563/1000000)⟩, ⟨38, true, (164231/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [58, 35, 15], ⟨146, true, (63201/200000)⟩⟩, ⟨.polynomial 62, [36, 58, 15], ⟨469, true, (20049/62500)⟩⟩, ⟨.polynomial 40, [6, 55], ⟨59, true, (69067/500000)⟩⟩, ⟨.polynomial 41, [10, 12], ⟨378, true, (35041/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [56, 73, 83, 88, 11, 79, 0], ⟨368, true, (73631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 5, 34, 87, 26, 71, 65], ⟨468, true, (28317/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [55, 70, 28, 14, 27, 72, 66], ⟨478, true, (99257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [55, 2, 85, 89, 56, 34], ⟨356, false, (524861/1000000)⟩⟩]
def state14 : List Endpoint := [⟨356, false, (524861/1000000)⟩, ⟨478, true, (99257/1000000)⟩, ⟨468, true, (28317/250000)⟩, ⟨368, true, (73631/500000)⟩, ⟨378, true, (35041/250000)⟩, ⟨59, true, (69067/500000)⟩, ⟨469, true, (20049/62500)⟩, ⟨146, true, (63201/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 3, 86, 90, 89, 20, 1], ⟨467, true, (4089/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [55, 70, 31, 90, 87, 3, 39], ⟨678, true, (127019/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [55, 68, 43, 91, 20, 35, 12], ⟨278, true, (158309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [56, 69, 44, 92, 18, 77, 37], ⟨378, true, (143841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [54, 11, 82, 40, 16, 71, 68], ⟨569, true, (12183/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [54, 11, 81, 41, 98, 44, 93], ⟨16, true, (30203/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [55, 71, 15, 37, 99, 45, 94], ⟨17, true, (186803/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [55, 2, 83, 87, 20, 88], ⟨246, true, (133241/1000000)⟩⟩]
def state15 : List Endpoint := [⟨246, true, (133241/1000000)⟩, ⟨17, true, (186803/1000000)⟩, ⟨16, true, (30203/250000)⟩, ⟨569, true, (12183/62500)⟩, ⟨378, true, (143841/1000000)⟩, ⟨278, true, (158309/1000000)⟩, ⟨678, true, (127019/1000000)⟩, ⟨467, true, (4089/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [56, 3, 84, 88, 58, 78, 36], ⟨146, false, (60447/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 72, 34, 81, 100, 46], ⟨57, true, (155887/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 33, 9, 76, 92, 2], ⟨247, true, (27573/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [53, 9, 73, 74, 25, 95, 94], ⟨237, true, (14207/100000)⟩⟩, ⟨.polynomial 45, [102, 6, 83], ⟨13, true, (76703/250000)⟩⟩, ⟨.polynomial 46, [103, 99, 16], ⟨38, true, (166631/500000)⟩⟩, ⟨.polynomial 47, [103, 7, 80], ⟨14, true, (372803/1000000)⟩⟩, ⟨.polynomial 48, [3, 94, 87], ⟨235, true, (32807/100000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (32807/100000)⟩, ⟨14, true, (372803/1000000)⟩, ⟨38, true, (166631/500000)⟩, ⟨13, true, (76703/250000)⟩, ⟨237, true, (14207/100000)⟩, ⟨247, true, (27573/200000)⟩, ⟨57, true, (155887/1000000)⟩, ⟨146, false, (60447/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨235, true, (32807/100000)⟩, ⟨14, true, (372803/1000000)⟩, ⟨38, true, (166631/500000)⟩, ⟨13, true, (76703/250000)⟩, ⟨237, true, (14207/100000)⟩, ⟨247, true, (27573/200000)⟩, ⟨57, true, (155887/1000000)⟩, ⟨146, false, (60447/100000)⟩, ⟨17, true, (186803/1000000)⟩, ⟨569, true, (12183/62500)⟩, ⟨378, true, (143841/1000000)⟩, ⟨278, true, (158309/1000000)⟩, ⟨678, true, (127019/1000000)⟩, ⟨467, true, (4089/40000)⟩, ⟨478, true, (99257/1000000)⟩, ⟨368, true, (73631/500000)⟩, ⟨59, true, (69067/500000)⟩, ⟨279, true, (313667/1000000)⟩, ⟨127, true, (38611/125000)⟩, ⟨28, true, (73491/250000)⟩, ⟨149, true, (104267/1000000)⟩, ⟨48, true, (14917/100000)⟩, ⟨489, true, (13521/125000)⟩, ⟨248, true, (479/5000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨128, false, (4575155721107/5500000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨58, false, (198843149441/250000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74304677743/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 21, 25, 27, 34, 44, 45, 48, 49, 53, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [5, 62, 52], ⟨245, true, (64773/200000)⟩⟩, ⟨.polynomial 50, [63, 12, 46], ⟨258, true, (344309/1000000)⟩⟩, ⟨.polynomial 51, [65, 61, 11], ⟨259, true, (5952/15625)⟩⟩, ⟨.polynomial 54, [49, 48, 15], ⟨568, true, (313019/1000000)⟩⟩, ⟨.polynomial 55, [7, 25, 6, 5, 45], ⟨18, true, (222559/1000000)⟩⟩, ⟨.polynomial 56, [79, 76, 8, 21, 43], ⟨15, true, (68153/500000)⟩⟩, ⟨.polynomial 2, [74, 29, 72, 71, 36], ⟨234, true, (2743/25000)⟩⟩, ⟨.polynomial 3, [6, 66, 71, 70, 38], ⟨246, true, (3339/25000)⟩⟩]
def state17 : List Endpoint := [⟨246, true, (3339/25000)⟩, ⟨234, true, (2743/25000)⟩, ⟨15, true, (68153/500000)⟩, ⟨18, true, (222559/1000000)⟩, ⟨568, true, (313019/1000000)⟩, ⟨259, true, (5952/15625)⟩, ⟨258, true, (344309/1000000)⟩, ⟨245, true, (64773/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 4, [82, 65, 10, 66, 49], ⟨358, true, (19569/125000)⟩⟩, ⟨.polynomial 57, [12, 0, 11, 65, 49], ⟨138, true, (66631/250000)⟩⟩, ⟨.polynomial 6, [3, 32, 74, 67, 39], ⟨248, true, (95933/1000000)⟩⟩, ⟨.polynomial 7, [0, 61, 75, 62, 45], ⟨489, true, (54093/500000)⟩⟩, ⟨.polynomial 58, [77, 25, 4, 61, 19], ⟨247, true, (68957/500000)⟩⟩, ⟨.polynomial 9, [89, 33, 84, 78, 49], ⟨129, true, (25161/250000)⟩⟩, ⟨.polynomial 11, [16, 65, 39, 71, 42], ⟨48, true, (30131/200000)⟩⟩, ⟨.polynomial 12, [79, 62, 1, 65, 46], ⟨149, true, (10427/100000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (10427/100000)⟩, ⟨48, true, (30131/200000)⟩, ⟨129, true, (25161/250000)⟩, ⟨247, true, (68957/500000)⟩, ⟨489, true, (54093/500000)⟩, ⟨248, true, (95933/1000000)⟩, ⟨138, true, (66631/250000)⟩, ⟨358, true, (19569/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [79, 18, 12, 93, 14, 89, 56], ⟨268, true, (110351/1000000)⟩⟩, ⟨.polynomial 59, [84, 44, 77, 19, 21, 86, 59], ⟨367, true, (117077/1000000)⟩⟩, ⟨.polynomial 63, [2, 37, 4, 3, 82, 13, 51], ⟨89, true, (231651/1000000)⟩⟩, ⟨.polynomial 60, [80, 46, 79, 14, 37, 88, 61], ⟨167, true, (127673/1000000)⟩⟩, ⟨.polynomial 18, [80, 1, 37, 89, 79, 47, 62], ⟨679, true, (130293/1000000)⟩⟩, ⟨.polynomial 23, [95, 35, 12, 93, 23, 73, 56], ⟨347, true, (71939/500000)⟩⟩, ⟨.polynomial 25, [78, 91, 16, 37, 25, 18, 62], ⟨168, true, (197403/1000000)⟩⟩, ⟨.polynomial 27, [98, 92, 6], ⟨28, true, (296351/1000000)⟩⟩]
def state19 : List Endpoint := [⟨28, true, (296351/1000000)⟩, ⟨168, true, (197403/1000000)⟩, ⟨347, true, (71939/500000)⟩, ⟨679, true, (130293/1000000)⟩, ⟨167, true, (127673/1000000)⟩, ⟨89, true, (231651/1000000)⟩, ⟨367, true, (117077/1000000)⟩, ⟨268, true, (110351/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [97, 94, 6], ⟨37, true, (303077/1000000)⟩⟩, ⟨.polynomial 33, [12, 87, 77], ⟨245, true, (161957/500000)⟩⟩, ⟨.polynomial 61, [87, 86, 6], ⟨127, true, (313673/1000000)⟩⟩, ⟨.polynomial 35, [88, 10, 4], ⟨128, true, (200377/500000)⟩⟩, ⟨.polynomial 36, [88, 87, 7], ⟨279, true, (316293/1000000)⟩⟩, ⟨.polynomial 37, [84, 11, 75], ⟨356, true, (303077/1000000)⟩⟩, ⟨.polynomial 38, [79, 43, 10], ⟨146, true, (161449/500000)⟩⟩, ⟨.polynomial 62, [44, 79, 10], ⟨469, true, (162759/500000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (162759/500000)⟩, ⟨146, true, (161449/500000)⟩, ⟨356, true, (303077/1000000)⟩, ⟨279, true, (316293/1000000)⟩, ⟨128, true, (200377/500000)⟩, ⟨127, true, (313673/1000000)⟩, ⟨245, true, (161957/500000)⟩, ⟨37, true, (303077/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [29, 76], ⟨59, true, (141503/1000000)⟩⟩, ⟨.polynomial 64, [33, 67], ⟨234, true, (110303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [77, 94, 104, 109, 36, 100, 44], ⟨368, true, (14889/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 5, 59, 108, 20, 92, 86], ⟨468, true, (113931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 91, 42, 11, 21, 93, 87], ⟨478, true, (49711/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 2, 106, 110, 77, 28], ⟨356, false, (131149/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 3, 107, 111, 110, 16, 1], ⟨467, true, (51367/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [76, 91, 45, 111, 108, 3, 35], ⟨678, true, (128009/1000000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (128009/1000000)⟩, ⟨467, true, (51367/500000)⟩, ⟨356, false, (131149/250000)⟩, ⟨478, true, (49711/500000)⟩, ⟨468, true, (113931/1000000)⟩, ⟨368, true, (14889/100000)⟩, ⟨234, true, (110303/1000000)⟩, ⟨59, true, (141503/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨678, true, (128009/1000000)⟩, ⟨467, true, (51367/500000)⟩, ⟨356, false, (131149/250000)⟩, ⟨478, true, (49711/500000)⟩, ⟨368, true, (14889/100000)⟩, ⟨234, true, (110303/1000000)⟩, ⟨59, true, (141503/1000000)⟩, ⟨469, true, (162759/500000)⟩, ⟨146, true, (161449/500000)⟩, ⟨279, true, (316293/1000000)⟩, ⟨128, true, (200377/500000)⟩, ⟨127, true, (313673/1000000)⟩, ⟨245, true, (161957/500000)⟩, ⟨28, true, (296351/1000000)⟩, ⟨167, true, (127673/1000000)⟩, ⟨367, true, (117077/1000000)⟩, ⟨149, true, (10427/100000)⟩, ⟨48, true, (30131/200000)⟩, ⟨129, true, (25161/250000)⟩, ⟨247, true, (68957/500000)⟩, ⟨489, true, (54093/500000)⟩, ⟨248, true, (95933/1000000)⟩, ⟨138, true, (66631/250000)⟩, ⟨246, true, (3339/25000)⟩, ⟨259, true, (5952/15625)⟩, ⟨235, true, (32807/100000)⟩, ⟨14, true, (372803/1000000)⟩, ⟨38, true, (166631/500000)⟩, ⟨17, true, (186803/1000000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (74304677743/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 20, 22, 24, 25, 26, 27, 28, 29, 30, 32, 37, 40, 41, 42, 48, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [39, 52, 28, 74, 13, 21, 10], ⟨278, true, (9977/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [40, 53, 29, 75, 28, 61, 23], ⟨378, true, (145169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 10, 66, 25, 26, 55, 52], ⟨569, true, (200539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [39, 10, 65, 26, 81, 29, 76], ⟨16, true, (4911/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 55, 13, 23, 82, 30, 77], ⟨17, true, (194267/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [40, 2, 67, 71, 17, 72], ⟨246, true, (66783/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [41, 3, 68, 72, 43, 62, 22], ⟨146, false, (604469/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 56, 22, 65, 83, 36], ⟨57, true, (77983/500000)⟩⟩]
def state22 : List Endpoint := [⟨57, true, (77983/500000)⟩, ⟨146, false, (604469/1000000)⟩, ⟨246, true, (66783/500000)⟩, ⟨17, true, (194267/1000000)⟩, ⟨16, true, (4911/40000)⟩, ⟨569, true, (200539/1000000)⟩, ⟨378, true, (145169/1000000)⟩, ⟨278, true, (9977/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 22, 9, 60, 76, 2], ⟨247, true, (277/2000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [40, 9, 57, 58, 34, 79, 78], ⟨237, true, (28597/200000)⟩⟩, ⟨.polynomial 45, [85, 6, 67], ⟨13, true, (12351/40000)⟩⟩, ⟨.polynomial 46, [86, 82, 15], ⟨38, true, (33489/100000)⟩⟩, ⟨.polynomial 47, [86, 7, 64], ⟨14, true, (380267/1000000)⟩⟩, ⟨.polynomial 48, [3, 78, 71], ⟨235, true, (65797/200000)⟩⟩, ⟨.polynomial 49, [5, 79, 69], ⟨245, true, (649/2000)⟩⟩, ⟨.polynomial 50, [80, 14, 63], ⟨258, true, (10801/31250)⟩⟩]
def state23 : List Endpoint := [⟨258, true, (10801/31250)⟩, ⟨245, true, (649/2000)⟩, ⟨235, true, (65797/200000)⟩, ⟨14, true, (380267/1000000)⟩, ⟨38, true, (33489/100000)⟩, ⟨13, true, (12351/40000)⟩, ⟨237, true, (28597/200000)⟩, ⟨247, true, (277/2000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [82, 78, 13], ⟨259, true, (386539/1000000)⟩⟩, ⟨.polynomial 54, [66, 65, 17], ⟨568, true, (314009/1000000)⟩⟩, ⟨.polynomial 55, [7, 35, 6, 5, 62], ⟨18, true, (22761/100000)⟩⟩, ⟨.polynomial 56, [95, 92, 8, 25, 60], ⟨15, true, (68989/500000)⟩⟩, ⟨.polynomial 3, [5, 82, 87, 86, 55], ⟨246, true, (133643/1000000)⟩⟩, ⟨.polynomial 4, [97, 81, 9, 82, 65], ⟨358, true, (19613/125000)⟩⟩, ⟨.polynomial 57, [11, 0, 10, 81, 65], ⟨138, true, (268043/1000000)⟩⟩, ⟨.polynomial 6, [28, 43, 90, 83, 57], ⟨248, true, (19203/200000)⟩⟩]
def state24 : List Endpoint := [⟨248, true, (19203/200000)⟩, ⟨138, true, (268043/1000000)⟩, ⟨358, true, (19613/125000)⟩, ⟨246, true, (133643/1000000)⟩, ⟨15, true, (68989/500000)⟩, ⟨18, true, (22761/100000)⟩, ⟨568, true, (314009/1000000)⟩, ⟨259, true, (386539/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [0, 77, 91, 78, 62], ⟨489, true, (108197/1000000)⟩⟩, ⟨.polynomial 58, [93, 26, 4, 77, 18], ⟨247, true, (138511/1000000)⟩⟩, ⟨.polynomial 11, [14, 80, 56, 86, 59], ⟨48, true, (150989/1000000)⟩⟩, ⟨.polynomial 13, [93, 15, 9, 106, 11, 102, 70], ⟨268, true, (11079/100000)⟩⟩, ⟨.polynomial 59, [98, 60, 91, 16, 18, 99, 73], ⟨367, true, (117557/1000000)⟩⟩, ⟨.polynomial 63, [45, 42, 47, 2, 96, 10, 66], ⟨89, true, (3688/15625)⟩⟩, ⟨.polynomial 60, [94, 62, 93, 11, 41, 101, 75], ⟨167, true, (129531/1000000)⟩⟩, ⟨.polynomial 18, [94, 1, 40, 102, 93, 63, 76], ⟨679, true, (4113/31250)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (4113/31250)⟩, ⟨167, true, (129531/1000000)⟩, ⟨89, true, (3688/15625)⟩, ⟨367, true, (117557/1000000)⟩, ⟨268, true, (11079/100000)⟩, ⟨48, true, (150989/1000000)⟩, ⟨247, true, (138511/1000000)⟩, ⟨489, true, (108197/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨679, true, (4113/31250)⟩, ⟨167, true, (129531/1000000)⟩, ⟨367, true, (117557/1000000)⟩, ⟨268, true, (11079/100000)⟩, ⟨48, true, (150989/1000000)⟩, ⟨247, true, (138511/1000000)⟩, ⟨489, true, (108197/1000000)⟩, ⟨248, true, (19203/200000)⟩, ⟨138, true, (268043/1000000)⟩, ⟨358, true, (19613/125000)⟩, ⟨246, true, (133643/1000000)⟩, ⟨15, true, (68989/500000)⟩, ⟨568, true, (314009/1000000)⟩, ⟨259, true, (386539/1000000)⟩, ⟨235, true, (65797/200000)⟩, ⟨14, true, (380267/1000000)⟩, ⟨38, true, (33489/100000)⟩, ⟨13, true, (12351/40000)⟩, ⟨57, true, (77983/500000)⟩, ⟨146, false, (604469/1000000)⟩, ⟨17, true, (194267/1000000)⟩, ⟨378, true, (145169/1000000)⟩, ⟨467, true, (51367/500000)⟩, ⟨478, true, (49711/500000)⟩, ⟨368, true, (14889/100000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 24, 25, 27, 30, 33, 35, 36, 48, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 25, [56, 68, 11, 24, 17, 12, 41], ⟨168, true, (199069/1000000)⟩⟩, ⟨.polynomial 27, [75, 69, 4], ⟨28, true, (29679/100000)⟩⟩, ⟨.polynomial 29, [74, 71, 4], ⟨37, true, (303557/1000000)⟩⟩, ⟨.polynomial 33, [8, 65, 56], ⟨245, true, (324511/1000000)⟩⟩, ⟨.polynomial 61, [65, 64, 5], ⟨127, true, (315531/1000000)⟩⟩, ⟨.polynomial 35, [66, 8, 4], ⟨128, true, (402859/1000000)⟩⟩, ⟨.polynomial 36, [66, 65, 6], ⟨279, true, (19851/62500)⟩⟩, ⟨.polynomial 37, [62, 9, 54], ⟨356, true, (303557/1000000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (303557/1000000)⟩, ⟨279, true, (19851/62500)⟩, ⟨128, true, (402859/1000000)⟩, ⟨127, true, (315531/1000000)⟩, ⟨245, true, (324511/1000000)⟩, ⟨37, true, (303557/1000000)⟩, ⟨28, true, (29679/100000)⟩, ⟨168, true, (199069/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 38, [58, 30, 9], ⟨146, true, (65053/200000)⟩⟩, ⟨.polynomial 62, [31, 58, 9], ⟨469, true, (6547/20000)⟩⟩, ⟨.polynomial 40, [23, 55], ⟨59, true, (35897/250000)⟩⟩, ⟨.polynomial 64, [25, 47], ⟨234, true, (110611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [56, 72, 81, 86, 28, 78, 33], ⟨368, true, (149457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 16, 81, 87, 84, 18, 36], ⟨467, true, (51403/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 6, 41, 86, 18, 71, 66], ⟨468, true, (22817/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 70, 33, 12, 19, 72, 67], ⟨478, true, (99459/1000000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (99459/1000000)⟩, ⟨468, true, (22817/200000)⟩, ⟨467, true, (51403/500000)⟩, ⟨368, true, (149457/1000000)⟩, ⟨234, true, (110611/1000000)⟩, ⟨59, true, (35897/250000)⟩, ⟨469, true, (6547/20000)⟩, ⟨146, true, (65053/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [56, 3, 84, 88, 57, 25], ⟨356, false, (65567/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [55, 70, 35, 88, 85, 2, 29], ⟨678, true, (128183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [55, 68, 38, 89, 16, 25, 12], ⟨278, true, (80007/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [56, 69, 39, 90, 35, 76, 27], ⟨378, true, (72783/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 11, 81, 30, 33, 71, 68], ⟨569, true, (101719/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [55, 11, 80, 31, 96, 36, 91], ⟨16, true, (12357/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 71, 15, 27, 97, 37, 92], ⟨17, true, (197403/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [56, 2, 82, 86, 19, 87], ⟨246, true, (26729/200000)⟩⟩]
def state28 : List Endpoint := [⟨246, true, (26729/200000)⟩, ⟨17, true, (197403/1000000)⟩, ⟨16, true, (12357/100000)⟩, ⟨569, true, (101719/500000)⟩, ⟨378, true, (72783/500000)⟩, ⟨278, true, (80007/500000)⟩, ⟨678, true, (128183/1000000)⟩, ⟨356, false, (65567/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 71, 26, 79, 97, 51], ⟨57, true, (9749/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [44, 26, 11, 75, 90, 1], ⟨247, true, (69297/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [55, 8, 72, 73, 40, 93, 92], ⟨237, true, (8953/62500)⟩⟩, ⟨.polynomial 45, [99, 5, 81], ⟨13, true, (30957/100000)⟩⟩, ⟨.polynomial 46, [100, 96, 15], ⟨38, true, (335457/1000000)⟩⟩, ⟨.polynomial 47, [100, 6, 79], ⟨14, true, (383403/1000000)⟩⟩, ⟨.polynomial 48, [3, 92, 85], ⟨235, true, (10289/31250)⟩⟩, ⟨.polynomial 49, [5, 93, 84], ⟨245, true, (162297/500000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (162297/500000)⟩, ⟨235, true, (10289/31250)⟩, ⟨14, true, (383403/1000000)⟩, ⟨38, true, (335457/1000000)⟩, ⟨13, true, (30957/100000)⟩, ⟨237, true, (8953/62500)⟩, ⟨247, true, (69297/500000)⟩, ⟨57, true, (9749/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨245, true, (162297/500000)⟩, ⟨235, true, (10289/31250)⟩, ⟨14, true, (383403/1000000)⟩, ⟨38, true, (335457/1000000)⟩, ⟨13, true, (30957/100000)⟩, ⟨237, true, (8953/62500)⟩, ⟨57, true, (9749/62500)⟩, ⟨17, true, (197403/1000000)⟩, ⟨569, true, (101719/500000)⟩, ⟨378, true, (72783/500000)⟩, ⟨278, true, (80007/500000)⟩, ⟨678, true, (128183/1000000)⟩, ⟨478, true, (99459/1000000)⟩, ⟨467, true, (51403/500000)⟩, ⟨368, true, (149457/1000000)⟩, ⟨234, true, (110611/1000000)⟩, ⟨59, true, (35897/250000)⟩, ⟨279, true, (19851/62500)⟩, ⟨127, true, (315531/1000000)⟩, ⟨28, true, (29679/100000)⟩, ⟨48, true, (150989/1000000)⟩, ⟨489, true, (108197/1000000)⟩, ⟨146, false, (604469/1000000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 25, 27, 30, 36, 38, 51, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [60, 10, 44], ⟨258, true, (173007/500000)⟩⟩, ⟨.polynomial 51, [62, 58, 9], ⟨259, true, (194719/500000)⟩⟩, ⟨.polynomial 54, [47, 46, 13], ⟨568, true, (314183/1000000)⟩⟩, ⟨.polynomial 55, [7, 23, 6, 5, 43], ⟨18, true, (229561/1000000)⟩⟩, ⟨.polynomial 56, [75, 72, 8, 20, 41], ⟨15, true, (2171/15625)⟩⟩, ⟨.polynomial 3, [5, 62, 67, 66, 36], ⟨246, true, (16707/125000)⟩⟩, ⟨.polynomial 4, [77, 61, 9, 62, 46], ⟨358, true, (78513/500000)⟩⟩, ⟨.polynomial 57, [11, 0, 10, 61, 46], ⟨138, true, (268593/1000000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (268593/1000000)⟩, ⟨358, true, (78513/500000)⟩, ⟨246, true, (16707/125000)⟩, ⟨15, true, (2171/15625)⟩, ⟨18, true, (229561/1000000)⟩, ⟨568, true, (314183/1000000)⟩, ⟨259, true, (194719/500000)⟩, ⟨258, true, (173007/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 6, [23, 29, 70, 63, 38], ⟨248, true, (48029/500000)⟩⟩, ⟨.polynomial 7, [0, 58, 71, 59, 43], ⟨489, true, (108203/1000000)⟩⟩, ⟨.polynomial 58, [73, 23, 4, 58, 32], ⟨247, true, (34649/250000)⟩⟩, ⟨.polynomial 11, [14, 61, 37, 66, 40], ⟨48, true, (75553/500000)⟩⟩, ⟨.polynomial 13, [73, 15, 9, 86, 11, 82, 51], ⟨268, true, (22183/200000)⟩⟩, ⟨.polynomial 59, [78, 41, 71, 16, 18, 79, 54], ⟨367, true, (58857/500000)⟩⟩, ⟨.polynomial 63, [37, 33, 38, 2, 76, 10, 47], ⟨89, true, (47533/200000)⟩⟩, ⟨.polynomial 60, [74, 43, 73, 11, 33, 81, 56], ⟨167, true, (521/4000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (521/4000)⟩, ⟨89, true, (47533/200000)⟩, ⟨367, true, (58857/500000)⟩, ⟨268, true, (22183/200000)⟩, ⟨48, true, (75553/500000)⟩, ⟨247, true, (34649/250000)⟩, ⟨489, true, (108203/1000000)⟩, ⟨248, true, (48029/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 18, [74, 1, 33, 82, 73, 44, 57], ⟨679, true, (66087/500000)⟩⟩, ⟨.polynomial 25, [71, 83, 12, 31, 21, 14, 56], ⟨168, true, (199699/1000000)⟩⟩, ⟨.polynomial 27, [90, 84, 5], ⟨28, true, (59383/200000)⟩⟩, ⟨.polynomial 29, [89, 86, 5], ⟨37, true, (151857/500000)⟩⟩, ⟨.polynomial 61, [79, 78, 4], ⟨127, true, (253/800)⟩⟩, ⟨.polynomial 35, [80, 8, 3], ⟨128, true, (201807/500000)⟩⟩, ⟨.polynomial 36, [80, 79, 5], ⟨279, true, (159087/500000)⟩⟩, ⟨.polynomial 37, [76, 9, 68], ⟨356, true, (151857/500000)⟩⟩]
def state32 : List Endpoint := [⟨356, true, (151857/500000)⟩, ⟨279, true, (159087/500000)⟩, ⟨128, true, (201807/500000)⟩, ⟨127, true, (253/800)⟩, ⟨37, true, (151857/500000)⟩, ⟨28, true, (59383/200000)⟩, ⟨168, true, (199699/1000000)⟩, ⟨679, true, (66087/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [72, 37, 8], ⟨146, true, (40757/125000)⟩⟩, ⟨.polynomial 62, [38, 72, 8], ⟨469, true, (16399/50000)⟩⟩, ⟨.polynomial 40, [24, 69], ⟨59, true, (18083/125000)⟩⟩, ⟨.polynomial 64, [28, 61], ⟨234, true, (110699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [70, 86, 95, 100, 31, 92, 37], ⟨368, true, (74821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 16, 95, 101, 98, 18, 41], ⟨467, true, (102829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 6, 55, 100, 18, 85, 80], ⟨468, true, (114139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 84, 37, 11, 19, 86, 81], ⟨478, true, (6217/62500)⟩⟩]
def state33 : List Endpoint := [⟨478, true, (6217/62500)⟩, ⟨468, true, (114139/1000000)⟩, ⟨467, true, (102829/1000000)⟩, ⟨368, true, (74821/500000)⟩, ⟨234, true, (110699/1000000)⟩, ⟨59, true, (18083/125000)⟩, ⟨469, true, (16399/50000)⟩, ⟨146, true, (40757/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [70, 3, 98, 102, 71, 25], ⟨356, false, (104903/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [69, 84, 39, 102, 99, 2, 30], ⟨678, true, (128219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [69, 82, 41, 103, 15, 25, 12], ⟨278, true, (80079/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [70, 83, 42, 104, 38, 90, 27], ⟨378, true, (145707/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 11, 95, 30, 34, 85, 82], ⟨569, true, (128/625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [69, 11, 94, 31, 110, 39, 105], ⟨16, true, (123903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [70, 85, 15, 27, 111, 40, 106], ⟨17, true, (24841/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 84, 25, 92, 110, 64], ⟨57, true, (15599/100000)⟩⟩]
def state34 : List Endpoint := [⟨57, true, (15599/100000)⟩, ⟨17, true, (24841/125000)⟩, ⟨16, true, (123903/1000000)⟩, ⟨569, true, (128/625)⟩, ⟨378, true, (145707/1000000)⟩, ⟨278, true, (80079/500000)⟩, ⟨678, true, (128219/1000000)⟩, ⟨356, false, (104903/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨57, true, (15599/100000)⟩, ⟨17, true, (24841/125000)⟩, ⟨16, true, (123903/1000000)⟩, ⟨569, true, (128/625)⟩, ⟨378, true, (145707/1000000)⟩, ⟨278, true, (80079/500000)⟩, ⟨678, true, (128219/1000000)⟩, ⟨478, true, (6217/62500)⟩, ⟨467, true, (102829/1000000)⟩, ⟨368, true, (74821/500000)⟩, ⟨234, true, (110699/1000000)⟩, ⟨59, true, (18083/125000)⟩, ⟨279, true, (159087/500000)⟩, ⟨127, true, (253/800)⟩, ⟨28, true, (59383/200000)⟩, ⟨167, true, (521/4000)⟩, ⟨48, true, (75553/500000)⟩, ⟨489, true, (108203/1000000)⟩, ⟨246, true, (16707/125000)⟩, ⟨235, true, (10289/31250)⟩, ⟨146, false, (604469/1000000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 17, 19, 21, 24, 28, 30, 34, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [20, 15, 8, 46, 61, 18], ⟨247, true, (138623/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [26, 7, 43, 44, 20, 64, 63], ⟨237, true, (71659/500000)⟩⟩, ⟨.polynomial 45, [70, 4, 52], ⟨13, true, (309903/1000000)⟩⟩, ⟨.polynomial 46, [71, 67, 12], ⟨38, true, (167821/500000)⟩⟩, ⟨.polynomial 47, [71, 5, 50], ⟨14, true, (48091/125000)⟩⟩, ⟨.polynomial 48, [3, 63, 56], ⟨235, true, (164659/500000)⟩⟩, ⟨.polynomial 49, [5, 64, 55], ⟨245, true, (324623/1000000)⟩⟩, ⟨.polynomial 50, [65, 12, 49], ⟨258, true, (173079/500000)⟩⟩]
def state35 : List Endpoint := [⟨258, true, (173079/500000)⟩, ⟨245, true, (324623/1000000)⟩, ⟨235, true, (164659/500000)⟩, ⟨14, true, (48091/125000)⟩, ⟨38, true, (167821/500000)⟩, ⟨13, true, (309903/1000000)⟩, ⟨237, true, (71659/500000)⟩, ⟨247, true, (138623/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [67, 63, 11], ⟨259, true, (977/2500)⟩⟩, ⟨.polynomial 54, [52, 51, 15], ⟨568, true, (314219/1000000)⟩⟩, ⟨.polynomial 55, [7, 26, 6, 5, 48], ⟨18, true, (4607/20000)⟩⟩, ⟨.polynomial 56, [80, 77, 8, 22, 46], ⟨15, true, (13943/100000)⟩⟩, ⟨.polynomial 3, [5, 67, 72, 71, 41], ⟨246, true, (6683/50000)⟩⟩, ⟨.polynomial 4, [82, 66, 9, 67, 51], ⟨358, true, (78533/500000)⟩⟩, ⟨.polynomial 57, [11, 0, 10, 66, 51], ⟨138, true, (268787/1000000)⟩⟩, ⟨.polynomial 6, [25, 32, 75, 68, 43], ⟨248, true, (96071/1000000)⟩⟩]
def state36 : List Endpoint := [⟨248, true, (96071/1000000)⟩, ⟨138, true, (268787/1000000)⟩, ⟨358, true, (78533/500000)⟩, ⟨246, true, (6683/50000)⟩, ⟨15, true, (13943/100000)⟩, ⟨18, true, (4607/20000)⟩, ⟨568, true, (314219/1000000)⟩, ⟨259, true, (977/2500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 7, [0, 63, 76, 64, 48], ⟨489, true, (21641/200000)⟩⟩, ⟨.polynomial 11, [13, 65, 41, 70, 44], ⟨48, true, (18893/125000)⟩⟩, ⟨.polynomial 13, [77, 14, 8, 90, 10, 86, 55], ⟨268, true, (27739/250000)⟩⟩, ⟨.polynomial 59, [82, 45, 75, 15, 17, 83, 58], ⟨367, true, (58881/500000)⟩⟩, ⟨.polynomial 63, [41, 34, 42, 2, 80, 9, 51], ⟨89, true, (119159/500000)⟩⟩, ⟨.polynomial 60, [78, 47, 77, 10, 34, 85, 60], ⟨167, true, (26107/200000)⟩⟩, ⟨.polynomial 18, [78, 1, 34, 86, 77, 48, 61], ⟨679, true, (132403/1000000)⟩⟩, ⟨.polynomial 25, [75, 87, 11, 32, 20, 13, 60], ⟨168, true, (49989/250000)⟩⟩]
def state37 : List Endpoint := [⟨168, true, (49989/250000)⟩, ⟨679, true, (132403/1000000)⟩, ⟨167, true, (26107/200000)⟩, ⟨89, true, (119159/500000)⟩, ⟨367, true, (58881/500000)⟩, ⟨268, true, (27739/250000)⟩, ⟨48, true, (18893/125000)⟩, ⟨489, true, (21641/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 27, [94, 88, 5], ⟨28, true, (74239/250000)⟩⟩, ⟨.polynomial 29, [93, 90, 5], ⟨37, true, (151881/500000)⟩⟩, ⟨.polynomial 61, [83, 82, 4], ⟨127, true, (63307/200000)⟩⟩, ⟨.polynomial 35, [84, 8, 3], ⟨128, true, (50489/125000)⟩⟩, ⟨.polynomial 36, [84, 83, 5], ⟨279, true, (318403/1000000)⟩⟩, ⟨.polynomial 37, [80, 9, 72], ⟨356, true, (151881/500000)⟩⟩, ⟨.polynomial 38, [76, 38, 8], ⟨146, true, (81591/250000)⟩⟩, ⟨.polynomial 62, [39, 76, 8], ⟨469, true, (41029/125000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (41029/125000)⟩, ⟨146, true, (81591/250000)⟩, ⟨356, true, (151881/500000)⟩, ⟨279, true, (318403/1000000)⟩, ⟨128, true, (50489/125000)⟩, ⟨127, true, (63307/200000)⟩, ⟨37, true, (151881/500000)⟩, ⟨28, true, (74239/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 40, [23, 73], ⟨59, true, (14517/100000)⟩⟩, ⟨.polynomial 64, [27, 65], ⟨234, true, (110723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [74, 90, 99, 104, 30, 96, 38], ⟨368, true, (29941/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 16, 99, 105, 102, 34, 42], ⟨467, true, (102837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 6, 59, 104, 18, 89, 84], ⟨468, true, (28539/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 88, 37, 11, 19, 90, 85], ⟨478, true, (99477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 3, 102, 106, 75, 24], ⟨356, false, (131127/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [73, 88, 39, 106, 103, 2, 29], ⟨678, true, (32057/250000)⟩⟩]
def state39 : List Endpoint := [⟨678, true, (32057/250000)⟩, ⟨356, false, (131127/250000)⟩, ⟨478, true, (99477/1000000)⟩, ⟨468, true, (28539/250000)⟩, ⟨467, true, (102837/1000000)⟩, ⟨368, true, (29941/200000)⟩, ⟨234, true, (110723/1000000)⟩, ⟨59, true, (14517/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨678, true, (32057/250000)⟩, ⟨356, false, (131127/250000)⟩, ⟨478, true, (99477/1000000)⟩, ⟨467, true, (102837/1000000)⟩, ⟨368, true, (29941/200000)⟩, ⟨234, true, (110723/1000000)⟩, ⟨59, true, (14517/100000)⟩, ⟨469, true, (41029/125000)⟩, ⟨146, true, (81591/250000)⟩, ⟨279, true, (318403/1000000)⟩, ⟨128, true, (50489/125000)⟩, ⟨127, true, (63307/200000)⟩, ⟨28, true, (74239/250000)⟩, ⟨167, true, (26107/200000)⟩, ⟨367, true, (58881/500000)⟩, ⟨48, true, (18893/125000)⟩, ⟨489, true, (21641/200000)⟩, ⟨248, true, (96071/1000000)⟩, ⟨138, true, (268787/1000000)⟩, ⟨246, true, (6683/50000)⟩, ⟨259, true, (977/2500)⟩, ⟨235, true, (164659/500000)⟩, ⟨14, true, (48091/125000)⟩, ⟨38, true, (167821/500000)⟩, ⟨247, true, (138623/1000000)⟩, ⟨17, true, (24841/125000)⟩, ⟨146, false, (604469/1000000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨259, false, (708753/1000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 20, 22, 23, 24, 25, 27, 31, 34, 35, 36, 39, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [39, 52, 25, 73, 12, 17, 10], ⟨278, true, (16021/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [40, 53, 26, 74, 24, 60, 19], ⟨378, true, (29151/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 10, 65, 21, 22, 55, 52], ⟨569, true, (10271/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [39, 10, 64, 22, 80, 25, 75], ⟨16, true, (31011/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 55, 13, 28, 81, 26, 76], ⟨17, true, (199287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 54, 19, 62, 80, 34], ⟨57, true, (19499/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [32, 19, 9, 58, 73, 25], ⟨247, true, (17329/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [38, 7, 55, 56, 28, 76, 75], ⟨237, true, (143337/1000000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (143337/1000000)⟩, ⟨247, true, (17329/125000)⟩, ⟨57, true, (19499/125000)⟩, ⟨17, true, (199287/1000000)⟩, ⟨16, true, (31011/250000)⟩, ⟨569, true, (10271/50000)⟩, ⟨378, true, (29151/200000)⟩, ⟨278, true, (16021/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 45, [82, 4, 64], ⟨13, true, (77511/250000)⟩⟩, ⟨.polynomial 46, [83, 79, 13], ⟨38, true, (67141/200000)⟩⟩, ⟨.polynomial 47, [83, 5, 62], ⟨14, true, (385287/1000000)⟩⟩, ⟨.polynomial 48, [3, 75, 68], ⟨235, true, (329337/1000000)⟩⟩, ⟨.polynomial 49, [5, 76, 67], ⟨245, true, (40579/125000)⟩⟩, ⟨.polynomial 50, [77, 12, 61], ⟨258, true, (34621/100000)⟩⟩, ⟨.polynomial 51, [79, 75, 11], ⟨259, true, (19571/50000)⟩⟩, ⟨.polynomial 54, [64, 63, 15], ⟨568, true, (78557/250000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (78557/250000)⟩, ⟨259, true, (19571/50000)⟩, ⟨258, true, (34621/100000)⟩, ⟨245, true, (40579/125000)⟩, ⟨235, true, (329337/1000000)⟩, ⟨14, true, (385287/1000000)⟩, ⟨38, true, (67141/200000)⟩, ⟨13, true, (77511/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [7, 31, 6, 5, 60], ⟨18, true, (23067/100000)⟩⟩, ⟨.polynomial 56, [92, 89, 8, 23, 58], ⟨15, true, (17457/125000)⟩⟩, ⟨.polynomial 3, [5, 79, 84, 83, 53], ⟨246, true, (133661/1000000)⟩⟩, ⟨.polynomial 4, [94, 78, 9, 79, 63], ⟨358, true, (3927/25000)⟩⟩, ⟨.polynomial 57, [11, 0, 10, 78, 63], ⟨138, true, (134429/500000)⟩⟩, ⟨.polynomial 6, [26, 37, 87, 80, 55], ⟨248, true, (48037/500000)⟩⟩, ⟨.polynomial 58, [89, 25, 3, 74, 48], ⟨247, true, (138633/1000000)⟩⟩, ⟨.polynomial 11, [13, 77, 53, 82, 56], ⟨48, true, (151157/1000000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (151157/1000000)⟩, ⟨247, true, (138633/1000000)⟩, ⟨248, true, (48037/500000)⟩, ⟨138, true, (134429/500000)⟩, ⟨358, true, (3927/25000)⟩, ⟨246, true, (133661/1000000)⟩, ⟨15, true, (17457/125000)⟩, ⟨18, true, (23067/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 13, [89, 14, 8, 102, 10, 98, 67], ⟨268, true, (11097/100000)⟩⟩, ⟨.polynomial 59, [94, 57, 87, 15, 17, 95, 70], ⟨367, true, (58889/500000)⟩⟩, ⟨.polynomial 63, [53, 38, 54, 2, 92, 9, 63], ⟨89, true, (238581/1000000)⟩⟩, ⟨.polynomial 60, [90, 59, 89, 10, 38, 97, 72], ⟨167, true, (130649/1000000)⟩⟩, ⟨.polynomial 18, [90, 1, 37, 98, 89, 60, 73], ⟨679, true, (8281/62500)⟩⟩, ⟨.polynomial 25, [87, 99, 11, 33, 20, 13, 72], ⟨168, true, (200063/1000000)⟩⟩, ⟨.polynomial 27, [106, 100, 5], ⟨28, true, (29697/100000)⟩⟩, ⟨.polynomial 29, [105, 102, 5], ⟨37, true, (151889/500000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (151889/500000)⟩, ⟨28, true, (29697/100000)⟩, ⟨168, true, (200063/1000000)⟩, ⟨679, true, (8281/62500)⟩, ⟨167, true, (130649/1000000)⟩, ⟨89, true, (238581/1000000)⟩, ⟨367, true, (58889/500000)⟩, ⟨268, true, (11097/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨37, true, (151889/500000)⟩, ⟨28, true, (29697/100000)⟩, ⟨168, true, (200063/1000000)⟩, ⟨679, true, (8281/62500)⟩, ⟨167, true, (130649/1000000)⟩, ⟨367, true, (58889/500000)⟩, ⟨268, true, (11097/100000)⟩, ⟨48, true, (151157/1000000)⟩, ⟨247, true, (138633/1000000)⟩, ⟨248, true, (48037/500000)⟩, ⟨138, true, (134429/500000)⟩, ⟨358, true, (3927/25000)⟩, ⟨246, true, (133661/1000000)⟩, ⟨568, true, (78557/250000)⟩, ⟨259, true, (19571/50000)⟩, ⟨235, true, (329337/1000000)⟩, ⟨14, true, (385287/1000000)⟩, ⟨38, true, (67141/200000)⟩, ⟨57, true, (19499/125000)⟩, ⟨17, true, (199287/1000000)⟩, ⟨378, true, (29151/200000)⟩, ⟨478, true, (99477/1000000)⟩, ⟨467, true, (102837/1000000)⟩, ⟨489, true, (21641/200000)⟩, ⟨146, false, (604469/1000000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨245, false, (679047701479/1000000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨39, false, (784430097851/1000000000000)⟩, ⟨38, false, (1204384403771/2200000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨25, false, (128597008587/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (165169/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 26, 27, 30, 34, 35, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 61, [60, 59, 4], ⟨127, true, (316649/1000000)⟩⟩, ⟨.polynomial 35, [61, 7, 3], ⟨128, true, (404033/1000000)⟩⟩, ⟨.polynomial 36, [61, 60, 5], ⟨279, true, (9953/31250)⟩⟩, ⟨.polynomial 37, [57, 8, 49], ⟨356, true, (151889/500000)⟩⟩, ⟨.polynomial 38, [53, 26, 8], ⟨146, true, (163243/500000)⟩⟩, ⟨.polynomial 62, [27, 53, 8], ⟨469, true, (328333/1000000)⟩⟩, ⟨.polynomial 40, [20, 50], ⟨59, true, (145401/1000000)⟩⟩, ⟨.polynomial 64, [22, 42], ⟨234, true, (110729/1000000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (110729/1000000)⟩, ⟨59, true, (145401/1000000)⟩, ⟨469, true, (328333/1000000)⟩, ⟨146, true, (163243/500000)⟩, ⟨356, true, (151889/500000)⟩, ⟨279, true, (9953/31250)⟩, ⟨128, true, (404033/1000000)⟩, ⟨127, true, (316649/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [51, 67, 76, 81, 25, 73, 28], ⟨368, true, (74863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 15, 76, 82, 79, 17, 30], ⟨467, true, (102839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 6, 37, 81, 17, 66, 61], ⟨468, true, (57081/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 65, 29, 11, 18, 67, 62], ⟨478, true, (49739/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [51, 3, 79, 83, 52, 23], ⟨356, false, (262253/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [50, 65, 31, 83, 80, 2, 26], ⟨678, true, (128231/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [50, 63, 33, 84, 15, 23, 12], ⟨278, true, (160229/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [51, 64, 34, 85, 32, 71, 25], ⟨378, true, (145771/1000000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (145771/1000000)⟩, ⟨278, true, (160229/1000000)⟩, ⟨678, true, (128231/1000000)⟩, ⟨356, false, (262253/500000)⟩, ⟨478, true, (49739/500000)⟩, ⟨468, true, (57081/500000)⟩, ⟨467, true, (102839/1000000)⟩, ⟨368, true, (74863/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 11, 76, 28, 30, 66, 63], ⟨569, true, (3214/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 11, 75, 29, 91, 33, 86], ⟨16, true, (15513/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 66, 15, 26, 92, 34, 87], ⟨17, true, (99761/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 65, 24, 73, 91, 46], ⟨57, true, (155993/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [44, 24, 10, 69, 84, 32], ⟨247, true, (27727/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [50, 7, 66, 67, 36, 87, 86], ⟨237, true, (71671/500000)⟩⟩, ⟨.polynomial 45, [93, 4, 75], ⟨13, true, (38763/125000)⟩⟩, ⟨.polynomial 46, [94, 90, 14], ⟨38, true, (167863/500000)⟩⟩]
def state46 : List Endpoint := [⟨38, true, (167863/500000)⟩, ⟨13, true, (38763/125000)⟩, ⟨237, true, (71671/500000)⟩, ⟨247, true, (27727/200000)⟩, ⟨57, true, (155993/1000000)⟩, ⟨17, true, (99761/500000)⟩, ⟨16, true, (15513/125000)⟩, ⟨569, true, (3214/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 47, [94, 5, 73], ⟨14, true, (192761/500000)⟩⟩, ⟨.polynomial 48, [3, 86, 79], ⟨235, true, (164671/500000)⟩⟩, ⟨.polynomial 50, [87, 11, 71], ⟨258, true, (346229/1000000)⟩⟩, ⟨.polynomial 51, [89, 85, 10], ⟨259, true, (24481/62500)⟩⟩, ⟨.polynomial 54, [74, 73, 14], ⟨568, true, (314231/1000000)⟩⟩, ⟨.polynomial 55, [6, 36, 5, 4, 70], ⟨18, true, (230801/1000000)⟩⟩, ⟨.polynomial 56, [102, 99, 7, 23, 68], ⟨15, true, (139759/1000000)⟩⟩, ⟨.polynomial 4, [103, 87, 7, 88, 72], ⟨358, true, (39271/250000)⟩⟩]
def state47 : List Endpoint := [⟨358, true, (39271/250000)⟩, ⟨15, true, (139759/1000000)⟩, ⟨18, true, (230801/1000000)⟩, ⟨568, true, (314231/1000000)⟩, ⟨259, true, (24481/62500)⟩, ⟨258, true, (346229/1000000)⟩, ⟨235, true, (164671/500000)⟩, ⟨14, true, (192761/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨358, true, (39271/250000)⟩, ⟨15, true, (139759/1000000)⟩, ⟨18, true, (230801/1000000)⟩, ⟨568, true, (314231/1000000)⟩, ⟨259, true, (24481/62500)⟩, ⟨258, true, (346229/1000000)⟩, ⟨235, true, (164671/500000)⟩, ⟨14, true, (192761/500000)⟩, ⟨38, true, (167863/500000)⟩, ⟨13, true, (38763/125000)⟩, ⟨237, true, (71671/500000)⟩, ⟨247, true, (27727/200000)⟩, ⟨57, true, (155993/1000000)⟩, ⟨17, true, (99761/500000)⟩, ⟨378, true, (145771/1000000)⟩, ⟨478, true, (49739/500000)⟩, ⟨467, true, (102839/1000000)⟩, ⟨368, true, (74863/500000)⟩, ⟨234, true, (110729/1000000)⟩, ⟨279, true, (9953/31250)⟩, ⟨127, true, (316649/1000000)⟩, ⟨28, true, (29697/100000)⟩, ⟨246, true, (133661/1000000)⟩, ⟨489, true, (21641/200000)⟩, ⟨146, false, (604469/1000000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨56, true, (185779/1000000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨349, false, (199122858369/250000000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨14, false, (368817/500000)⟩, ⟨45, false, (338833251853/500000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (523524141509/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 22, 23, 24, 29, 31, 33, 44, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [9, 0, 8, 51, 37], ⟨138, true, (67221/250000)⟩⟩, ⟨.polynomial 6, [19, 24, 59, 53, 33], ⟨248, true, (3843/40000)⟩⟩, ⟨.polynomial 11, [10, 49, 30, 54, 33], ⟨48, true, (151161/1000000)⟩⟩, ⟨.polynomial 13, [60, 11, 6, 73, 8, 69, 40], ⟨268, true, (55487/500000)⟩⟩, ⟨.polynomial 59, [65, 34, 58, 12, 14, 66, 43], ⟨367, true, (117783/1000000)⟩⟩, ⟨.polynomial 63, [30, 26, 31, 2, 63, 7, 39], ⟨89, true, (238689/1000000)⟩⟩, ⟨.polynomial 60, [61, 36, 60, 8, 26, 68, 45], ⟨167, true, (26139/200000)⟩⟩, ⟨.polynomial 18, [61, 1, 26, 69, 60, 37, 46], ⟨679, true, (66267/500000)⟩⟩]
def state48 : List Endpoint := [⟨679, true, (66267/500000)⟩, ⟨167, true, (26139/200000)⟩, ⟨89, true, (238689/1000000)⟩, ⟨367, true, (117783/1000000)⟩, ⟨268, true, (55487/500000)⟩, ⟨48, true, (151161/1000000)⟩, ⟨248, true, (3843/40000)⟩, ⟨138, true, (67221/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 25, [59, 70, 9, 25, 17, 11, 45], ⟨168, true, (200109/1000000)⟩⟩, ⟨.polynomial 27, [77, 71, 5], ⟨28, true, (148487/500000)⟩⟩, ⟨.polynomial 61, [65, 64, 3], ⟨127, true, (63339/200000)⟩⟩, ⟨.polynomial 35, [66, 7, 2], ⟨128, true, (404083/1000000)⟩⟩, ⟨.polynomial 36, [66, 65, 4], ⟨279, true, (159267/500000)⟩⟩, ⟨.polynomial 37, [63, 8, 55], ⟨356, true, (303783/1000000)⟩⟩, ⟨.polynomial 38, [59, 30, 7], ⟨146, true, (163267/500000)⟩⟩, ⟨.polynomial 62, [31, 59, 7], ⟨469, true, (328373/1000000)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (328373/1000000)⟩, ⟨146, true, (163267/500000)⟩, ⟨356, true, (303783/1000000)⟩, ⟨279, true, (159267/500000)⟩, ⟨128, true, (404083/1000000)⟩, ⟨127, true, (63339/200000)⟩, ⟨28, true, (148487/500000)⟩, ⟨168, true, (200109/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [56, 70, 79, 84, 24, 76, 30], ⟨368, true, (149733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 13, 79, 85, 82, 28, 32], ⟨467, true, (2571/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 4, 45, 84, 15, 70, 65], ⟨468, true, (114163/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [55, 67, 31, 84, 81, 0, 22], ⟨678, true, (16029/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [55, 65, 33, 85, 10, 18, 8], ⟨278, true, (160237/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [56, 66, 34, 86, 29, 73, 20], ⟨378, true, (145777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 7, 77, 44, 26, 68, 65], ⟨569, true, (205817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 7, 76, 45, 92, 30, 87], ⟨16, true, (124129/1000000)⟩⟩]
def state50 : List Endpoint := [⟨16, true, (124129/1000000)⟩, ⟨569, true, (205817/1000000)⟩, ⟨378, true, (145777/1000000)⟩, ⟨278, true, (160237/1000000)⟩, ⟨678, true, (16029/125000)⟩, ⟨468, true, (114163/1000000)⟩, ⟨467, true, (2571/25000)⟩, ⟨368, true, (149733/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨16, true, (124129/1000000)⟩, ⟨569, true, (205817/1000000)⟩, ⟨378, true, (145777/1000000)⟩, ⟨278, true, (160237/1000000)⟩, ⟨678, true, (16029/125000)⟩, ⟨467, true, (2571/25000)⟩, ⟨368, true, (149733/1000000)⟩, ⟨279, true, (159267/500000)⟩, ⟨127, true, (63339/200000)⟩, ⟨28, true, (148487/500000)⟩, ⟨167, true, (26139/200000)⟩, ⟨48, true, (151161/1000000)⟩, ⟨235, true, (164671/500000)⟩, ⟨14, true, (192761/500000)⟩, ⟨247, true, (27727/200000)⟩, ⟨246, true, (133661/1000000)⟩, ⟨146, false, (604469/1000000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨58, true, (199797/500000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨358, false, (24881697811/55000000000)⟩, ⟨249, false, (436961/500000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨35, false, (834831/1000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨27, false, (48438776409/100000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 6, 7, 11, 13, 14, 17, 21, 30, 31, 35, 46, 48, 49, 50, 52, 53, 54, 55, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [23, 32, 7, 14, 55, 13, 50], ⟨17, true, (9981/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [17, 11, 6, 34, 46, 16], ⟨247, true, (34659/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [22, 6, 31, 32, 14, 49, 48], ⟨237, true, (143343/1000000)⟩⟩, ⟨.polynomial 45, [55, 3, 39], ⟨13, true, (310129/1000000)⟩⟩, ⟨.polynomial 46, [56, 52, 10], ⟨38, true, (335733/1000000)⟩⟩, ⟨.polynomial 47, [56, 4, 38], ⟨14, true, (19281/50000)⟩⟩, ⟨.polynomial 48, [3, 48, 43], ⟨235, true, (329343/1000000)⟩⟩, ⟨.polynomial 50, [49, 10, 36], ⟨258, true, (346237/1000000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (346237/1000000)⟩, ⟨235, true, (329343/1000000)⟩, ⟨14, true, (19281/50000)⟩, ⟨38, true, (335733/1000000)⟩, ⟨13, true, (310129/1000000)⟩, ⟨237, true, (143343/1000000)⟩, ⟨247, true, (34659/250000)⟩, ⟨17, true, (9981/50000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 51, [51, 47, 9], ⟨259, true, (391817/1000000)⟩⟩, ⟨.polynomial 54, [39, 38, 13], ⟨568, true, (39279/125000)⟩⟩, ⟨.polynomial 55, [6, 21, 5, 4, 36], ⟨18, true, (46171/200000)⟩⟩, ⟨.polynomial 11, [6, 46, 30, 49, 33], ⟨48, true, (151163/1000000)⟩⟩, ⟨.polynomial 13, [55, 7, 2, 68, 4, 64, 37], ⟨268, true, (1734/15625)⟩⟩, ⟨.polynomial 63, [30, 22, 31, 1, 57, 2, 37], ⟨89, true, (238733/1000000)⟩⟩, ⟨.polynomial 60, [55, 35, 54, 3, 22, 62, 41], ⟨167, true, (65357/500000)⟩⟩, ⟨.polynomial 18, [55, 1, 22, 63, 54, 36, 42], ⟨679, true, (132549/1000000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (132549/1000000)⟩, ⟨167, true, (65357/500000)⟩, ⟨89, true, (238733/1000000)⟩, ⟨268, true, (1734/15625)⟩, ⟨48, true, (151163/1000000)⟩, ⟨18, true, (46171/200000)⟩, ⟨568, true, (39279/125000)⟩, ⟨259, true, (391817/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [70, 64, 3], ⟨28, true, (18561/62500)⟩⟩, ⟨.polynomial 36, [57, 56, 1], ⟨279, true, (318549/1000000)⟩⟩, ⟨.polynomial 38, [51, 23, 3], ⟨146, true, (163277/500000)⟩⟩, ⟨.polynomial 62, [24, 51, 3], ⟨469, true, (328389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [48, 60, 69, 74, 15, 66, 22], ⟨368, true, (18717/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 2, 62, 36, 12, 55, 52], ⟨569, true, (20587/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [45, 2, 61, 37, 77, 16, 72], ⟨16, true, (124139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [46, 55, 5, 21, 78, 17, 73], ⟨17, true, (199661/1000000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (199661/1000000)⟩, ⟨16, true, (124139/1000000)⟩, ⟨569, true, (20587/100000)⟩, ⟨368, true, (18717/125000)⟩, ⟨469, true, (328389/1000000)⟩, ⟨146, true, (163277/500000)⟩, ⟨279, true, (318549/1000000)⟩, ⟨28, true, (18561/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨17, true, (199661/1000000)⟩, ⟨16, true, (124139/1000000)⟩, ⟨569, true, (20587/100000)⟩, ⟨368, true, (18717/125000)⟩, ⟨279, true, (318549/1000000)⟩, ⟨28, true, (18561/62500)⟩, ⟨48, true, (151163/1000000)⟩, ⟨235, true, (329343/1000000)⟩, ⟨678, true, (16029/125000)⟩, ⟨149, true, (10427/100000)⟩, ⟨129, true, (25161/250000)⟩, ⟨568, false, (601991/1000000)⟩, ⟨78, true, (3617/25000)⟩, ⟨124, false, (216133028273/250000000000)⟩, ⟨34, false, (381938354983/500000000000)⟩, ⟨28, false, (270876705647/550000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 6, 7, 12, 17, 28, 41, 42, 44, 45, 48, 50, 51, 53, 54, 55, 57, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 79, 80] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [11, 8, 16, 17, 7, 29, 28], ⟨237, true, (8959/62500)⟩⟩, ⟨.polynomial 45, [34, 2, 21], ⟨13, true, (310139/1000000)⟩⟩, ⟨.polynomial 46, [35, 32, 5], ⟨38, true, (41967/125000)⟩⟩, ⟨.polynomial 47, [35, 3, 22], ⟨14, true, (385661/1000000)⟩⟩, ⟨.polynomial 48, [3, 29, 25], ⟨235, true, (5146/15625)⟩⟩, ⟨.polynomial 51, [31, 28, 7], ⟨259, true, (39187/100000)⟩⟩, ⟨.polynomial 55, [4, 12, 3, 2, 20], ⟨18, true, (230877/1000000)⟩⟩, ⟨.polynomial 63, [16, 12, 17, 13, 34, 0, 20], ⟨89, true, (238751/1000000)⟩⟩]
def state54 : List Endpoint := [⟨89, true, (238751/1000000)⟩, ⟨18, true, (230877/1000000)⟩, ⟨259, true, (39187/100000)⟩, ⟨235, true, (5146/15625)⟩, ⟨14, true, (385661/1000000)⟩, ⟨38, true, (41967/125000)⟩, ⟨13, true, (310139/1000000)⟩, ⟨237, true, (8959/62500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 18, [32, 0, 12, 38, 31, 20, 23], ⟨679, true, (26511/200000)⟩⟩, ⟨.polynomial 36, [33, 32, 0], ⟨279, true, (63711/200000)⟩⟩]
def state55 : List Endpoint := [⟨279, true, (63711/200000)⟩, ⟨679, true, (26511/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-41967/125000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-5146/15625),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-39187/100000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-63711/200000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[7]), (-1,[0])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (41967/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((41967/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨235, true, (5146/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((5146/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (39187/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((39187/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (63711/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((63711/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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

def terminalBox : Box := [((133141/1000000),(393577/1000000)), ((126751/1000000),(497833/1000000)), ((9474/15625),(412553/500000)), ((531669/1000000),(412553/500000)), ((531669/1000000),(412553/500000)), ((4517/8000),(866859/1000000)), ((219603/1000000),(501727/1000000)), ((164739/1000000),(393577/1000000)), ((449741/1000000),(733673/1000000)), ((415497/1000000),(378121/500000)), ((214841/250000),1), ((295427/1000000),(31657/55000)), ((126751/1000000),(435307/1000000)), ((385257/500000),1)]

def box0 : Box := [((8201/62500),(81049/200000)), ((63039/500000),(505487/1000000)), ((299021/500000),(414903/500000)), ((503977/1000000),(834831/1000000)), ((129487/250000),(834831/1000000)), ((139411/250000),(868817/1000000)), ((218901/1000000),(10723/20000)), ((39511/250000),(81049/200000)), ((442987/1000000),(14877/20000)), ((198381/500000),(6099/8000)), ((83867/100000),1), ((144199/500000),(31657/55000)), ((63039/500000),(442961/1000000)), ((762887/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(8201/62500)⟩, ⟨1,11,true,(144199/500000)⟩, ⟨2,2,true,(299021/500000)⟩, ⟨3,1,false,(505487/1000000)⟩, ⟨4,13,true,(762887/1000000)⟩, ⟨5,4,true,(129487/250000)⟩, ⟨5,12,false,(442961/1000000)⟩, ⟨6,2,false,(414903/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((8201/62500),(81049/200000)), ((63039/500000),(505487/1000000)), ((299021/500000),(414903/500000)), ((103953/200000),(834831/1000000)), ((129487/250000),(834831/1000000)), ((139411/250000),(54299/62500)), ((109539/500000),(522661/1000000)), ((80321/500000),(200637/500000)), ((442987/1000000),(14877/20000)), ((198381/500000),(95093/125000)), ((8483/10000),1), ((144199/500000),(31657/55000)), ((63039/500000),(442961/1000000)), ((762887/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(103953/200000)⟩, ⟨6,10,true,(8483/10000)⟩, ⟨7,5,false,(54299/62500)⟩, ⟨8,6,false,(522661/1000000)⟩, ⟨9,9,false,(95093/125000)⟩, ⟨10,7,true,(80321/500000)⟩, ⟨11,7,false,(200637/500000)⟩, ⟨12,6,true,(109539/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((132153/1000000),(81049/200000)), ((126411/1000000),(505487/1000000)), ((299021/500000),(414903/500000)), ((103953/200000),(834831/1000000)), ((129487/250000),(414903/500000)), ((139411/250000),(867847/1000000)), ((109539/500000),(522661/1000000)), ((80321/500000),(200637/500000)), ((444633/1000000),(740629/1000000)), ((396977/1000000),(95093/125000)), ((8483/10000),1), ((144199/500000),(31657/55000)), ((126411/1000000),(442961/1000000)), ((762887/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(740629/1000000)⟩, ⟨14,8,true,(444633/1000000)⟩, ⟨15,9,true,(396977/1000000)⟩, ⟨16,4,false,(414903/500000)⟩, ⟨17,0,true,(132153/1000000)⟩, ⟨18,5,false,(867847/1000000)⟩, ⟨19,12,true,(126411/1000000)⟩, ⟨20,1,true,(126411/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((26443/200000),(200637/500000)), ((126421/1000000),(505487/1000000)), ((299021/500000),(414903/500000)), ((103953/200000),(414903/500000)), ((103953/200000),(414903/500000)), ((280611/500000),(867847/1000000)), ((109539/500000),(522661/1000000)), ((80321/500000),(200637/500000)), ((17963/40000),(740629/1000000)), ((81309/200000),(95093/125000)), ((8483/10000),1), ((144199/500000),(31657/55000)), ((126411/1000000),(442961/1000000)), ((762887/1000000),1)]
def cutGroup3 : List Cut := [⟨21,0,false,(200637/500000)⟩, ⟨22,3,false,(414903/500000)⟩, ⟨22,4,true,(103953/200000)⟩, ⟨23,5,true,(280611/500000)⟩, ⟨24,9,true,(81309/200000)⟩, ⟨25,8,true,(17963/40000)⟩, ⟨0,0,true,(26443/200000)⟩, ⟨26,1,true,(126421/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((26443/200000),(200637/500000)), ((126421/1000000),(250231/500000)), ((602981/1000000),(827177/1000000)), ((525931/1000000),(414903/500000)), ((103953/200000),(414903/500000)), ((280611/500000),(867847/1000000)), ((109539/500000),(522661/1000000)), ((80321/500000),(200637/500000)), ((17963/40000),(740629/1000000)), ((81309/200000),(95093/125000)), ((8483/10000),1), ((145843/500000),(31657/55000)), ((126421/1000000),(27371/62500)), ((383973/500000),1)]
def cutGroup4 : List Cut := [⟨1,11,true,(145843/500000)⟩, ⟨2,2,true,(602981/1000000)⟩, ⟨27,12,true,(126421/1000000)⟩, ⟨3,1,false,(250231/500000)⟩, ⟨4,13,true,(383973/500000)⟩, ⟨5,12,false,(27371/62500)⟩, ⟨6,2,false,(827177/1000000)⟩, ⟨6,3,true,(525931/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((26443/200000),(200637/500000)), ((126421/1000000),(250231/500000)), ((602981/1000000),(827177/1000000)), ((525931/1000000),(414903/500000)), ((103953/200000),(414903/500000)), ((280611/500000),(867783/1000000)), ((219421/1000000),(508759/1000000)), ((81663/500000),(79391/200000)), ((17963/40000),(73617/100000)), ((81309/200000),(757729/1000000)), ((854611/1000000),1), ((145843/500000),(31657/55000)), ((126421/1000000),(27371/62500)), ((383973/500000),1)]
def cutGroup5 : List Cut := [⟨6,10,true,(854611/1000000)⟩, ⟨7,5,false,(867783/1000000)⟩, ⟨8,6,false,(508759/1000000)⟩, ⟨9,9,false,(757729/1000000)⟩, ⟨10,7,true,(81663/500000)⟩, ⟨11,7,false,(79391/200000)⟩, ⟨12,6,true,(219421/1000000)⟩, ⟨13,8,false,(73617/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((132713/1000000),(79391/200000)), ((126603/1000000),(250231/500000)), ((602981/1000000),(827177/1000000)), ((525931/1000000),(827177/1000000)), ((525931/1000000),(827177/1000000)), ((280611/500000),(867287/1000000)), ((219421/1000000),(508759/1000000)), ((81663/500000),(79391/200000)), ((17963/40000),(73617/100000)), ((81309/200000),(757729/1000000)), ((854611/1000000),1), ((145843/500000),(31657/55000)), ((126603/1000000),(27371/62500)), ((383973/500000),1)]
def cutGroup6 : List Cut := [⟨16,4,false,(827177/1000000)⟩, ⟨17,0,true,(132713/1000000)⟩, ⟨18,5,false,(867287/1000000)⟩, ⟨19,12,true,(126603/1000000)⟩, ⟨20,1,true,(126603/1000000)⟩, ⟨21,0,false,(79391/200000)⟩, ⟨22,3,false,(827177/1000000)⟩, ⟨22,4,true,(525931/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((33187/250000),(79391/200000)), ((126603/1000000),(497833/1000000)), ((9474/15625),(827177/1000000)), ((525931/1000000),(827177/1000000)), ((525931/1000000),(827177/1000000)), ((281561/500000),(867287/1000000)), ((219421/1000000),(508759/1000000)), ((81663/500000),(79391/200000)), ((56177/125000),(73617/100000)), ((413313/1000000),(757729/1000000)), ((854611/1000000),1), ((295427/1000000),(31657/55000)), ((126603/1000000),(27371/62500)), ((385257/500000),1)]
def cutGroup7 : List Cut := [⟨23,5,true,(281561/500000)⟩, ⟨24,9,true,(413313/1000000)⟩, ⟨25,8,true,(56177/125000)⟩, ⟨0,0,true,(33187/250000)⟩, ⟨1,11,true,(295427/1000000)⟩, ⟨2,2,true,(9474/15625)⟩, ⟨3,1,false,(497833/1000000)⟩, ⟨4,13,true,(385257/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((33187/250000),(79391/200000)), ((126603/1000000),(497833/1000000)), ((9474/15625),(412553/500000)), ((531669/1000000),(827177/1000000)), ((525931/1000000),(827177/1000000)), ((281561/500000),(216813/250000)), ((219421/1000000),(501727/1000000)), ((164739/1000000),(79391/200000)), ((56177/125000),(73617/100000)), ((413313/1000000),(378121/500000)), ((214841/250000),1), ((295427/1000000),(31657/55000)), ((126603/1000000),(435307/1000000)), ((385257/500000),1)]
def cutGroup8 : List Cut := [⟨5,12,false,(435307/1000000)⟩, ⟨6,2,false,(412553/500000)⟩, ⟨6,3,true,(531669/1000000)⟩, ⟨6,10,true,(214841/250000)⟩, ⟨7,5,false,(216813/250000)⟩, ⟨8,6,false,(501727/1000000)⟩, ⟨9,9,false,(378121/500000)⟩, ⟨10,7,true,(164739/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((133141/1000000),(79391/200000)), ((126751/1000000),(497833/1000000)), ((9474/15625),(412553/500000)), ((531669/1000000),(827177/1000000)), ((525931/1000000),(412553/500000)), ((281561/500000),(866859/1000000)), ((219603/1000000),(501727/1000000)), ((164739/1000000),(393577/1000000)), ((56177/125000),(733673/1000000)), ((413313/1000000),(378121/500000)), ((214841/250000),1), ((295427/1000000),(31657/55000)), ((126751/1000000),(435307/1000000)), ((385257/500000),1)]
def cutGroup9 : List Cut := [⟨11,7,false,(393577/1000000)⟩, ⟨12,6,true,(219603/1000000)⟩, ⟨13,8,false,(733673/1000000)⟩, ⟨16,4,false,(412553/500000)⟩, ⟨17,0,true,(133141/1000000)⟩, ⟨18,5,false,(866859/1000000)⟩, ⟨19,12,true,(126751/1000000)⟩, ⟨20,1,true,(126751/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨21,0,false,(393577/1000000)⟩, ⟨22,3,false,(412553/500000)⟩, ⟨22,4,true,(531669/1000000)⟩, ⟨23,5,true,(4517/8000)⟩, ⟨24,9,true,(415497/1000000)⟩, ⟨25,8,true,(449741/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmpmppp
