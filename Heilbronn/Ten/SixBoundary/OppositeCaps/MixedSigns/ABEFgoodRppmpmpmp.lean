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

/-! The scalar contradiction of the AB/EF route Rppmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpmp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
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

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (412811401053/1375000000000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (7115326219/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((7115326219/13750000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (318629844607/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-318629844607/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (124222057629/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-124222057629/250000000000))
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
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 8 0 4 5 7
def clause : Clause := [[(1,[45, 378]), (-1,[457, 38]), (-1,[57, 348]), (-1,[47, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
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
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    signed_clause hs C72.terms (by
      have h := p.upper_area.2
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 39, 34], ⟨347, false, (355697/1000000)⟩⟩, ⟨.polynomial 1, [2, 40, 24], ⟨378, false, (331479/1000000)⟩⟩, ⟨.polynomial 2, [76, 66, 74, 68, 22], ⟨18, true, (2104/15625)⟩⟩, ⟨.polynomial 3, [74, 62, 72, 66, 17], ⟨56, true, (5383/40000)⟩⟩, ⟨.polynomial 4, [62, 55, 59, 56, 8], ⟨234, true, (54257/500000)⟩⟩, ⟨.polynomial 5, [58, 49, 55, 54, 10], ⟨246, true, (201/1600)⟩⟩, ⟨.polynomial 6, [77, 43, 75, 46, 21], ⟨356, true, (70633/500000)⟩⟩, ⟨.polynomial 7, [65, 45, 62, 47, 7], ⟨235, true, (174279/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (174279/1000000)⟩, ⟨356, true, (70633/500000)⟩, ⟨246, true, (201/1600)⟩, ⟨234, true, (54257/500000)⟩, ⟨56, true, (5383/40000)⟩, ⟨18, true, (2104/15625)⟩, ⟨378, false, (331479/1000000)⟩, ⟨347, false, (355697/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 38, 73, 60, 20], ⟨247, true, (121981/1000000)⟩⟩, ⟨.polynomial 9, [61, 42, 60, 44, 18], ⟨148, true, (112449/1000000)⟩⟩, ⟨.polynomial 10, [61, 42, 60, 43, 19], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [82, 34, 74, 50, 12], ⟨57, true, (28651/200000)⟩⟩, ⟨.polynomial 12, [52, 35, 51, 37, 13], ⟨157, true, (30901/250000)⟩⟩, ⟨.polynomial 13, [87, 42, 74, 65, 25], ⟨129, true, (98663/1000000)⟩⟩, ⟨.polynomial 14, [84, 38, 75, 54, 25], ⟨139, true, (21793/200000)⟩⟩, ⟨.polynomial 15, [83, 42, 80, 51, 14], ⟨78, true, (48631/500000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (48631/500000)⟩, ⟨139, true, (21793/200000)⟩, ⟨129, true, (98663/1000000)⟩, ⟨157, true, (30901/250000)⟩, ⟨57, true, (28651/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨247, true, (121981/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 43, 0, 57, 14], ⟨48, true, (26391/250000)⟩⟩, ⟨.polynomial 17, [67, 41, 3, 49, 22], ⟨149, true, (102341/1000000)⟩⟩, ⟨.polynomial 18, [70, 77, 8, 91, 69, 80, 22], ⟨46, true, (100311/1000000)⟩⟩, ⟨.polynomial 19, [52, 87, 57, 84, 60, 7, 22], ⟨78, true, (120393/1000000)⟩⟩, ⟨.polynomial 20, [2, 92, 6, 3, 70, 17, 28], ⟨89, true, (152601/1000000)⟩⟩, ⟨.polynomial 21, [70, 0, 65, 84, 68, 80, 39], ⟨569, true, (68079/500000)⟩⟩, ⟨.polynomial 22, [67, 1, 65, 81, 66, 2, 40], ⟨679, true, (102699/1000000)⟩⟩, ⟨.polynomial 23, [60, 73, 44, 18, 8, 17, 31], ⟨369, true, (101783/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (101783/1000000)⟩, ⟨679, true, (102699/1000000)⟩, ⟨569, true, (68079/500000)⟩, ⟨89, true, (152601/1000000)⟩, ⟨78, true, (120393/1000000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨48, true, (26391/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 72, 83, 16, 91, 73, 43], ⟨368, true, (103249/1000000)⟩⟩, ⟨.polynomial 25, [63, 98, 88, 82, 92, 74, 41], ⟨268, true, (4719/50000)⟩⟩, ⟨.polynomial 26, [92, 65, 56, 97, 91, 66, 29], ⟨17, true, (423/2000)⟩⟩, ⟨.polynomial 27, [92, 65, 54, 98, 10, 66, 30], ⟨78, true, (15133/100000)⟩⟩, ⟨.polynomial 28, [59, 67, 56, 68, 58, 21, 31], ⟨167, true, (75223/500000)⟩⟩, ⟨.polynomial 29, [63, 96, 17, 70, 94, 67, 42], ⟨378, true, (23629/250000)⟩⟩, ⟨.polynomial 30, [101, 57, 68, 95, 97, 64, 40], ⟨347, true, (59863/500000)⟩⟩, ⟨.polynomial 31, [26, 53, 81, 70, 85, 65, 33], ⟨257, true, (3873/31250)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (3873/31250)⟩, ⟨347, true, (59863/500000)⟩, ⟨378, true, (23629/250000)⟩, ⟨167, true, (75223/500000)⟩, ⟨78, true, (15133/100000)⟩, ⟨17, true, (423/2000)⟩, ⟨268, true, (4719/50000)⟩, ⟨368, true, (103249/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨257, true, (3873/31250)⟩, ⟨347, true, (59863/500000)⟩, ⟨378, true, (23629/250000)⟩, ⟨167, true, (75223/500000)⟩, ⟨78, true, (15133/100000)⟩, ⟨17, true, (423/2000)⟩, ⟨268, true, (4719/50000)⟩, ⟨368, true, (103249/1000000)⟩, ⟨369, true, (101783/1000000)⟩, ⟨679, true, (102699/1000000)⟩, ⟨569, true, (68079/500000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨48, true, (26391/250000)⟩, ⟨157, true, (30901/250000)⟩, ⟨57, true, (28651/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨246, true, (201/1600)⟩, ⟨234, true, (54257/500000)⟩, ⟨56, true, (5383/40000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 19, 20, 21, 23, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74, 76, 77, 78, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93, 97, 101, 103, 105, 106, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [19, 3, 57, 59, 67, 47, 30], ⟨367, true, (6131/62500)⟩⟩, ⟨.polynomial 33, [75, 12, 19], ⟨24, true, (39867/125000)⟩⟩, ⟨.polynomial 34, [76, 70, 8], ⟨28, true, (14019/50000)⟩⟩, ⟨.polynomial 35, [75, 72, 2], ⟨37, true, (4439/15625)⟩⟩, ⟨.polynomial 36, [76, 72, 11], ⟨38, true, (289249/1000000)⟩⟩, ⟨.polynomial 37, [76, 10, 53], ⟨14, true, (159/400)⟩⟩, ⟨.polynomial 38, [21, 10, 48], ⟨58, true, (77517/200000)⟩⟩, ⟨.polynomial 39, [73, 65, 15], ⟨239, true, (287783/1000000)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (287783/1000000)⟩, ⟨58, true, (77517/200000)⟩, ⟨14, true, (159/400)⟩, ⟨38, true, (289249/1000000)⟩, ⟨37, true, (4439/15625)⟩, ⟨28, true, (14019/50000)⟩, ⟨24, true, (39867/125000)⟩, ⟨367, true, (6131/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [25, 8, 59], ⟨245, true, (338917/1000000)⟩⟩, ⟨.polynomial 41, [70, 67, 19], ⟨259, true, (161079/500000)⟩⟩, ⟨.polynomial 42, [70, 69, 13], ⟨127, true, (168223/500000)⟩⟩, ⟨.polynomial 43, [12, 65, 62], ⟨345, true, (152863/500000)⟩⟩, ⟨.polynomial 44, [66, 14, 54], ⟨358, true, (70129/250000)⟩⟩, ⟨.polynomial 45, [61, 60, 16], ⟨146, true, (168223/500000)⟩⟩, ⟨.polynomial 46, [61, 59, 23], ⟨469, true, (288699/1000000)⟩⟩, ⟨.polynomial 47, [9, 50], ⟨15, true, (129391/1000000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (129391/1000000)⟩, ⟨469, true, (288699/1000000)⟩, ⟨146, true, (168223/500000)⟩, ⟨358, true, (70129/250000)⟩, ⟨345, true, (152863/500000)⟩, ⟨127, true, (168223/500000)⟩, ⟨259, true, (161079/500000)⟩, ⟨245, true, (338917/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [57, 77, 36, 90, 12, 81, 70], ⟨367, true, (14993/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [58, 78, 37, 91, 12, 81, 4], ⟨368, true, (147109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 24, 86, 92, 89, 35, 64], ⟨467, true, (98391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [55, 1, 87, 91, 3, 74, 63], ⟨156, true, (25227/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [55, 71, 35, 91, 15, 76, 7], ⟨378, true, (36181/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [55, 69, 26, 92, 19, 84], ⟨247, true, (31747/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 8, 82, 40, 12, 71, 65], ⟨569, true, (181849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 71, 12, 1, 13, 72, 66], ⟨579, true, (117559/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (117559/1000000)⟩, ⟨569, true, (181849/1000000)⟩, ⟨247, true, (31747/250000)⟩, ⟨378, true, (36181/250000)⟩, ⟨156, true, (25227/125000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨368, true, (147109/1000000)⟩, ⟨367, true, (14993/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 9, 82, 42, 99, 18, 94], ⟨16, true, (125377/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [53, 5, 85, 86, 44, 13, 82], ⟨346, true, (21503/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [53, 3, 84, 87, 17, 88], ⟨246, true, (133361/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [54, 4, 85, 88, 57, 79, 39], ⟨146, false, (153087/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [55, 5, 86, 89, 57, 77], ⟨469, false, (636777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [54, 80, 83, 30, 95, 2, 90], ⟨267, true, (99929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [55, 81, 84, 31, 83, 16, 10], ⟨167, true, (79423/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [56, 82, 85, 32, 39, 16, 8], ⟨679, true, (151569/1000000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (151569/1000000)⟩, ⟨167, true, (79423/500000)⟩, ⟨267, true, (99929/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨146, false, (153087/250000)⟩, ⟨246, true, (133361/1000000)⟩, ⟨346, true, (21503/125000)⟩, ⟨16, true, (125377/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨679, true, (151569/1000000)⟩, ⟨167, true, (79423/500000)⟩, ⟨267, true, (99929/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨146, false, (153087/250000)⟩, ⟨246, true, (133361/1000000)⟩, ⟨346, true, (21503/125000)⟩, ⟨16, true, (125377/1000000)⟩, ⟨579, true, (117559/1000000)⟩, ⟨569, true, (181849/1000000)⟩, ⟨378, true, (36181/250000)⟩, ⟨156, true, (25227/125000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨368, true, (147109/1000000)⟩, ⟨367, true, (14993/125000)⟩, ⟨239, true, (287783/1000000)⟩, ⟨58, true, (77517/200000)⟩, ⟨14, true, (159/400)⟩, ⟨28, true, (14019/50000)⟩, ⟨257, true, (3873/31250)⟩, ⟨78, true, (15133/100000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨48, true, (26391/250000)⟩, ⟨157, true, (30901/250000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 24, 25, 26, 29, 32, 36, 44, 45, 46, 48, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [28, 45, 10, 56, 72, 16], ⟨57, true, (31791/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 2, 13, 51, 26, 67, 66], ⟨237, true, (12691/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 3, 14, 52, 65, 7], ⟨247, true, (32941/250000)⟩⟩, ⟨.polynomial 48, [74, 10, 58], ⟨13, true, (311377/1000000)⟩⟩, ⟨.polynomial 49, [75, 72, 18], ⟨37, true, (38243/125000)⟩⟩, ⟨.polynomial 50, [76, 72, 18], ⟨38, true, (333109/1000000)⟩⟩, ⟨.polynomial 51, [5, 26, 51], ⟨58, true, (80657/200000)⟩⟩, ⟨.polynomial 52, [4, 26, 60], ⟨245, true, (3487/10000)⟩⟩]
def state8 : List Endpoint := [⟨245, true, (3487/10000)⟩, ⟨58, true, (80657/200000)⟩, ⟨38, true, (333109/1000000)⟩, ⟨37, true, (38243/125000)⟩, ⟨13, true, (311377/1000000)⟩, ⟨247, true, (32941/250000)⟩, ⟨237, true, (12691/100000)⟩, ⟨57, true, (31791/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 53, [69, 68, 19], ⟨125, true, (48477/125000)⟩⟩, ⟨.polynomial 54, [70, 68, 18], ⟨259, true, (367849/1000000)⟩⟩, ⟨.polynomial 1, [66, 20, 55], ⟨358, true, (82681/250000)⟩⟩, ⟨.polynomial 55, [61, 23, 12], ⟨146, true, (350237/1000000)⟩⟩, ⟨.polynomial 56, [24, 60, 12], ⟨469, true, (4287/12500)⟩⟩, ⟨.polynomial 57, [9, 35, 7, 30, 55], ⟨18, true, (106049/500000)⟩⟩, ⟨.polynomial 5, [6, 73, 76, 75, 46], ⟨246, true, (4207/31250)⟩⟩, ⟨.polynomial 7, [81, 4, 79, 72, 42], ⟨235, true, (195193/1000000)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (195193/1000000)⟩, ⟨246, true, (4207/31250)⟩, ⟨18, true, (106049/500000)⟩, ⟨469, true, (4287/12500)⟩, ⟨146, true, (350237/1000000)⟩, ⟨358, true, (82681/250000)⟩, ⟨259, true, (367849/1000000)⟩, ⟨125, true, (48477/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 58, [41, 40, 78, 74, 45], ⟨248, true, (5857/62500)⟩⟩, ⟨.polynomial 9, [80, 69, 0, 71, 52], ⟨148, true, (56297/500000)⟩⟩, ⟨.polynomial 10, [1, 69, 80, 70, 53], ⟨489, true, (106169/1000000)⟩⟩, ⟨.polynomial 59, [82, 31, 4, 69, 23], ⟨247, true, (32989/250000)⟩⟩, ⟨.polynomial 11, [92, 65, 13, 76, 48], ⟨57, true, (161777/1000000)⟩⟩, ⟨.polynomial 13, [95, 42, 90, 84, 59], ⟨129, true, (49917/500000)⟩⟩, ⟨.polynomial 16, [16, 71, 42, 80, 48], ⟨48, true, (67957/500000)⟩⟩, ⟨.polynomial 17, [85, 69, 1, 74, 55], ⟨149, true, (25623/250000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (25623/250000)⟩, ⟨48, true, (67957/500000)⟩, ⟨129, true, (49917/500000)⟩, ⟨57, true, (161777/1000000)⟩, ⟨247, true, (32989/250000)⟩, ⟨489, true, (106169/1000000)⟩, ⟨148, true, (56297/500000)⟩, ⟨248, true, (5857/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [87, 91, 6, 97, 7, 31, 55], ⟨46, true, (20809/200000)⟩⟩, ⟨.polynomial 60, [82, 92, 72, 96, 14, 32, 52], ⟨56, true, (76397/500000)⟩⟩, ⟨.polynomial 61, [10, 93, 87, 20, 91, 19, 69], ⟨356, true, (43331/250000)⟩⟩, ⟨.polynomial 20, [3, 45, 5, 4, 89, 13, 61], ⟨89, true, (218383/1000000)⟩⟩, ⟨.polynomial 21, [89, 0, 87, 21, 18, 95, 71], ⟨569, true, (92051/500000)⟩⟩, ⟨.polynomial 25, [18, 102, 22, 94, 23, 90, 70], ⟨268, true, (14669/125000)⟩⟩, ⟨.polynomial 26, [47, 86, 80, 102, 100, 87, 60], ⟨17, true, (46369/200000)⟩⟩, ⟨.polynomial 27, [101, 20, 80, 103, 8, 87, 61], ⟨78, true, (8271/50000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (8271/50000)⟩, ⟨17, true, (46369/200000)⟩, ⟨268, true, (14669/125000)⟩, ⟨569, true, (92051/500000)⟩, ⟨89, true, (218383/1000000)⟩, ⟨356, true, (43331/250000)⟩, ⟨56, true, (76397/500000)⟩, ⟨46, true, (20809/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [20, 88, 44, 89, 82, 5, 62], ⟨167, true, (172719/1000000)⟩⟩, ⟨.polynomial 62, [9, 98, 11, 39, 95, 88, 67], ⟨369, true, (52577/500000)⟩⟩, ⟨.polynomial 30, [106, 83, 23, 104, 28, 87, 70], ⟨347, true, (65869/500000)⟩⟩, ⟨.polynomial 31, [60, 43, 97, 91, 50, 88, 64], ⟨257, true, (64113/500000)⟩⟩, ⟨.polynomial 63, [107, 11, 42], ⟨34, true, (369069/1000000)⟩⟩, ⟨.polynomial 37, [107, 6, 87], ⟨14, true, (83569/200000)⟩⟩, ⟨.polynomial 38, [17, 6, 83], ⟨58, true, (420197/1000000)⟩⟩, ⟨.polynomial 39, [104, 98, 5], ⟨239, true, (145577/500000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (145577/500000)⟩, ⟨58, true, (420197/1000000)⟩, ⟨14, true, (83569/200000)⟩, ⟨34, true, (369069/1000000)⟩, ⟨257, true, (64113/500000)⟩, ⟨347, true, (65869/500000)⟩, ⟨369, true, (52577/500000)⟩, ⟨167, true, (172719/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨239, true, (145577/500000)⟩, ⟨58, true, (420197/1000000)⟩, ⟨14, true, (83569/200000)⟩, ⟨34, true, (369069/1000000)⟩, ⟨257, true, (64113/500000)⟩, ⟨347, true, (65869/500000)⟩, ⟨369, true, (52577/500000)⟩, ⟨167, true, (172719/1000000)⟩, ⟨78, true, (8271/50000)⟩, ⟨268, true, (14669/125000)⟩, ⟨569, true, (92051/500000)⟩, ⟨56, true, (76397/500000)⟩, ⟨149, true, (25623/250000)⟩, ⟨48, true, (67957/500000)⟩, ⟨57, true, (161777/1000000)⟩, ⟨247, true, (32989/250000)⟩, ⟨489, true, (106169/1000000)⟩, ⟨148, true, (56297/500000)⟩, ⟨248, true, (5857/62500)⟩, ⟨246, true, (4207/31250)⟩, ⟨469, true, (4287/12500)⟩, ⟨358, true, (82681/250000)⟩, ⟨125, true, (48477/125000)⟩, ⟨38, true, (333109/1000000)⟩, ⟨37, true, (38243/125000)⟩, ⟨237, true, (12691/100000)⟩, ⟨267, true, (99929/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨16, true, (125377/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨157, true, (30901/250000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 19, 20, 21, 22, 23, 25, 27, 29, 31, 34, 35, 38, 42, 43, 47, 52, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 40, [15, 4, 59], ⟨245, true, (176591/500000)⟩⟩, ⟨.polynomial 41, [68, 66, 11], ⟨259, true, (185051/500000)⟩⟩, ⟨.polynomial 42, [68, 28, 9], ⟨127, true, (22853/62500)⟩⟩, ⟨.polynomial 43, [8, 65, 62], ⟨345, true, (158869/500000)⟩⟩, ⟨.polynomial 45, [60, 33, 11], ⟨146, true, (36411/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [55, 72, 16, 84, 8, 36, 1], ⟨346, true, (174751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [56, 73, 17, 85, 30, 31, 68], ⟨367, true, (130879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [57, 74, 18, 86, 30, 77, 28], ⟨368, true, (160373/1000000)⟩⟩]
def state13 : List Endpoint := [⟨368, true, (160373/1000000)⟩, ⟨367, true, (130879/1000000)⟩, ⟨346, true, (174751/1000000)⟩, ⟨146, true, (36411/100000)⟩, ⟨345, true, (158869/500000)⟩, ⟨127, true, (22853/62500)⟩, ⟨259, true, (185051/500000)⟩, ⟨245, true, (176591/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 17, 81, 87, 84, 23, 63], ⟨467, true, (100247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [55, 70, 37, 86, 22, 73, 26], ⟨468, true, (51133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [56, 71, 38, 87, 24, 72, 40], ⟨567, true, (26933/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [56, 70, 25, 87, 34, 75, 32], ⟨378, true, (157403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 7, 78, 31, 10, 69, 64], ⟨569, true, (26159/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 69, 10, 28, 11, 70, 65], ⟨579, true, (61349/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 34, 79, 33, 94, 16, 89], ⟨16, true, (6377/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [53, 2, 80, 82, 14, 83], ⟨246, true, (67601/500000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (67601/500000)⟩, ⟨16, true, (6377/50000)⟩, ⟨579, true, (61349/500000)⟩, ⟨569, true, (26159/125000)⟩, ⟨378, true, (157403/1000000)⟩, ⟨567, true, (26933/250000)⟩, ⟨468, true, (51133/500000)⟩, ⟨467, true, (100247/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [54, 3, 81, 83, 56, 76, 28], ⟨146, false, (612329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [53, 76, 79, 22, 89, 86, 39], ⟨127, true, (376711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [54, 77, 80, 23, 18, 86, 16], ⟨279, true, (75903/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [55, 78, 81, 24, 25, 39, 6], ⟨679, true, (85651/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [54, 71, 8, 82, 98, 21], ⟨57, true, (10301/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 28, 12, 77, 90, 5], ⟨247, true, (16769/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [49, 2, 76, 13, 53, 93, 22], ⟨237, true, (8023/62500)⟩⟩, ⟨.polynomial 48, [100, 8, 84], ⟨13, true, (15677/50000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (15677/50000)⟩, ⟨237, true, (8023/62500)⟩, ⟨247, true, (16769/125000)⟩, ⟨57, true, (10301/62500)⟩, ⟨679, true, (85651/500000)⟩, ⟨279, true, (75903/200000)⟩, ⟨127, true, (376711/1000000)⟩, ⟨146, false, (612329/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [101, 98, 17], ⟨37, true, (316879/1000000)⟩⟩, ⟨.polynomial 50, [102, 98, 17], ⟨38, true, (346373/1000000)⟩⟩, ⟨.polynomial 51, [5, 34, 77], ⟨58, true, (105809/250000)⟩⟩, ⟨.polynomial 52, [5, 31, 86], ⟨245, true, (177689/500000)⟩⟩, ⟨.polynomial 54, [95, 93, 15], ⟨259, true, (49409/125000)⟩⟩, ⟨.polynomial 1, [91, 17, 80], ⟨358, true, (343403/1000000)⟩⟩, ⟨.polynomial 64, [89, 21, 19], ⟨456, true, (300979/1000000)⟩⟩, ⟨.polynomial 55, [87, 22, 38], ⟨146, true, (182983/500000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (182983/500000)⟩, ⟨456, true, (300979/1000000)⟩, ⟨358, true, (343403/1000000)⟩, ⟨259, true, (49409/125000)⟩, ⟨245, true, (177689/500000)⟩, ⟨58, true, (105809/250000)⟩, ⟨38, true, (346373/1000000)⟩, ⟨37, true, (316879/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨146, true, (182983/500000)⟩, ⟨456, true, (300979/1000000)⟩, ⟨358, true, (343403/1000000)⟩, ⟨259, true, (49409/125000)⟩, ⟨245, true, (177689/500000)⟩, ⟨58, true, (105809/250000)⟩, ⟨38, true, (346373/1000000)⟩, ⟨37, true, (316879/1000000)⟩, ⟨13, true, (15677/50000)⟩, ⟨237, true, (8023/62500)⟩, ⟨679, true, (85651/500000)⟩, ⟨279, true, (75903/200000)⟩, ⟨127, true, (376711/1000000)⟩, ⟨146, false, (612329/1000000)⟩, ⟨16, true, (6377/50000)⟩, ⟨579, true, (61349/500000)⟩, ⟨468, true, (51133/500000)⟩, ⟨467, true, (100247/1000000)⟩, ⟨346, true, (174751/1000000)⟩, ⟨239, true, (145577/500000)⟩, ⟨14, true, (83569/200000)⟩, ⟨78, true, (8271/50000)⟩, ⟨149, true, (25623/250000)⟩, ⟨489, true, (106169/1000000)⟩, ⟨248, true, (5857/62500)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 22, 23, 26, 32, 34, 40, 44, 48, 50, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [17, 47, 10], ⟨469, true, (364549/1000000)⟩⟩, ⟨.polynomial 4, [66, 25, 64, 63, 32], ⟨234, true, (6797/62500)⟩⟩, ⟨.polynomial 5, [6, 60, 63, 62, 34], ⟨246, true, (67743/500000)⟩⟩, ⟨.polynomial 7, [68, 5, 66, 59, 30], ⟨235, true, (626/3125)⟩⟩, ⟨.polynomial 58, [2, 27, 65, 61, 33], ⟨248, true, (23439/250000)⟩⟩, ⟨.polynomial 10, [0, 55, 66, 56, 40], ⟨489, true, (4247/40000)⟩⟩, ⟨.polynomial 59, [68, 23, 3, 55, 19], ⟨247, true, (26839/200000)⟩⟩, ⟨.polynomial 11, [78, 51, 12, 62, 35], ⟨57, true, (82681/500000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (82681/500000)⟩, ⟨247, true, (26839/200000)⟩, ⟨489, true, (4247/40000)⟩, ⟨248, true, (23439/250000)⟩, ⟨235, true, (626/3125)⟩, ⟨246, true, (67743/500000)⟩, ⟨234, true, (6797/62500)⟩, ⟨469, true, (364549/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [81, 30, 76, 70, 46], ⟨129, true, (99853/1000000)⟩⟩, ⟨.polynomial 14, [17, 54, 77, 65, 46], ⟨139, true, (57043/500000)⟩⟩, ⟨.polynomial 16, [16, 58, 31, 67, 36], ⟨48, true, (143589/1000000)⟩⟩, ⟨.polynomial 17, [72, 56, 2, 61, 43], ⟨149, true, (20499/200000)⟩⟩, ⟨.polynomial 60, [68, 78, 58, 82, 14, 26, 39], ⟨56, true, (78087/500000)⟩⟩, ⟨.polynomial 61, [9, 79, 73, 19, 77, 18, 55], ⟨356, true, (180457/1000000)⟩⟩, ⟨.polynomial 65, [30, 87, 80, 76, 3, 73, 45], ⟨46, true, (52409/500000)⟩⟩, ⟨.polynomial 25, [17, 87, 20, 79, 21, 75, 55], ⟨268, true, (122399/1000000)⟩⟩]
def state18 : List Endpoint := [⟨268, true, (122399/1000000)⟩, ⟨46, true, (52409/500000)⟩, ⟨356, true, (180457/1000000)⟩, ⟨56, true, (78087/500000)⟩, ⟨149, true, (20499/200000)⟩, ⟨48, true, (143589/1000000)⟩, ⟨139, true, (57043/500000)⟩, ⟨129, true, (99853/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 66, [69, 74, 16, 19, 17, 7, 49], ⟨156, true, (21467/100000)⟩⟩, ⟨.polynomial 26, [37, 72, 66, 88, 86, 73, 47], ⟨17, true, (117669/500000)⟩⟩, ⟨.polynomial 27, [87, 20, 66, 89, 7, 73, 48], ⟨78, true, (33783/200000)⟩⟩, ⟨.polynomial 28, [19, 74, 36, 75, 68, 5, 49], ⟨167, true, (89103/500000)⟩⟩, ⟨.polynomial 62, [8, 84, 11, 38, 81, 74, 54], ⟨369, true, (1648/15625)⟩⟩, ⟨.polynomial 30, [92, 69, 23, 90, 27, 73, 57], ⟨347, true, (67341/500000)⟩⟩, ⟨.polynomial 31, [20, 37, 83, 77, 41, 74, 51], ⟨257, true, (16167/125000)⟩⟩, ⟨.polynomial 63, [93, 8, 41], ⟨34, true, (372569/1000000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (372569/1000000)⟩, ⟨257, true, (16167/125000)⟩, ⟨347, true, (67341/500000)⟩, ⟨369, true, (1648/15625)⟩, ⟨167, true, (89103/500000)⟩, ⟨78, true, (33783/200000)⟩, ⟨17, true, (117669/500000)⟩, ⟨156, true, (21467/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [93, 6, 73], ⟨14, true, (210669/500000)⟩⟩, ⟨.polynomial 38, [17, 6, 69], ⟨58, true, (427277/1000000)⟩⟩, ⟨.polynomial 39, [90, 84, 5], ⟨239, true, (18217/62500)⟩⟩, ⟨.polynomial 40, [20, 4, 79], ⟨245, true, (356531/1000000)⟩⟩, ⟨.polynomial 67, [88, 87, 11], ⟨125, true, (40067/100000)⟩⟩, ⟨.polynomial 43, [7, 84, 81], ⟨345, true, (160341/500000)⟩⟩, ⟨.polynomial 45, [79, 47, 10], ⟨146, true, (371453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [74, 91, 18, 103, 7, 29, 1], ⟨346, true, (175831/1000000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (175831/1000000)⟩, ⟨146, true, (371453/1000000)⟩, ⟨345, true, (160341/500000)⟩, ⟨125, true, (40067/100000)⟩, ⟨245, true, (356531/1000000)⟩, ⟨239, true, (18217/62500)⟩, ⟨58, true, (427277/1000000)⟩, ⟨14, true, (210669/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [75, 92, 19, 104, 39, 41, 87], ⟨367, true, (6647/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [76, 93, 20, 105, 39, 96, 35], ⟨368, true, (164031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 18, 100, 106, 103, 27, 82], ⟨467, true, (12583/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [76, 3, 20, 105, 103, 25, 23], ⟨169, true, (96969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 22, 23, 106, 25, 93, 87], ⟨468, true, (20759/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [76, 89, 29, 106, 43, 94, 39], ⟨378, true, (1609/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 7, 97, 35, 41, 88, 83], ⟨569, true, (27799/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 88, 51, 32, 42, 89, 84], ⟨579, true, (25079/200000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (25079/200000)⟩, ⟨569, true, (27799/125000)⟩, ⟨378, true, (1609/10000)⟩, ⟨468, true, (20759/200000)⟩, ⟨169, true, (96969/1000000)⟩, ⟨467, true, (12583/125000)⟩, ⟨368, true, (164031/1000000)⟩, ⟨367, true, (6647/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨579, true, (25079/200000)⟩, ⟨569, true, (27799/125000)⟩, ⟨378, true, (1609/10000)⟩, ⟨468, true, (20759/200000)⟩, ⟨169, true, (96969/1000000)⟩, ⟨467, true, (12583/125000)⟩, ⟨368, true, (164031/1000000)⟩, ⟨367, true, (6647/50000)⟩, ⟨346, true, (175831/1000000)⟩, ⟨125, true, (40067/100000)⟩, ⟨245, true, (356531/1000000)⟩, ⟨239, true, (18217/62500)⟩, ⟨58, true, (427277/1000000)⟩, ⟨14, true, (210669/500000)⟩, ⟨257, true, (16167/125000)⟩, ⟨347, true, (67341/500000)⟩, ⟨369, true, (1648/15625)⟩, ⟨167, true, (89103/500000)⟩, ⟨78, true, (33783/200000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨247, true, (26839/200000)⟩, ⟨489, true, (4247/40000)⟩, ⟨248, true, (23439/250000)⟩, ⟨246, true, (67743/500000)⟩, ⟨234, true, (6797/62500)⟩, ⟨469, true, (364549/1000000)⟩, ⟨259, true, (49409/125000)⟩, ⟨279, true, (75903/200000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 28, 31, 33, 34, 35, 37, 38, 39, 43, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [37, 26, 61, 24, 76, 13, 71], ⟨16, true, (15989/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 51, 29, 22, 77, 14, 72], ⟨17, true, (23547/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [38, 3, 63, 65, 12, 66], ⟨246, true, (27127/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [39, 4, 64, 66, 41, 59, 22], ⟨146, false, (76541/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [38, 59, 62, 19, 72, 69, 13], ⟨127, true, (380499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [39, 60, 63, 20, 16, 69, 32], ⟨279, true, (193193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [40, 61, 64, 21, 22, 32, 7], ⟨679, true, (8951/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [39, 54, 9, 65, 81, 19], ⟨57, true, (20761/125000)⟩⟩]
def state22 : List Endpoint := [⟨57, true, (20761/125000)⟩, ⟨679, true, (8951/50000)⟩, ⟨279, true, (193193/500000)⟩, ⟨127, true, (380499/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨246, true, (27127/200000)⟩, ⟨17, true, (23547/100000)⟩, ⟨16, true, (15989/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 25, 13, 60, 73, 5], ⟨247, true, (13469/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [38, 2, 59, 14, 34, 76, 20], ⟨237, true, (128803/1000000)⟩⟩, ⟨.polynomial 48, [83, 9, 67], ⟨13, true, (39239/125000)⟩⟩, ⟨.polynomial 49, [84, 81, 18], ⟨37, true, (15947/50000)⟩⟩, ⟨.polynomial 50, [85, 81, 18], ⟨38, true, (350031/1000000)⟩⟩, ⟨.polynomial 68, [85, 11, 65], ⟨14, true, (42147/100000)⟩⟩, ⟨.polynomial 51, [6, 32, 61], ⟨58, true, (428003/1000000)⟩⟩, ⟨.polynomial 52, [6, 29, 70], ⟨245, true, (178513/500000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (178513/500000)⟩, ⟨58, true, (428003/1000000)⟩, ⟨14, true, (42147/100000)⟩, ⟨38, true, (350031/1000000)⟩, ⟨37, true, (15947/50000)⟩, ⟨13, true, (39239/125000)⟩, ⟨237, true, (128803/1000000)⟩, ⟨247, true, (13469/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [79, 77, 17], ⟨259, true, (51049/125000)⟩⟩, ⟨.polynomial 1, [75, 19, 64], ⟨358, true, (3469/10000)⟩⟩, ⟨.polynomial 55, [70, 23, 35], ⟨146, true, (37187/100000)⟩⟩, ⟨.polynomial 56, [24, 69, 12], ⟨469, true, (93171/250000)⟩⟩, ⟨.polynomial 4, [88, 43, 86, 85, 55], ⟨234, true, (108767/1000000)⟩⟩, ⟨.polynomial 5, [5, 82, 85, 84, 57], ⟨246, true, (135699/1000000)⟩⟩, ⟨.polynomial 7, [90, 4, 88, 81, 53], ⟨235, true, (100867/500000)⟩⟩, ⟨.polynomial 58, [2, 45, 87, 83, 56], ⟨248, true, (93759/1000000)⟩⟩]
def state24 : List Endpoint := [⟨248, true, (93759/1000000)⟩, ⟨235, true, (100867/500000)⟩, ⟨246, true, (135699/1000000)⟩, ⟨234, true, (108767/1000000)⟩, ⟨469, true, (93171/250000)⟩, ⟨146, true, (37187/100000)⟩, ⟨358, true, (3469/10000)⟩, ⟨259, true, (51049/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [89, 29, 2, 76, 20], ⟨247, true, (1347/10000)⟩⟩, ⟨.polynomial 11, [99, 72, 10, 83, 57], ⟨57, true, (166219/1000000)⟩⟩, ⟨.polynomial 14, [15, 74, 97, 85, 67], ⟨139, true, (114141/1000000)⟩⟩, ⟨.polynomial 16, [14, 78, 45, 87, 57], ⟨48, true, (29119/200000)⟩⟩, ⟨.polynomial 60, [87, 97, 77, 101, 10, 27, 59], ⟨56, true, (157007/1000000)⟩⟩, ⟨.polynomial 61, [6, 98, 92, 16, 96, 14, 74], ⟨356, true, (11393/62500)⟩⟩, ⟨.polynomial 65, [33, 106, 99, 95, 2, 92, 65], ⟨46, true, (26303/250000)⟩⟩, ⟨.polynomial 25, [13, 106, 16, 98, 18, 94, 74], ⟨268, true, (12371/100000)⟩⟩]
def state25 : List Endpoint := [⟨268, true, (12371/100000)⟩, ⟨46, true, (26303/250000)⟩, ⟨356, true, (11393/62500)⟩, ⟨56, true, (157007/1000000)⟩, ⟨48, true, (29119/200000)⟩, ⟨139, true, (114141/1000000)⟩, ⟨57, true, (166219/1000000)⟩, ⟨247, true, (1347/10000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [18, 90, 84, 106, 104, 91, 66], ⟨17, true, (5899/25000)⟩⟩, ⟨.polynomial 27, [105, 15, 84, 107, 5, 91, 67], ⟨78, true, (169859/1000000)⟩⟩, ⟨.polynomial 28, [15, 92, 39, 93, 86, 4, 68], ⟨167, true, (35977/200000)⟩⟩, ⟨.polynomial 62, [54, 102, 55, 43, 99, 92, 73], ⟨369, true, (26399/250000)⟩⟩, ⟨.polynomial 69, [89, 26, 19, 51, 100, 94, 75], ⟨379, true, (95307/500000)⟩⟩, ⟨.polynomial 30, [111, 88, 19, 109, 24, 92, 77], ⟨347, true, (67747/500000)⟩⟩, ⟨.polynomial 31, [17, 38, 102, 96, 49, 93, 71], ⟨257, true, (16217/125000)⟩⟩, ⟨.polynomial 70, [23, 43, 92, 101, 22, 20, 76], ⟨156, true, (55777/250000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (55777/250000)⟩, ⟨257, true, (16217/125000)⟩, ⟨347, true, (67747/500000)⟩, ⟨379, true, (95307/500000)⟩, ⟨369, true, (26399/250000)⟩, ⟨167, true, (35977/200000)⟩, ⟨78, true, (169859/1000000)⟩, ⟨17, true, (5899/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨156, true, (55777/250000)⟩, ⟨257, true, (16217/125000)⟩, ⟨347, true, (67747/500000)⟩, ⟨379, true, (95307/500000)⟩, ⟨369, true, (26399/250000)⟩, ⟨167, true, (35977/200000)⟩, ⟨78, true, (169859/1000000)⟩, ⟨17, true, (5899/25000)⟩, ⟨268, true, (12371/100000)⟩, ⟨46, true, (26303/250000)⟩, ⟨356, true, (11393/62500)⟩, ⟨56, true, (157007/1000000)⟩, ⟨48, true, (29119/200000)⟩, ⟨139, true, (114141/1000000)⟩, ⟨57, true, (166219/1000000)⟩, ⟨247, true, (1347/10000)⟩, ⟨248, true, (93759/1000000)⟩, ⟨246, true, (135699/1000000)⟩, ⟨234, true, (108767/1000000)⟩, ⟨469, true, (93171/250000)⟩, ⟨358, true, (3469/10000)⟩, ⟨259, true, (51049/125000)⟩, ⟨38, true, (350031/1000000)⟩, ⟨37, true, (15947/50000)⟩, ⟨237, true, (128803/1000000)⟩, ⟨279, true, (193193/500000)⟩, ⟨127, true, (380499/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨467, true, (12583/125000)⟩, ⟨346, true, (175831/1000000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 27, 28, 30, 34, 35, 36, 45, 48, 59, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [75, 9, 29], ⟨34, true, (374043/1000000)⟩⟩, ⟨.polynomial 37, [75, 8, 56], ⟨14, true, (10549/25000)⟩⟩, ⟨.polynomial 38, [16, 8, 52], ⟨58, true, (214539/500000)⟩⟩, ⟨.polynomial 39, [72, 66, 7], ⟨239, true, (72899/250000)⟩⟩, ⟨.polynomial 40, [19, 5, 62], ⟨245, true, (89359/250000)⟩⟩, ⟨.polynomial 67, [70, 69, 5], ⟨125, true, (102277/250000)⟩⟩, ⟨.polynomial 43, [8, 66, 64], ⟨345, true, (160747/500000)⟩⟩, ⟨.polynomial 71, [9, 10, 60], ⟨349, true, (104777/250000)⟩⟩]
def state27 : List Endpoint := [⟨349, true, (104777/250000)⟩, ⟨345, true, (160747/500000)⟩, ⟨125, true, (102277/250000)⟩, ⟨245, true, (89359/250000)⟩, ⟨239, true, (72899/250000)⟩, ⟨58, true, (214539/500000)⟩, ⟨14, true, (10549/25000)⟩, ⟨34, true, (374043/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [63, 36, 13], ⟨146, true, (373549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [58, 74, 20, 86, 8, 27, 2], ⟨346, true, (44041/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [59, 75, 21, 87, 33, 34, 70], ⟨367, true, (133379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [60, 76, 22, 88, 33, 79, 31], ⟨368, true, (165039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 20, 83, 89, 86, 27, 66], ⟨467, true, (50379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [60, 3, 22, 88, 86, 26, 43], ⟨169, true, (96987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 24, 25, 89, 26, 76, 71], ⟨468, true, (104337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 73, 29, 89, 37, 77, 35], ⟨378, true, (20233/125000)⟩⟩]
def state28 : List Endpoint := [⟨378, true, (20233/125000)⟩, ⟨468, true, (104337/1000000)⟩, ⟨169, true, (96987/1000000)⟩, ⟨467, true, (50379/500000)⟩, ⟨368, true, (165039/1000000)⟩, ⟨367, true, (133379/1000000)⟩, ⟨346, true, (44041/250000)⟩, ⟨146, true, (373549/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 7, 80, 33, 37, 72, 67], ⟨569, true, (22877/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 72, 43, 32, 38, 73, 68], ⟨579, true, (126801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [58, 37, 81, 35, 96, 16, 91], ⟨16, true, (63989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [59, 72, 44, 34, 97, 17, 92], ⟨17, true, (59581/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [59, 3, 83, 85, 15, 86], ⟨246, true, (16969/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [60, 4, 84, 86, 39, 14, 13], ⟨346, true, (1763/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [59, 80, 82, 24, 92, 89, 16], ⟨127, true, (47849/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [60, 81, 83, 25, 19, 89, 44], ⟨279, true, (77979/200000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (77979/200000)⟩, ⟨127, true, (47849/125000)⟩, ⟨346, true, (1763/10000)⟩, ⟨246, true, (16969/125000)⟩, ⟨17, true, (59581/250000)⟩, ⟨16, true, (63989/500000)⟩, ⟨579, true, (126801/1000000)⟩, ⟨569, true, (22877/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [61, 82, 84, 26, 28, 43, 7], ⟨679, true, (182259/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [60, 75, 9, 85, 101, 22], ⟨57, true, (41603/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [53, 31, 13, 81, 93, 5], ⟨247, true, (67407/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [59, 2, 80, 14, 45, 96, 23], ⟨237, true, (16117/125000)⟩⟩, ⟨.polynomial 48, [103, 9, 87], ⟨13, true, (156989/500000)⟩⟩, ⟨.polynomial 49, [104, 101, 18], ⟨37, true, (319379/1000000)⟩⟩, ⟨.polynomial 50, [105, 101, 18], ⟨38, true, (351039/1000000)⟩⟩, ⟨.polynomial 68, [105, 11, 86], ⟨14, true, (106081/250000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (106081/250000)⟩, ⟨38, true, (351039/1000000)⟩, ⟨37, true, (319379/1000000)⟩, ⟨13, true, (156989/500000)⟩, ⟨237, true, (16117/125000)⟩, ⟨247, true, (67407/500000)⟩, ⟨57, true, (41603/250000)⟩, ⟨679, true, (182259/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨14, true, (106081/250000)⟩, ⟨38, true, (351039/1000000)⟩, ⟨37, true, (319379/1000000)⟩, ⟨13, true, (156989/500000)⟩, ⟨237, true, (16117/125000)⟩, ⟨247, true, (67407/500000)⟩, ⟨57, true, (41603/250000)⟩, ⟨679, true, (182259/1000000)⟩, ⟨279, true, (77979/200000)⟩, ⟨127, true, (47849/125000)⟩, ⟨346, true, (1763/10000)⟩, ⟨16, true, (63989/500000)⟩, ⟨579, true, (126801/1000000)⟩, ⟨569, true, (22877/100000)⟩, ⟨378, true, (20233/125000)⟩, ⟨468, true, (104337/1000000)⟩, ⟨169, true, (96987/1000000)⟩, ⟨467, true, (50379/500000)⟩, ⟨239, true, (72899/250000)⟩, ⟨257, true, (16217/125000)⟩, ⟨347, true, (67747/500000)⟩, ⟨167, true, (35977/200000)⟩, ⟨78, true, (169859/1000000)⟩, ⟨248, true, (93759/1000000)⟩, ⟨146, false, (76541/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 28, 33, 34, 37, 38, 48, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [6, 22, 45], ⟨58, true, (429271/1000000)⟩⟩, ⟨.polynomial 52, [6, 20, 54], ⟨245, true, (7151/20000)⟩⟩, ⟨.polynomial 54, [62, 60, 15], ⟨259, true, (41477/100000)⟩⟩, ⟨.polynomial 1, [58, 17, 48], ⟨358, true, (43483/125000)⟩⟩, ⟨.polynomial 55, [54, 21, 25], ⟨146, true, (373643/1000000)⟩⟩, ⟨.polynomial 56, [22, 53, 12], ⟨469, true, (376017/1000000)⟩⟩, ⟨.polynomial 4, [71, 29, 69, 68, 39], ⟨234, true, (3399/31250)⟩⟩, ⟨.polynomial 5, [5, 65, 68, 67, 41], ⟨246, true, (67883/500000)⟩⟩]
def state31 : List Endpoint := [⟨246, true, (67883/500000)⟩, ⟨234, true, (3399/31250)⟩, ⟨469, true, (376017/1000000)⟩, ⟨146, true, (373643/1000000)⟩, ⟨358, true, (43483/125000)⟩, ⟨259, true, (41477/100000)⟩, ⟨245, true, (7151/20000)⟩, ⟨58, true, (429271/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 7, [73, 4, 71, 64, 37], ⟨235, true, (50531/250000)⟩⟩, ⟨.polynomial 59, [71, 26, 1, 59, 33], ⟨247, true, (134817/1000000)⟩⟩, ⟨.polynomial 11, [81, 55, 9, 65, 40], ⟨57, true, (166447/1000000)⟩⟩, ⟨.polynomial 14, [14, 57, 79, 67, 50], ⟨139, true, (2283/20000)⟩⟩, ⟨.polynomial 16, [13, 61, 34, 69, 40], ⟨48, true, (146143/1000000)⟩⟩, ⟨.polynomial 60, [69, 79, 60, 83, 9, 24, 42], ⟨56, true, (157219/1000000)⟩⟩, ⟨.polynomial 61, [5, 80, 74, 15, 78, 13, 57], ⟨356, true, (2856/15625)⟩⟩, ⟨.polynomial 65, [30, 88, 81, 77, 2, 74, 48], ⟨46, true, (105333/1000000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (105333/1000000)⟩, ⟨356, true, (2856/15625)⟩, ⟨56, true, (157219/1000000)⟩, ⟨48, true, (146143/1000000)⟩, ⟨139, true, (2283/20000)⟩, ⟨57, true, (166447/1000000)⟩, ⟨247, true, (134817/1000000)⟩, ⟨235, true, (50531/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 25, [12, 88, 15, 80, 17, 76, 57], ⟨268, true, (62033/500000)⟩⟩, ⟨.polynomial 27, [86, 13, 66, 88, 4, 72, 49], ⟨78, true, (170119/1000000)⟩⟩, ⟨.polynomial 28, [13, 73, 35, 74, 68, 3, 50], ⟨167, true, (90177/500000)⟩⟩, ⟨.polynomial 62, [44, 83, 45, 29, 80, 73, 55], ⟨369, true, (2113/20000)⟩⟩, ⟨.polynomial 69, [71, 24, 17, 40, 81, 75, 57], ⟨379, true, (38473/200000)⟩⟩, ⟨.polynomial 30, [92, 70, 17, 90, 22, 74, 59], ⟨347, true, (67859/500000)⟩⟩, ⟨.polynomial 31, [15, 34, 83, 77, 40, 75, 53], ⟨257, true, (129939/1000000)⟩⟩, ⟨.polynomial 70, [21, 39, 74, 82, 20, 18, 58], ⟨156, true, (113363/500000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (113363/500000)⟩, ⟨257, true, (129939/1000000)⟩, ⟨347, true, (67859/500000)⟩, ⟨379, true, (38473/200000)⟩, ⟨369, true, (2113/20000)⟩, ⟨167, true, (90177/500000)⟩, ⟨78, true, (170119/1000000)⟩, ⟨268, true, (62033/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [13, 6, 69], ⟨58, true, (214783/500000)⟩⟩, ⟨.polynomial 39, [89, 83, 5], ⟨239, true, (5833/20000)⟩⟩, ⟨.polynomial 40, [16, 3, 79], ⟨245, true, (89439/250000)⟩⟩, ⟨.polynomial 67, [87, 86, 3], ⟨125, true, (206363/500000)⟩⟩, ⟨.polynomial 43, [6, 83, 81], ⟨345, true, (160859/500000)⟩⟩, ⟨.polynomial 71, [7, 8, 77], ⟨349, true, (421083/1000000)⟩⟩, ⟨.polynomial 45, [80, 47, 11], ⟨146, true, (11691/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [75, 91, 17, 103, 33, 35, 86], ⟨367, true, (33371/250000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (33371/250000)⟩, ⟨146, true, (11691/31250)⟩, ⟨349, true, (421083/1000000)⟩, ⟨345, true, (160859/500000)⟩, ⟨125, true, (206363/500000)⟩, ⟨245, true, (89439/250000)⟩, ⟨239, true, (5833/20000)⟩, ⟨58, true, (214783/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [76, 92, 18, 104, 33, 95, 28], ⟨368, true, (82659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 16, 99, 105, 102, 23, 82], ⟨467, true, (5039/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [76, 44, 18, 104, 102, 22, 59], ⟨169, true, (96991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 20, 21, 105, 22, 92, 87], ⟨468, true, (52243/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [76, 89, 25, 105, 37, 93, 32], ⟨378, true, (16213/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [73, 6, 96, 29, 34, 88, 83], ⟨569, true, (57931/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [74, 88, 47, 28, 35, 89, 84], ⟨579, true, (25497/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [74, 33, 97, 31, 112, 39, 107], ⟨16, true, (128229/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (128229/1000000)⟩, ⟨579, true, (25497/200000)⟩, ⟨569, true, (57931/250000)⟩, ⟨378, true, (16213/100000)⟩, ⟨468, true, (52243/500000)⟩, ⟨169, true, (96991/1000000)⟩, ⟨467, true, (5039/50000)⟩, ⟨368, true, (82659/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (128229/1000000)⟩, ⟨579, true, (25497/200000)⟩, ⟨569, true, (57931/250000)⟩, ⟨378, true, (16213/100000)⟩, ⟨468, true, (52243/500000)⟩, ⟨169, true, (96991/1000000)⟩, ⟨467, true, (5039/50000)⟩, ⟨368, true, (82659/500000)⟩, ⟨367, true, (33371/250000)⟩, ⟨349, true, (421083/1000000)⟩, ⟨345, true, (160859/500000)⟩, ⟨125, true, (206363/500000)⟩, ⟨245, true, (89439/250000)⟩, ⟨239, true, (5833/20000)⟩, ⟨58, true, (214783/500000)⟩, ⟨257, true, (129939/1000000)⟩, ⟨347, true, (67859/500000)⟩, ⟨369, true, (2113/20000)⟩, ⟨167, true, (90177/500000)⟩, ⟨78, true, (170119/1000000)⟩, ⟨247, true, (134817/1000000)⟩, ⟨234, true, (3399/31250)⟩, ⟨469, true, (376017/1000000)⟩, ⟨259, true, (41477/100000)⟩, ⟨14, true, (106081/250000)⟩, ⟨279, true, (77979/200000)⟩, ⟨146, false, (76541/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 30, 33, 34, 37, 40, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 50, 25, 20, 74, 24, 69], ⟨17, true, (240697/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [37, 3, 60, 62, 13, 63], ⟨246, true, (135793/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [38, 4, 61, 63, 23, 12, 11], ⟨346, true, (35317/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [37, 57, 59, 19, 69, 66, 14], ⟨127, true, (47969/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [38, 58, 60, 20, 17, 66, 27], ⟨279, true, (391573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [39, 59, 61, 21, 22, 27, 7], ⟨679, true, (91827/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [38, 53, 9, 62, 78, 20], ⟨57, true, (333/2000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [33, 25, 13, 59, 70, 5], ⟨247, true, (67423/500000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (67423/500000)⟩, ⟨57, true, (333/2000)⟩, ⟨679, true, (91827/500000)⟩, ⟨279, true, (391573/1000000)⟩, ⟨127, true, (47969/125000)⟩, ⟨346, true, (35317/200000)⟩, ⟨246, true, (135793/1000000)⟩, ⟨17, true, (240697/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [37, 2, 58, 14, 29, 73, 21], ⟨237, true, (128987/1000000)⟩⟩, ⟨.polynomial 48, [80, 9, 64], ⟨13, true, (314229/1000000)⟩⟩, ⟨.polynomial 49, [81, 78, 18], ⟨37, true, (79871/250000)⟩⟩, ⟨.polynomial 50, [82, 78, 18], ⟨38, true, (175659/500000)⟩⟩, ⟨.polynomial 68, [82, 11, 64], ⟨14, true, (426697/1000000)⟩⟩, ⟨.polynomial 51, [6, 32, 60], ⟨58, true, (429619/1000000)⟩⟩, ⟨.polynomial 52, [6, 29, 68], ⟨245, true, (71557/200000)⟩⟩, ⟨.polynomial 54, [76, 74, 17], ⟨259, true, (104431/250000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (104431/250000)⟩, ⟨245, true, (71557/200000)⟩, ⟨58, true, (429619/1000000)⟩, ⟨14, true, (426697/1000000)⟩, ⟨38, true, (175659/500000)⟩, ⟨37, true, (79871/250000)⟩, ⟨13, true, (314229/1000000)⟩, ⟨237, true, (128987/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 1, [72, 19, 63], ⟨358, true, (34813/100000)⟩⟩, ⟨.polynomial 55, [69, 23, 35], ⟨146, true, (187067/500000)⟩⟩, ⟨.polynomial 56, [24, 68, 12], ⟨469, true, (188717/500000)⟩⟩, ⟨.polynomial 5, [4, 78, 81, 80, 55], ⟨246, true, (135797/1000000)⟩⟩, ⟨.polynomial 7, [86, 3, 84, 77, 51], ⟨235, true, (202231/1000000)⟩⟩, ⟨.polynomial 11, [93, 68, 7, 77, 53], ⟨57, true, (166509/1000000)⟩⟩, ⟨.polynomial 14, [12, 70, 91, 79, 63], ⟨139, true, (28547/250000)⟩⟩, ⟨.polynomial 16, [11, 74, 42, 81, 53], ⟨48, true, (73147/500000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (73147/500000)⟩, ⟨139, true, (28547/250000)⟩, ⟨57, true, (166509/1000000)⟩, ⟨235, true, (202231/1000000)⟩, ⟨246, true, (135797/1000000)⟩, ⟨469, true, (188717/500000)⟩, ⟨146, true, (187067/500000)⟩, ⟨358, true, (34813/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [81, 91, 73, 95, 7, 24, 55], ⟨56, true, (31479/200000)⟩⟩, ⟨.polynomial 61, [4, 92, 86, 13, 90, 11, 70], ⟨356, true, (4573/25000)⟩⟩, ⟨.polynomial 65, [30, 100, 93, 89, 2, 86, 61], ⟨46, true, (105367/1000000)⟩⟩, ⟨.polynomial 25, [10, 100, 13, 92, 15, 88, 70], ⟨268, true, (31041/250000)⟩⟩, ⟨.polynomial 27, [98, 11, 79, 100, 4, 84, 62], ⟨78, true, (170191/1000000)⟩⟩, ⟨.polynomial 28, [11, 85, 35, 86, 81, 3, 63], ⟨167, true, (564/3125)⟩⟩, ⟨.polynomial 62, [57, 95, 58, 27, 92, 85, 68], ⟨369, true, (105683/1000000)⟩⟩, ⟨.polynomial 69, [84, 22, 15, 47, 93, 87, 70], ⟨379, true, (193087/1000000)⟩⟩]
def state39 : List Endpoint := [⟨379, true, (193087/1000000)⟩, ⟨369, true, (105683/1000000)⟩, ⟨167, true, (564/3125)⟩, ⟨78, true, (170191/1000000)⟩, ⟨268, true, (31041/250000)⟩, ⟨46, true, (105367/1000000)⟩, ⟨356, true, (4573/25000)⟩, ⟨56, true, (31479/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨379, true, (193087/1000000)⟩, ⟨369, true, (105683/1000000)⟩, ⟨167, true, (564/3125)⟩, ⟨78, true, (170191/1000000)⟩, ⟨268, true, (31041/250000)⟩, ⟨46, true, (105367/1000000)⟩, ⟨56, true, (31479/200000)⟩, ⟨139, true, (28547/250000)⟩, ⟨57, true, (166509/1000000)⟩, ⟨246, true, (135797/1000000)⟩, ⟨469, true, (188717/500000)⟩, ⟨146, true, (187067/500000)⟩, ⟨358, true, (34813/100000)⟩, ⟨259, true, (104431/250000)⟩, ⟨245, true, (71557/200000)⟩, ⟨14, true, (426697/1000000)⟩, ⟨38, true, (175659/500000)⟩, ⟨37, true, (79871/250000)⟩, ⟨237, true, (128987/1000000)⟩, ⟨247, true, (67423/500000)⟩, ⟨279, true, (391573/1000000)⟩, ⟨127, true, (47969/125000)⟩, ⟨346, true, (35317/200000)⟩, ⟨579, true, (25497/200000)⟩, ⟨169, true, (96991/1000000)⟩, ⟨467, true, (5039/50000)⟩, ⟨239, true, (5833/20000)⟩, ⟨234, true, (3399/31250)⟩, ⟨146, false, (76541/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 27, 28, 29, 33, 37, 38, 45, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 30, [72, 51, 12, 70, 16, 54, 41], ⟨347, true, (6789/50000)⟩⟩, ⟨.polynomial 31, [28, 24, 63, 57, 27, 55, 36], ⟨257, true, (130037/1000000)⟩⟩, ⟨.polynomial 70, [16, 26, 55, 62, 15, 13, 40], ⟨156, true, (913/4000)⟩⟩, ⟨.polynomial 38, [11, 6, 50], ⟨58, true, (4297/10000)⟩⟩, ⟨.polynomial 39, [69, 63, 5], ⟨239, true, (291683/1000000)⟩⟩, ⟨.polynomial 40, [24, 3, 59], ⟨245, true, (357883/1000000)⟩⟩, ⟨.polynomial 67, [67, 66, 3], ⟨125, true, (1657/4000)⟩⟩, ⟨.polynomial 43, [6, 63, 61], ⟨345, true, (16089/50000)⟩⟩]
def state40 : List Endpoint := [⟨345, true, (16089/50000)⟩, ⟨125, true, (1657/4000)⟩, ⟨245, true, (357883/1000000)⟩, ⟨239, true, (291683/1000000)⟩, ⟨58, true, (4297/10000)⟩, ⟨156, true, (913/4000)⟩, ⟨257, true, (130037/1000000)⟩, ⟨347, true, (6789/50000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 71, [7, 8, 58], ⟨349, true, (421867/1000000)⟩⟩, ⟨.polynomial 45, [61, 34, 11], ⟨146, true, (18713/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [56, 71, 16, 83, 27, 28, 66], ⟨367, true, (133521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [57, 72, 17, 84, 27, 75, 23], ⟨368, true, (82697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 16, 79, 85, 82, 31, 63], ⟨467, true, (20157/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [57, 35, 18, 84, 82, 20, 42], ⟨169, true, (48499/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [56, 68, 22, 84, 30, 72, 26], ⟨378, true, (162203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [54, 5, 75, 24, 28, 68, 63], ⟨569, true, (233053/1000000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (233053/1000000)⟩, ⟨378, true, (162203/1000000)⟩, ⟨169, true, (48499/500000)⟩, ⟨467, true, (20157/200000)⟩, ⟨368, true, (82697/500000)⟩, ⟨367, true, (133521/1000000)⟩, ⟨146, true, (18713/50000)⟩, ⟨349, true, (421867/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 68, 37, 35, 29, 69, 64], ⟨579, true, (127801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [55, 27, 76, 26, 91, 32, 86], ⟨16, true, (64241/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 68, 38, 37, 92, 33, 87], ⟨17, true, (48479/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [56, 3, 78, 80, 13, 81], ⟨246, true, (135809/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [57, 4, 79, 81, 47, 12, 11], ⟨346, true, (88347/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [57, 75, 77, 20, 87, 84, 14], ⟨127, true, (384149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [58, 76, 78, 21, 17, 84, 35], ⟨279, true, (196173/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [59, 77, 79, 22, 24, 33, 7], ⟨679, true, (23033/125000)⟩⟩]
def state42 : List Endpoint := [⟨679, true, (23033/125000)⟩, ⟨279, true, (196173/500000)⟩, ⟨127, true, (384149/1000000)⟩, ⟨346, true, (88347/500000)⟩, ⟨246, true, (135809/1000000)⟩, ⟨17, true, (48479/200000)⟩, ⟨16, true, (64241/500000)⟩, ⟨579, true, (127801/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨679, true, (23033/125000)⟩, ⟨279, true, (196173/500000)⟩, ⟨127, true, (384149/1000000)⟩, ⟨346, true, (88347/500000)⟩, ⟨246, true, (135809/1000000)⟩, ⟨17, true, (48479/200000)⟩, ⟨16, true, (64241/500000)⟩, ⟨579, true, (127801/1000000)⟩, ⟨569, true, (233053/1000000)⟩, ⟨378, true, (162203/1000000)⟩, ⟨169, true, (48499/500000)⟩, ⟨467, true, (20157/200000)⟩, ⟨368, true, (82697/500000)⟩, ⟨367, true, (133521/1000000)⟩, ⟨239, true, (291683/1000000)⟩, ⟨58, true, (4297/10000)⟩, ⟨257, true, (130037/1000000)⟩, ⟨347, true, (6789/50000)⟩, ⟨167, true, (564/3125)⟩, ⟨78, true, (170191/1000000)⟩, ⟨234, true, (3399/31250)⟩, ⟨146, false, (76541/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 22, 23, 26, 27, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [27, 39, 9, 48, 64, 15], ⟨57, true, (41631/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [22, 19, 12, 45, 56, 5], ⟨247, true, (67427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [26, 2, 44, 13, 22, 59, 16], ⟨237, true, (129009/1000000)⟩⟩, ⟨.polynomial 49, [66, 63, 16], ⟨37, true, (319521/1000000)⟩⟩, ⟨.polynomial 50, [67, 63, 16], ⟨38, true, (175697/500000)⟩⟩, ⟨.polynomial 68, [67, 10, 49], ⟨14, true, (85679/200000)⟩⟩, ⟨.polynomial 51, [5, 25, 45], ⟨58, true, (85943/200000)⟩⟩, ⟨.polynomial 52, [5, 23, 53], ⟨245, true, (357891/1000000)⟩⟩]
def state43 : List Endpoint := [⟨245, true, (357891/1000000)⟩, ⟨58, true, (85943/200000)⟩, ⟨14, true, (85679/200000)⟩, ⟨38, true, (175697/500000)⟩, ⟨37, true, (319521/1000000)⟩, ⟨237, true, (129009/1000000)⟩, ⟨247, true, (67427/500000)⟩, ⟨57, true, (41631/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [61, 59, 16], ⟨259, true, (419053/1000000)⟩⟩, ⟨.polynomial 1, [57, 18, 48], ⟨358, true, (348203/1000000)⟩⟩, ⟨.polynomial 55, [54, 21, 28], ⟨146, true, (74853/200000)⟩⟩, ⟨.polynomial 56, [22, 53, 11], ⟨469, true, (378049/1000000)⟩⟩, ⟨.polynomial 5, [4, 63, 66, 65, 42], ⟨246, true, (13581/100000)⟩⟩, ⟨.polynomial 7, [71, 3, 69, 62, 39], ⟨235, true, (202261/1000000)⟩⟩, ⟨.polynomial 11, [78, 53, 7, 62, 41], ⟨57, true, (83263/500000)⟩⟩, ⟨.polynomial 16, [10, 58, 34, 65, 40], ⟨48, true, (4573/31250)⟩⟩]
def state44 : List Endpoint := [⟨48, true, (4573/31250)⟩, ⟨57, true, (83263/500000)⟩, ⟨235, true, (202261/1000000)⟩, ⟨246, true, (13581/100000)⟩, ⟨469, true, (378049/1000000)⟩, ⟨146, true, (74853/200000)⟩, ⟨358, true, (348203/1000000)⟩, ⟨259, true, (419053/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [65, 75, 57, 79, 6, 22, 42], ⟨56, true, (4923/31250)⟩⟩, ⟨.polynomial 61, [3, 76, 70, 12, 74, 10, 54], ⟨356, true, (91479/500000)⟩⟩, ⟨.polynomial 25, [8, 83, 11, 75, 13, 71, 54], ⟨268, true, (124191/1000000)⟩⟩, ⟨.polynomial 27, [81, 9, 62, 83, 3, 67, 48], ⟨78, true, (17021/100000)⟩⟩, ⟨.polynomial 28, [9, 68, 31, 69, 64, 2, 49], ⟨167, true, (180513/1000000)⟩⟩, ⟨.polynomial 62, [43, 78, 44, 24, 75, 68, 53], ⟨369, true, (21139/200000)⟩⟩, ⟨.polynomial 69, [67, 19, 13, 39, 76, 70, 55], ⟨379, true, (193389/1000000)⟩⟩, ⟨.polynomial 30, [87, 66, 13, 85, 18, 69, 57], ⟨347, true, (135797/1000000)⟩⟩]
def state45 : List Endpoint := [⟨347, true, (135797/1000000)⟩, ⟨379, true, (193389/1000000)⟩, ⟨369, true, (21139/200000)⟩, ⟨167, true, (180513/1000000)⟩, ⟨78, true, (17021/100000)⟩, ⟨268, true, (124191/1000000)⟩, ⟨356, true, (91479/500000)⟩, ⟨56, true, (4923/31250)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 31, [44, 31, 78, 72, 38, 70, 52], ⟨257, true, (130083/1000000)⟩⟩, ⟨.polynomial 70, [17, 35, 70, 77, 16, 14, 56], ⟨156, true, (7153/31250)⟩⟩, ⟨.polynomial 38, [11, 6, 65], ⟨58, true, (53717/125000)⟩⟩, ⟨.polynomial 39, [84, 78, 5], ⟨239, true, (58339/200000)⟩⟩, ⟨.polynomial 40, [26, 3, 74], ⟨245, true, (357937/1000000)⟩⟩, ⟨.polynomial 67, [82, 81, 3], ⟨125, true, (25931/62500)⟩⟩, ⟨.polynomial 43, [6, 78, 76], ⟨345, true, (321797/1000000)⟩⟩, ⟨.polynomial 71, [7, 8, 73], ⟨349, true, (211093/500000)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (211093/500000)⟩, ⟨345, true, (321797/1000000)⟩, ⟨125, true, (25931/62500)⟩, ⟨245, true, (357937/1000000)⟩, ⟨239, true, (58339/200000)⟩, ⟨58, true, (53717/125000)⟩, ⟨156, true, (7153/31250)⟩, ⟨257, true, (130083/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [76, 43, 11], ⟨146, true, (187149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [71, 86, 16, 98, 29, 30, 81], ⟨367, true, (133539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [72, 87, 17, 99, 29, 90, 24], ⟨368, true, (33083/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 16, 94, 100, 97, 33, 78], ⟨467, true, (100787/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [71, 82, 21, 98, 31, 86, 26], ⟨378, true, (162223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 4, 89, 24, 28, 82, 77], ⟨569, true, (233641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 82, 40, 36, 29, 83, 78], ⟨579, true, (15993/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 27, 90, 26, 105, 33, 100], ⟨16, true, (64331/500000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (64331/500000)⟩, ⟨579, true, (15993/125000)⟩, ⟨569, true, (233641/1000000)⟩, ⟨378, true, (162223/1000000)⟩, ⟨467, true, (100787/1000000)⟩, ⟨368, true, (33083/200000)⟩, ⟨367, true, (133539/1000000)⟩, ⟨146, true, (187149/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨16, true, (64331/500000)⟩, ⟨579, true, (15993/125000)⟩, ⟨569, true, (233641/1000000)⟩, ⟨378, true, (162223/1000000)⟩, ⟨467, true, (100787/1000000)⟩, ⟨368, true, (33083/200000)⟩, ⟨367, true, (133539/1000000)⟩, ⟨349, true, (211093/500000)⟩, ⟨345, true, (321797/1000000)⟩, ⟨125, true, (25931/62500)⟩, ⟨245, true, (357937/1000000)⟩, ⟨239, true, (58339/200000)⟩, ⟨58, true, (53717/125000)⟩, ⟨257, true, (130083/1000000)⟩, ⟨347, true, (135797/1000000)⟩, ⟨369, true, (21139/200000)⟩, ⟨167, true, (180513/1000000)⟩, ⟨78, true, (17021/100000)⟩, ⟨469, true, (378049/1000000)⟩, ⟨259, true, (419053/1000000)⟩, ⟨14, true, (85679/200000)⟩, ⟨247, true, (67427/500000)⟩, ⟨279, true, (196173/500000)⟩, ⟨234, true, (3399/31250)⟩, ⟨146, false, (76541/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 28, 31, 34, 38, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [34, 44, 22, 21, 68, 20, 63], ⟨17, true, (60863/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [34, 3, 54, 56, 11, 57], ⟨246, true, (16977/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [35, 4, 55, 57, 25, 10, 9], ⟨346, true, (88369/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [35, 51, 53, 17, 63, 60, 12], ⟨127, true, (76863/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [36, 52, 54, 18, 15, 60, 23], ⟨279, true, (39269/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [37, 53, 55, 19, 20, 23, 7], ⟨679, true, (11533/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [36, 47, 9, 56, 72, 18], ⟨57, true, (16653/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [31, 23, 11, 53, 64, 5], ⟨247, true, (134857/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (134857/1000000)⟩, ⟨57, true, (16653/100000)⟩, ⟨679, true, (11533/62500)⟩, ⟨279, true, (39269/100000)⟩, ⟨127, true, (76863/200000)⟩, ⟨346, true, (88369/500000)⟩, ⟨246, true, (16977/125000)⟩, ⟨17, true, (60863/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [35, 2, 52, 12, 31, 67, 19], ⟨237, true, (64509/500000)⟩⟩, ⟨.polynomial 49, [74, 71, 15], ⟨37, true, (319539/1000000)⟩⟩, ⟨.polynomial 50, [75, 71, 15], ⟨38, true, (70283/200000)⟩⟩, ⟨.polynomial 68, [75, 10, 57], ⟨14, true, (107363/250000)⟩⟩, ⟨.polynomial 51, [5, 29, 53], ⟨58, true, (21487/50000)⟩⟩, ⟨.polynomial 52, [5, 26, 61], ⟨245, true, (17897/50000)⟩⟩, ⟨.polynomial 54, [69, 67, 16], ⟨259, true, (419641/1000000)⟩⟩, ⟨.polynomial 1, [65, 18, 56], ⟨358, true, (348223/1000000)⟩⟩]
def state49 : List Endpoint := [⟨358, true, (348223/1000000)⟩, ⟨259, true, (419641/1000000)⟩, ⟨245, true, (17897/50000)⟩, ⟨58, true, (21487/50000)⟩, ⟨14, true, (107363/250000)⟩, ⟨38, true, (70283/200000)⟩, ⟨37, true, (319539/1000000)⟩, ⟨237, true, (64509/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 55, [62, 20, 32], ⟨146, true, (3743/10000)⟩⟩, ⟨.polynomial 56, [21, 61, 11], ⟨469, true, (75663/200000)⟩⟩, ⟨.polynomial 5, [4, 71, 74, 73, 51], ⟨246, true, (135817/1000000)⟩⟩, ⟨.polynomial 7, [79, 3, 77, 70, 48], ⟨235, true, (202269/1000000)⟩⟩, ⟨.polynomial 11, [86, 61, 7, 70, 50], ⟨57, true, (166531/1000000)⟩⟩, ⟨.polynomial 16, [10, 66, 38, 73, 49], ⟨48, true, (146347/1000000)⟩⟩, ⟨.polynomial 60, [73, 83, 65, 87, 6, 22, 51], ⟨56, true, (157631/1000000)⟩⟩, ⟨.polynomial 61, [3, 84, 78, 12, 82, 10, 62], ⟨356, true, (22871/125000)⟩⟩]
def state50 : List Endpoint := [⟨356, true, (22871/125000)⟩, ⟨56, true, (157631/1000000)⟩, ⟨48, true, (146347/1000000)⟩, ⟨57, true, (166531/1000000)⟩, ⟨235, true, (202269/1000000)⟩, ⟨246, true, (135817/1000000)⟩, ⟨469, true, (75663/200000)⟩, ⟨146, true, (3743/10000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 27, [88, 8, 69, 90, 2, 74, 56], ⟨78, true, (21277/125000)⟩⟩, ⟨.polynomial 28, [8, 75, 29, 76, 71, 1, 57], ⟨167, true, (180523/1000000)⟩⟩, ⟨.polynomial 62, [51, 85, 52, 23, 82, 75, 61], ⟨369, true, (105701/1000000)⟩⟩, ⟨.polynomial 69, [74, 18, 12, 41, 83, 77, 63], ⟨379, true, (48379/250000)⟩⟩, ⟨.polynomial 30, [94, 73, 12, 92, 17, 76, 65], ⟨347, true, (135801/1000000)⟩⟩, ⟨.polynomial 31, [52, 30, 85, 79, 40, 77, 60], ⟨257, true, (130103/1000000)⟩⟩, ⟨.polynomial 38, [9, 5, 71], ⟨58, true, (429747/1000000)⟩⟩, ⟨.polynomial 39, [90, 84, 4], ⟨239, true, (291701/1000000)⟩⟩]
def state51 : List Endpoint := [⟨239, true, (291701/1000000)⟩, ⟨58, true, (429747/1000000)⟩, ⟨257, true, (130103/1000000)⟩, ⟨347, true, (135801/1000000)⟩, ⟨379, true, (48379/250000)⟩, ⟨369, true, (105701/1000000)⟩, ⟨167, true, (180523/1000000)⟩, ⟨78, true, (21277/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨239, true, (291701/1000000)⟩, ⟨58, true, (429747/1000000)⟩, ⟨257, true, (130103/1000000)⟩, ⟨347, true, (135801/1000000)⟩, ⟨379, true, (48379/250000)⟩, ⟨369, true, (105701/1000000)⟩, ⟨167, true, (180523/1000000)⟩, ⟨78, true, (21277/125000)⟩, ⟨56, true, (157631/1000000)⟩, ⟨57, true, (166531/1000000)⟩, ⟨246, true, (135817/1000000)⟩, ⟨469, true, (75663/200000)⟩, ⟨358, true, (348223/1000000)⟩, ⟨259, true, (419641/1000000)⟩, ⟨14, true, (107363/250000)⟩, ⟨38, true, (70283/200000)⟩, ⟨37, true, (319539/1000000)⟩, ⟨237, true, (64509/500000)⟩, ⟨247, true, (134857/1000000)⟩, ⟨279, true, (39269/100000)⟩, ⟨127, true, (76863/200000)⟩, ⟨467, true, (100787/1000000)⟩, ⟨234, true, (3399/31250)⟩, ⟨146, false, (76541/125000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨469, false, (636777/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 16, 17, 20, 21, 22, 23, 24, 27, 28, 36, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 40, [18, 2, 46], ⟨245, true, (8949/25000)⟩⟩, ⟨.polynomial 43, [4, 49, 47], ⟨345, true, (321801/1000000)⟩⟩, ⟨.polynomial 71, [5, 6, 44], ⟨349, true, (422317/1000000)⟩⟩, ⟨.polynomial 45, [47, 24, 9], ⟨146, true, (37431/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [42, 57, 12, 69, 20, 21, 52], ⟨367, true, (133549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [43, 58, 13, 70, 20, 61, 17], ⟨368, true, (165421/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [42, 52, 15, 68, 21, 56, 18], ⟨378, true, (162229/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [40, 3, 59, 17, 20, 52, 47], ⟨569, true, (233899/1000000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (233899/1000000)⟩, ⟨378, true, (162229/1000000)⟩, ⟨368, true, (165421/1000000)⟩, ⟨367, true, (133549/1000000)⟩, ⟨146, true, (37431/100000)⟩, ⟨349, true, (422317/1000000)⟩, ⟨345, true, (321801/1000000)⟩, ⟨245, true, (8949/25000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 52, 28, 26, 21, 53, 48], ⟨579, true, (128007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 20, 60, 19, 75, 23, 70], ⟨16, true, (5151/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 52, 29, 28, 76, 24, 71], ⟨17, true, (122029/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [42, 3, 62, 64, 10, 65], ⟨246, true, (135819/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [43, 4, 63, 65, 34, 10, 9], ⟨346, true, (35351/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [43, 59, 61, 16, 13, 67, 26], ⟨279, true, (196421/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [44, 60, 62, 17, 19, 25, 6], ⟨679, true, (92321/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [43, 54, 8, 63, 79, 16], ⟨57, true, (41633/250000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (41633/250000)⟩, ⟨679, true, (92321/500000)⟩, ⟨279, true, (196421/500000)⟩, ⟨346, true, (35351/200000)⟩, ⟨246, true, (135819/1000000)⟩, ⟨17, true, (122029/500000)⟩, ⟨16, true, (5151/40000)⟩, ⟨579, true, (128007/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [39, 22, 37, 60, 71, 4], ⟨247, true, (67429/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [43, 2, 59, 38, 39, 74, 17], ⟨237, true, (129021/1000000)⟩⟩, ⟨.polynomial 49, [81, 78, 13], ⟨37, true, (319549/1000000)⟩⟩, ⟨.polynomial 50, [82, 78, 13], ⟨38, true, (351421/1000000)⟩⟩, ⟨.polynomial 68, [82, 9, 64], ⟨14, true, (215029/500000)⟩⟩, ⟨.polynomial 51, [5, 28, 60], ⟨58, true, (107437/250000)⟩⟩, ⟨.polynomial 52, [5, 24, 68], ⟨245, true, (357961/1000000)⟩⟩, ⟨.polynomial 54, [76, 74, 15], ⟨259, true, (419899/1000000)⟩⟩]
def state54 : List Endpoint := [⟨259, true, (419899/1000000)⟩, ⟨245, true, (357961/1000000)⟩, ⟨58, true, (107437/250000)⟩, ⟨14, true, (215029/500000)⟩, ⟨38, true, (351421/1000000)⟩, ⟨37, true, (319549/1000000)⟩, ⟨237, true, (129021/1000000)⟩, ⟨247, true, (67429/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 1, [72, 17, 63], ⟨358, true, (348229/1000000)⟩⟩, ⟨.polynomial 56, [46, 67, 10], ⟨469, true, (378429/1000000)⟩⟩, ⟨.polynomial 5, [3, 77, 80, 79, 57], ⟨246, true, (6791/50000)⟩⟩, ⟨.polynomial 7, [85, 2, 83, 76, 54], ⟨235, true, (202271/1000000)⟩⟩, ⟨.polynomial 60, [77, 87, 69, 91, 3, 18, 55], ⟨56, true, (157689/1000000)⟩⟩, ⟨.polynomial 61, [1, 88, 82, 9, 86, 7, 66], ⟨356, true, (182971/1000000)⟩⟩, ⟨.polynomial 28, [26, 78, 51, 79, 74, 0, 60], ⟨167, true, (7221/40000)⟩⟩, ⟨.polynomial 62, [55, 88, 56, 18, 85, 78, 64], ⟨369, true, (52851/500000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (52851/500000)⟩, ⟨167, true, (7221/40000)⟩, ⟨356, true, (182971/1000000)⟩, ⟨56, true, (157689/1000000)⟩, ⟨235, true, (202271/1000000)⟩, ⟨246, true, (6791/50000)⟩, ⟨469, true, (378429/1000000)⟩, ⟨358, true, (348229/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨369, true, (52851/500000)⟩, ⟨167, true, (7221/40000)⟩, ⟨56, true, (157689/1000000)⟩, ⟨246, true, (6791/50000)⟩, ⟨469, true, (378429/1000000)⟩, ⟨358, true, (348229/1000000)⟩, ⟨259, true, (419899/1000000)⟩, ⟨14, true, (215029/500000)⟩, ⟨38, true, (351421/1000000)⟩, ⟨37, true, (319549/1000000)⟩, ⟨237, true, (129021/1000000)⟩, ⟨247, true, (67429/500000)⟩, ⟨57, true, (41633/250000)⟩, ⟨279, true, (196421/500000)⟩, ⟨579, true, (128007/1000000)⟩, ⟨239, true, (291701/1000000)⟩, ⟨347, true, (135801/1000000)⟩, ⟨467, true, (100787/1000000)⟩, ⟨234, true, (3399/31250)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 23, 32, 35, 53, 54, 56, 57, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 69, [35, 10, 6, 16, 43, 38, 26], ⟨379, true, (19357/100000)⟩⟩, ⟨.polynomial 30, [54, 34, 6, 52, 9, 37, 28], ⟨347, true, (135803/1000000)⟩⟩, ⟨.polynomial 31, [20, 16, 45, 40, 17, 38, 23], ⟨257, true, (2033/15625)⟩⟩, ⟨.polynomial 40, [14, 0, 39], ⟨245, true, (35797/100000)⟩⟩, ⟨.polynomial 43, [2, 42, 40], ⟨345, true, (321803/1000000)⟩⟩, ⟨.polynomial 71, [3, 4, 37], ⟨349, true, (422373/1000000)⟩⟩, ⟨.polynomial 45, [40, 23, 7], ⟨146, true, (46789/125000)⟩⟩, ⟨.polynomial 72, [2], ⟨135, false, (678197/1000000)⟩⟩]
def state56 : List Endpoint := [⟨135, false, (678197/1000000)⟩, ⟨146, true, (46789/125000)⟩, ⟨349, true, (422373/1000000)⟩, ⟨345, true, (321803/1000000)⟩, ⟨245, true, (35797/100000)⟩, ⟨257, true, (2033/15625)⟩, ⟨347, true, (135803/1000000)⟩, ⟨379, true, (19357/100000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [37, 50, 10, 62, 17, 18, 46], ⟨367, true, (66777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [38, 51, 11, 63, 17, 54, 14], ⟨368, true, (165423/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [38, 46, 22, 61, 18, 49, 15], ⟨378, true, (162231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [36, 4, 52, 14, 17, 46, 42], ⟨569, true, (234011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [36, 44, 25, 23, 67, 19, 62], ⟨17, true, (244389/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [36, 1, 53, 55, 9, 56], ⟨246, true, (135821/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [37, 2, 54, 56, 32, 9, 8], ⟨346, true, (176763/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [37, 51, 53, 13, 15, 19, 3], ⟨679, true, (184691/1000000)⟩⟩]
def state57 : List Endpoint := [⟨679, true, (184691/1000000)⟩, ⟨346, true, (176763/1000000)⟩, ⟨246, true, (135821/1000000)⟩, ⟨17, true, (244389/1000000)⟩, ⟨569, true, (234011/1000000)⟩, ⟨378, true, (162231/1000000)⟩, ⟨368, true, (165423/1000000)⟩, ⟨367, true, (66777/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨679, true, (184691/1000000)⟩, ⟨346, true, (176763/1000000)⟩, ⟨246, true, (135821/1000000)⟩, ⟨17, true, (244389/1000000)⟩, ⟨569, true, (234011/1000000)⟩, ⟨378, true, (162231/1000000)⟩, ⟨368, true, (165423/1000000)⟩, ⟨367, true, (66777/500000)⟩, ⟨135, false, (678197/1000000)⟩, ⟨345, true, (321803/1000000)⟩, ⟨467, true, (100787/1000000)⟩, ⟨149, true, (20499/200000)⟩, ⟨129, true, (99853/1000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 33, 35, 36, 40, 41, 46, 47, 48, 49, 50, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 71, 72] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 49, [33, 30, 7], ⟨37, true, (159777/500000)⟩⟩, ⟨.polynomial 50, [34, 30, 7], ⟨38, true, (351423/1000000)⟩⟩, ⟨.polynomial 68, [34, 5, 21], ⟨14, true, (430389/1000000)⟩⟩, ⟨.polynomial 54, [27, 26, 7], ⟨259, true, (420011/1000000)⟩⟩, ⟨.polynomial 1, [25, 9, 19], ⟨358, true, (348231/1000000)⟩⟩, ⟨.polynomial 56, [15, 22, 5], ⟨469, true, (189239/500000)⟩⟩, ⟨.polynomial 62, [17, 33, 18, 7, 31, 26, 20], ⟨369, true, (105703/1000000)⟩⟩, ⟨.polynomial 39, [34, 30, 0], ⟨239, true, (291703/1000000)⟩⟩]
def state58 : List Endpoint := [⟨239, true, (291703/1000000)⟩, ⟨369, true, (105703/1000000)⟩, ⟨469, true, (189239/500000)⟩, ⟨358, true, (348231/1000000)⟩, ⟨259, true, (420011/1000000)⟩, ⟨14, true, (430389/1000000)⟩, ⟨38, true, (351423/1000000)⟩, ⟨37, true, (159777/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [21, 2, 31, 10, 42, 5, 39], ⟨16, true, (64437/500000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (64437/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-351423/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-430389/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-420011/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-348231/1000000),[])]
def factor8 : Polynomial := [((678197/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((678197/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-64437/500000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-159777/500000),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[7]), (-1,[0])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-291703/1000000),[])]
def factor34 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (351423/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((351423/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (430389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((430389/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨259, true, (420011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((420011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨358, true, (348231/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((348231/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (321803/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((321803/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (678197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((678197/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (64437/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((64437/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (159777/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((159777/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (291703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((291703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((4541/31250),(88149/250000)), ((26371/200000),(29019/62500)), ((550471/1000000),(385231/500000)), ((528931/1000000),(30123/40000)), ((550471/1000000),(30123/40000)), ((633101/1000000),(850631/1000000)), ((11173/50000),(118281/250000)), ((171571/1000000),(88149/250000)), ((321343/500000),(157939/200000)), ((60349/125000),(43897/62500)), ((897699/1000000),1), ((5032/15625),(101181/200000)), ((26371/200000),(344251/1000000)), ((410077/500000),1)]

def box0 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(262661/500000)), ((534133/1000000),(33827/40000)), ((88893/200000),(33827/40000)), ((545377/1000000),(33827/40000)), ((1119/2000),(13608/15625)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((197971/500000),(220/251)), ((21937/62500),(192253/250000)), ((389141/500000),1), ((147827/500000),(31657/55000)), ((62683/500000),(6651/15625)), ((749491/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129111/1000000)⟩, ⟨1,11,true,(147827/500000)⟩, ⟨2,5,true,(1119/2000)⟩, ⟨3,1,false,(262661/500000)⟩, ⟨4,12,false,(265887/500000)⟩, ⟨4,13,true,(749491/1000000)⟩, ⟨5,4,true,(545377/1000000)⟩, ⟨5,12,false,(6651/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(262661/500000)), ((534133/1000000),(159211/200000)), ((495281/1000000),(33827/40000)), ((545377/1000000),(791621/1000000)), ((1119/2000),(430207/500000)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((197971/500000),(220/251)), ((21937/62500),(192253/250000)), ((110711/125000),1), ((147827/500000),(31657/55000)), ((62683/500000),(6651/15625)), ((749491/1000000),1)]
def cutGroup1 : List Cut := [⟨6,2,false,(207729/250000)⟩, ⟨6,3,true,(495281/1000000)⟩, ⟨6,10,true,(403487/500000)⟩, ⟨7,2,false,(159211/200000)⟩, ⟨7,10,true,(110711/125000)⟩, ⟨8,4,false,(825007/1000000)⟩, ⟨9,4,false,(791621/1000000)⟩, ⟨10,5,false,(430207/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129111/1000000),(415363/1000000)), ((62683/500000),(262661/500000)), ((534133/1000000),(159211/200000)), ((495281/1000000),(33827/40000)), ((545377/1000000),(791621/1000000)), ((1119/2000),(430207/500000)), ((109183/500000),(8661/15625)), ((31207/200000),(411173/1000000)), ((631079/1000000),(207729/250000)), ((21937/62500),(761579/1000000)), ((110711/125000),1), ((147827/500000),(31657/55000)), ((62683/500000),(6651/15625)), ((749491/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(7049/40000)⟩, ⟨12,6,false,(8661/15625)⟩, ⟨13,8,false,(207729/250000)⟩, ⟨14,9,false,(761579/1000000)⟩, ⟨15,7,true,(31207/200000)⟩, ⟨16,7,false,(411173/1000000)⟩, ⟨17,6,true,(109183/500000)⟩, ⟨18,8,true,(631079/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((138663/1000000),(415363/1000000)), ((128853/1000000),(262661/500000)), ((545377/1000000),(159211/200000)), ((500219/1000000),(33827/40000)), ((545377/1000000),(791621/1000000)), ((1119/2000),(430207/500000)), ((109183/500000),(541817/1000000)), ((31207/200000),(411173/1000000)), ((631079/1000000),(207729/250000)), ((453193/1000000),(761579/1000000)), ((110711/125000),1), ((147827/500000),(31657/55000)), ((128853/1000000),(6651/15625)), ((749491/1000000),1)]
def cutGroup3 : List Cut := [⟨19,9,true,(91869/250000)⟩, ⟨20,9,true,(453193/1000000)⟩, ⟨21,6,false,(541817/1000000)⟩, ⟨22,2,true,(545377/1000000)⟩, ⟨23,0,true,(138663/1000000)⟩, ⟨24,3,true,(500219/1000000)⟩, ⟨25,12,true,(128853/1000000)⟩, ⟨26,1,true,(128853/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((34847/250000),(411173/1000000)), ((64491/500000),(262661/500000)), ((545377/1000000),(159211/200000)), ((500219/1000000),(791621/1000000)), ((545377/1000000),(791621/1000000)), ((23459/40000),(430207/500000)), ((109183/500000),(541817/1000000)), ((31207/200000),(411173/1000000)), ((631079/1000000),(207729/250000)), ((458417/1000000),(761579/1000000)), ((110711/125000),1), ((60323/200000),(31657/55000)), ((64491/500000),(6651/15625)), ((749491/1000000),1)]
def cutGroup4 : List Cut := [⟨27,0,false,(411173/1000000)⟩, ⟨28,3,false,(791621/1000000)⟩, ⟨29,5,true,(23459/40000)⟩, ⟨30,9,true,(458417/1000000)⟩, ⟨0,0,true,(34847/250000)⟩, ⟨31,1,true,(64491/500000)⟩, ⟨1,11,true,(60323/200000)⟩, ⟨32,12,true,(64491/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((34847/250000),(411173/1000000)), ((64491/500000),(471793/1000000)), ((545377/1000000),(791151/1000000)), ((25309/50000),(791621/1000000)), ((548993/1000000),(791621/1000000)), ((121361/200000),(430207/500000)), ((109183/500000),(541817/1000000)), ((31207/200000),(411173/1000000)), ((631079/1000000),(207729/250000)), ((458417/1000000),(761579/1000000)), ((110711/125000),1), ((60323/200000),(31657/55000)), ((64491/500000),(37161/100000)), ((24899/31250),1)]
def cutGroup5 : List Cut := [⟨33,1,false,(15761/31250)⟩, ⟨3,1,false,(471793/1000000)⟩, ⟨4,13,true,(24899/31250)⟩, ⟨34,5,true,(121361/200000)⟩, ⟨5,4,true,(548993/1000000)⟩, ⟨5,12,false,(37161/100000)⟩, ⟨6,3,true,(25309/50000)⟩, ⟨7,2,false,(791151/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((34847/250000),(411173/1000000)), ((64491/500000),(471793/1000000)), ((545377/1000000),(791151/1000000)), ((25309/50000),(791621/1000000)), ((548993/1000000),(382131/500000)), ((121361/200000),(106701/125000)), ((109183/500000),(33599/62500)), ((10139/62500),(411173/1000000)), ((631079/1000000),(810207/1000000)), ((458417/1000000),(72149/100000)), ((447349/500000),1), ((60323/200000),(107907/200000)), ((64491/500000),(37161/100000)), ((24899/31250),1)]
def cutGroup6 : List Cut := [⟨7,10,true,(447349/500000)⟩, ⟨9,4,false,(382131/500000)⟩, ⟨10,5,false,(106701/125000)⟩, ⟨12,6,false,(33599/62500)⟩, ⟨13,8,false,(810207/1000000)⟩, ⟨13,11,false,(107907/200000)⟩, ⟨14,9,false,(72149/100000)⟩, ⟨15,7,true,(10139/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((140447/1000000),(411173/1000000)), ((64491/500000),(471793/1000000)), ((548993/1000000),(791151/1000000)), ((25391/50000),(791621/1000000)), ((548993/1000000),(382131/500000)), ((121361/200000),(106701/125000)), ((110991/500000),(492031/1000000)), ((10139/62500),(387179/1000000)), ((320017/500000),(810207/1000000)), ((467147/1000000),(72149/100000)), ((447349/500000),1), ((60323/200000),(107907/200000)), ((64491/500000),(37161/100000)), ((24899/31250),1)]
def cutGroup7 : List Cut := [⟨16,7,false,(387179/1000000)⟩, ⟨17,6,true,(110991/500000)⟩, ⟨18,8,true,(320017/500000)⟩, ⟨20,9,true,(467147/1000000)⟩, ⟨21,6,false,(492031/1000000)⟩, ⟨22,2,true,(548993/1000000)⟩, ⟨23,0,true,(140447/1000000)⟩, ⟨24,3,true,(25391/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((563/4000),(387179/1000000)), ((6523/50000),(471793/1000000)), ((548993/1000000),(791151/1000000)), ((25391/50000),(382131/500000)), ((548993/1000000),(382131/500000)), ((121361/200000),(106701/125000)), ((110991/500000),(492031/1000000)), ((10139/62500),(387179/1000000)), ((320017/500000),(810207/1000000)), ((29331/62500),(72149/100000)), ((447349/500000),1), ((5032/15625),(107907/200000)), ((26081/200000),(37161/100000)), ((24899/31250),1)]
def cutGroup8 : List Cut := [⟨25,12,true,(26081/200000)⟩, ⟨26,1,true,(26081/200000)⟩, ⟨27,0,false,(387179/1000000)⟩, ⟨28,3,false,(382131/500000)⟩, ⟨30,9,true,(29331/62500)⟩, ⟨0,0,true,(563/4000)⟩, ⟨31,1,true,(6523/50000)⟩, ⟨1,11,true,(5032/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((563/4000),(387179/1000000)), ((6523/50000),(29019/62500)), ((548993/1000000),(157939/200000)), ((528253/1000000),(382131/500000)), ((550471/1000000),(382131/500000)), ((633101/1000000),(106701/125000)), ((110991/500000),(492031/1000000)), ((10139/62500),(387179/1000000)), ((320017/500000),(810207/1000000)), ((29331/62500),(72149/100000)), ((447349/500000),1), ((5032/15625),(107907/200000)), ((6523/50000),(344251/1000000)), ((798123/1000000),1)]
def cutGroup9 : List Cut := [⟨32,12,true,(6523/50000)⟩, ⟨3,1,false,(29019/62500)⟩, ⟨4,13,true,(798123/1000000)⟩, ⟨34,5,true,(633101/1000000)⟩, ⟨5,4,true,(550471/1000000)⟩, ⟨5,12,false,(344251/1000000)⟩, ⟨6,2,false,(157939/200000)⟩, ⟨6,3,true,(528253/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((563/4000),(387179/1000000)), ((6523/50000),(29019/62500)), ((548993/1000000),(385231/500000)), ((528253/1000000),(382131/500000)), ((550471/1000000),(30123/40000)), ((633101/1000000),(850631/1000000)), ((110991/500000),(492031/1000000)), ((10139/62500),(387179/1000000)), ((320017/500000),(157939/200000)), ((29331/62500),(43897/62500)), ((897699/1000000),1), ((5032/15625),(101181/200000)), ((6523/50000),(344251/1000000)), ((410077/500000),1)]
def cutGroup10 : List Cut := [⟨7,2,false,(385231/500000)⟩, ⟨7,10,true,(897699/1000000)⟩, ⟨9,4,false,(30123/40000)⟩, ⟨10,5,false,(850631/1000000)⟩, ⟨10,13,true,(410077/500000)⟩, ⟨13,8,false,(157939/200000)⟩, ⟨13,11,false,(101181/200000)⟩, ⟨14,9,false,(43897/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((4541/31250),(387179/1000000)), ((6523/50000),(29019/62500)), ((550471/1000000),(385231/500000)), ((528253/1000000),(382131/500000)), ((550471/1000000),(30123/40000)), ((633101/1000000),(850631/1000000)), ((11173/50000),(118281/250000)), ((171571/1000000),(88149/250000)), ((321343/500000),(157939/200000)), ((60349/125000),(43897/62500)), ((897699/1000000),1), ((5032/15625),(101181/200000)), ((6523/50000),(344251/1000000)), ((410077/500000),1)]
def cutGroup11 : List Cut := [⟨15,7,true,(171571/1000000)⟩, ⟨16,7,false,(88149/250000)⟩, ⟨17,6,true,(11173/50000)⟩, ⟨18,8,true,(321343/500000)⟩, ⟨20,9,true,(60349/125000)⟩, ⟨21,6,false,(118281/250000)⟩, ⟨22,2,true,(550471/1000000)⟩, ⟨23,0,true,(4541/31250)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,3,true,(528931/1000000)⟩, ⟨25,12,true,(26371/200000)⟩, ⟨26,1,true,(26371/200000)⟩, ⟨27,0,false,(88149/250000)⟩, ⟨28,3,false,(30123/40000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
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
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-34895367639/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19860617259/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4190531751/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5627785251/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((1527305587/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-6741921587/20000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((41253072521/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2308675703/62500000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-51065334701/250000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-77347/1000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((42082937849/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-9749407639/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-5780491823/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-269069909263/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((8930892103/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-231952545441/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-104642418423/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-94044176219/500000000000))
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
  have hf19 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (2,5,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨138, false, (330434667027/500000000000)⟩, ⟨358, false, (449529/1000000)⟩, ⟨134, false, (199232312781/250000000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨128, false, (80517715327/100000000000)⟩, ⟨259, false, (31061/50000)⟩, ⟨125, false, (709941564501/1000000000000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨59, false, (829608249/1562500000)⟩, ⟨58, false, (23668748667/31250000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨45, false, (643516865451/1000000000000)⟩, ⟨38, false, (235357379379/500000000000)⟩, ⟨13, false, (271710743689/500000000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨34, false, (330574925649/500000000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨25, false, (141530874879/250000000000)⟩, ⟨24, false, (33658750101/62500000000)⟩, ⟨679, true, (6003676169/62500000000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (54580920557/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨138, true, (328679618113/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27642098673/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (57460861449/200000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (12729191167/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (366949572483/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (50361811599/200000000000)⟩, ⟨17, true, (18027663643/100000000000)⟩, ⟨58, true, (465720748221/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (34895367639/125000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (550471/1000000)⟩, ⟨34, true, (356483134549/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (330434667027/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((330434667027/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (449529/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((449529/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (199232312781/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((199232312781/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (449529/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((449529/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (80517715327/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((80517715327/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (31061/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((31061/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (709941564501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((709941564501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (173629/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((173629/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (41888387681/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((41888387681/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (829608249/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((829608249/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (23668748667/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((23668748667/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (21246324237/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((21246324237/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (705319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((705319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (643516865451/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((643516865451/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (235357379379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((235357379379/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (271710743689/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((271710743689/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (23997983133/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((23997983133/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (330574925649/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((330574925649/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (26486123871/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((26486123871/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (141530874879/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((141530874879/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (33658750101/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((33658750101/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (6,7,9) true (6003676169/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 7 9 false
              [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12])] ((-6003676169/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,7) true (54580920557/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 7 false
              [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8])] ((-54580920557/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (323850067877/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-323850067877/1000000000000))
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
    floor_seed hs (4,5,1) true (50767687219/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-50767687219/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (328679618113/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-328679618113/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (550471/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-550471/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (27642098673/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27642098673/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (57460861449/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-57460861449/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (12729191167/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12729191167/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (366949572483/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-366949572483/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (50361811599/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-50361811599/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,7) false (18027663643/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-18027663643/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (465720748221/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-465720748221/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (34895367639/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-34895367639/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (550471/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-550471/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (356483134549/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-356483134549/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [[(1,[14, 378]), (-1,[147, 38]), (-1,[17, 348]), (-1,[47, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(-1,[145, 467]), (-1,[456, 147]), (1,[457, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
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
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 8 2 1 7 9
def clause : Clause := [[(1,[127, 89]), (-1,[179, 28]), (-1,[279, 18]), (-1,[129, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(-1,[467, 358]), (1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(1,[126, 279]), (-1,[127, 269]), (-1,[129, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 60, 31], ⟨14, true, (91569/250000)⟩⟩, ⟨.polynomial 1, [6, 50, 45], ⟨569, false, (21761/50000)⟩⟩, ⟨.polynomial 2, [47, 46, 23], ⟨279, true, (141029/500000)⟩⟩, ⟨.polynomial 3, [6, 42, 37], ⟨347, false, (263529/1000000)⟩⟩, ⟨.polynomial 4, [5, 43, 28], ⟨378, false, (263529/1000000)⟩⟩, ⟨.polynomial 5, [36, 34, 28], ⟨146, true, (295161/1000000)⟩⟩, ⟨.polynomial 6, [73, 63, 71, 67, 20], ⟨56, true, (20077/100000)⟩⟩, ⟨.polynomial 7, [73, 64, 72, 66, 21], ⟨16, true, (13109/125000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (13109/125000)⟩, ⟨56, true, (20077/100000)⟩, ⟨146, true, (295161/1000000)⟩, ⟨378, false, (263529/1000000)⟩, ⟨347, false, (263529/1000000)⟩, ⟨279, true, (141029/500000)⟩, ⟨569, false, (21761/50000)⟩, ⟨14, true, (91569/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 52, 58, 57, 13], ⟨246, true, (9471/62500)⟩⟩, ⟨.polynomial 9, [64, 50, 62, 51, 9], ⟨234, true, (117059/1000000)⟩⟩, ⟨.polynomial 10, [65, 48, 63, 50, 10], ⟨235, true, (781/4000)⟩⟩, ⟨.polynomial 11, [82, 42, 73, 62, 23], ⟨247, true, (25659/200000)⟩⟩, ⟨.polynomial 12, [80, 40, 74, 53, 8], ⟨48, true, (158623/1000000)⟩⟩, ⟨.polynomial 13, [80, 37, 74, 52, 14], ⟨57, true, (210233/1000000)⟩⟩, ⟨.polynomial 14, [54, 38, 53, 40, 15], ⟨157, true, (90441/500000)⟩⟩, ⟨.polynomial 15, [85, 45, 73, 66, 27], ⟨129, true, (10377/100000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (10377/100000)⟩, ⟨157, true, (90441/500000)⟩, ⟨57, true, (210233/1000000)⟩, ⟨48, true, (158623/1000000)⟩, ⟨247, true, (25659/200000)⟩, ⟨235, true, (781/4000)⟩, ⟨234, true, (117059/1000000)⟩, ⟨246, true, (9471/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 41, 74, 56, 27], ⟨139, true, (145231/1000000)⟩⟩, ⟨.polynomial 17, [68, 42, 1, 52, 23], ⟨149, true, (120593/1000000)⟩⟩, ⟨.polynomial 18, [61, 75, 51, 83, 59, 11, 19], ⟨46, true, (3703/31250)⟩⟩, ⟨.polynomial 19, [52, 83, 57, 81, 60, 5, 22], ⟨78, true, (19871/125000)⟩⟩, ⟨.polynomial 20, [10, 77, 11, 83, 74, 7, 38], ⟨346, true, (32053/200000)⟩⟩, ⟨.polynomial 21, [10, 78, 70, 84, 75, 82, 39], ⟨356, true, (5157/25000)⟩⟩, ⟨.polynomial 22, [71, 78, 66, 83, 69, 79, 40], ⟨569, true, (243961/1000000)⟩⟩, ⟨.polynomial 22, [21, 41, 72, 79, 70, 80, 84], ⟨269, false, (53407/200000)⟩⟩]
def state2 : List Endpoint := [⟨269, false, (53407/200000)⟩, ⟨569, true, (243961/1000000)⟩, ⟨356, true, (5157/25000)⟩, ⟨346, true, (32053/200000)⟩, ⟨78, true, (19871/125000)⟩, ⟨46, true, (3703/31250)⟩, ⟨149, true, (120593/1000000)⟩, ⟨139, true, (145231/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [69, 80, 21, 81, 68, 4, 42], ⟨679, true, (177313/1000000)⟩⟩, ⟨.polynomial 24, [62, 75, 47, 15, 8, 16, 33], ⟨369, true, (7269/62500)⟩⟩, ⟨.polynomial 25, [91, 74, 83, 15, 89, 75, 45], ⟨368, true, (7819/62500)⟩⟩, ⟨.polynomial 26, [26, 66, 58, 94, 89, 67, 30], ⟨17, true, (151771/500000)⟩⟩, ⟨.polynomial 27, [90, 66, 56, 95, 15, 67, 31], ⟨78, true, (10221/50000)⟩⟩, ⟨.polynomial 28, [23, 68, 58, 69, 60, 7, 32], ⟨167, true, (108811/500000)⟩⟩, ⟨.polynomial 29, [61, 93, 2, 71, 92, 66, 42], ⟨378, true, (120149/1000000)⟩⟩, ⟨.polynomial 30, [98, 59, 69, 93, 94, 65, 41], ⟨347, true, (136107/1000000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (136107/1000000)⟩, ⟨378, true, (120149/1000000)⟩, ⟨167, true, (108811/500000)⟩, ⟨78, true, (10221/50000)⟩, ⟨17, true, (151771/500000)⟩, ⟨368, true, (7819/62500)⟩, ⟨369, true, (7269/62500)⟩, ⟨679, true, (177313/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [22, 17, 83, 71, 87, 66, 34], ⟨257, true, (35029/250000)⟩⟩, ⟨.polynomial 32, [98, 14, 12], ⟨34, true, (371761/1000000)⟩⟩, ⟨.polynomial 33, [99, 26, 71], ⟨13, true, (36359/125000)⟩⟩, ⟨.polynomial 34, [100, 92, 8], ⟨38, true, (4861/15625)⟩⟩, ⟨.polynomial 35, [98, 8, 67], ⟨14, true, (244771/500000)⟩⟩, ⟨.polynomial 36, [23, 8, 61], ⟨58, true, (507653/1000000)⟩⟩, ⟨.polynomial 37, [92, 82, 12], ⟨239, true, (9447/31250)⟩⟩, ⟨.polynomial 38, [27, 6, 73], ⟨245, true, (361411/1000000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (361411/1000000)⟩, ⟨239, true, (9447/31250)⟩, ⟨58, true, (507653/1000000)⟩, ⟨14, true, (244771/500000)⟩, ⟨38, true, (4861/15625)⟩, ⟨13, true, (36359/125000)⟩, ⟨34, true, (371761/1000000)⟩, ⟨257, true, (35029/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨245, true, (361411/1000000)⟩, ⟨239, true, (9447/31250)⟩, ⟨58, true, (507653/1000000)⟩, ⟨14, true, (244771/500000)⟩, ⟨38, true, (4861/15625)⟩, ⟨13, true, (36359/125000)⟩, ⟨34, true, (371761/1000000)⟩, ⟨257, true, (35029/250000)⟩, ⟨347, true, (136107/1000000)⟩, ⟨378, true, (120149/1000000)⟩, ⟨167, true, (108811/500000)⟩, ⟨78, true, (10221/50000)⟩, ⟨679, true, (177313/1000000)⟩, ⟨269, false, (53407/200000)⟩, ⟨569, true, (243961/1000000)⟩, ⟨356, true, (5157/25000)⟩, ⟨46, true, (3703/31250)⟩, ⟨149, true, (120593/1000000)⟩, ⟨139, true, (145231/1000000)⟩, ⟨129, true, (10377/100000)⟩, ⟨157, true, (90441/500000)⟩, ⟨57, true, (210233/1000000)⟩, ⟨234, true, (117059/1000000)⟩, ⟨246, true, (9471/62500)⟩, ⟨56, true, (20077/100000)⟩, ⟨378, false, (263529/1000000)⟩, ⟨138, false, (330434667027/500000000000)⟩, ⟨358, false, (449529/1000000)⟩, ⟨134, false, (199232312781/250000000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨128, false, (80517715327/100000000000)⟩, ⟨259, false, (31061/50000)⟩, ⟨125, false, (709941564501/1000000000000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨59, false, (829608249/1562500000)⟩, ⟨58, false, (23668748667/31250000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨45, false, (643516865451/1000000000000)⟩, ⟨38, false, (235357379379/500000000000)⟩, ⟨13, false, (271710743689/500000000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨34, false, (330574925649/500000000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨25, false, (141530874879/250000000000)⟩, ⟨24, false, (33658750101/62500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27642098673/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (366949572483/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (550471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 30, 31, 33, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 84, 86, 89, 90, 91, 93, 94, 95, 96, 97, 98, 102, 105, 107, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [65, 63, 14], ⟨259, true, (429961/1000000)⟩⟩, ⟨.polynomial 40, [9, 60, 57], ⟨345, true, (322107/1000000)⟩⟩, ⟨.polynomial 41, [61, 11, 49], ⟨358, true, (306149/1000000)⟩⟩, ⟨.polynomial 42, [56, 55, 13], ⟨146, true, (201811/500000)⟩⟩, ⟨.polynomial 43, [56, 54, 16], ⟨469, true, (363313/1000000)⟩⟩, ⟨.polynomial 44, [8, 44], ⟨15, true, (45399/250000)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (677893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [52, 72, 31, 84, 13, 29, 5], ⟨346, true, (24073/125000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (24073/125000)⟩, ⟨135, false, (677893/1000000)⟩, ⟨15, true, (45399/250000)⟩, ⟨469, true, (363313/1000000)⟩, ⟨146, true, (201811/500000)⟩, ⟨358, true, (306149/1000000)⟩, ⟨345, true, (322107/1000000)⟩, ⟨259, true, (429961/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [53, 73, 32, 85, 12, 76, 5], ⟨368, true, (40961/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [52, 1, 25, 84, 14, 12], ⟨16, true, (120993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 25, 34, 85, 83, 28, 58], ⟨169, true, (21331/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [52, 69, 1, 86, 32, 70, 31], ⟨567, true, (64051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 3, 84, 87, 86, 20, 63], ⟨467, true, (25379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [53, 4, 85, 88, 7, 73, 62], ⟨156, true, (14129/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [53, 70, 35, 88, 18, 75, 11], ⟨378, true, (155323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [49, 11, 79, 38, 49], ⟨126, false, (28261/100000)⟩⟩]
def state6 : List Endpoint := [⟨126, false, (28261/100000)⟩, ⟨378, true, (155323/1000000)⟩, ⟨156, true, (14129/50000)⟩, ⟨467, true, (25379/250000)⟩, ⟨567, true, (64051/500000)⟩, ⟨169, true, (21331/200000)⟩, ⟨16, true, (120993/1000000)⟩, ⟨368, true, (40961/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 12, 80, 39, 15, 70, 64], ⟨569, true, (255341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 12, 80, 40, 95, 20, 90], ⟨16, true, (135479/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [50, 4, 82, 83, 40, 16, 80], ⟨346, true, (40201/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [50, 2, 82, 84, 19, 85], ⟨246, true, (79/500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [51, 3, 83, 85, 54, 77, 37], ⟨146, false, (538477/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [52, 4, 84, 86, 54, 75], ⟨469, false, (594291/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [53, 5, 85, 87, 54, 70], ⟨156, false, (96691/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 79, 82, 31, 92, 3, 88], ⟨267, true, (106447/1000000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (106447/1000000)⟩, ⟨156, false, (96691/200000)⟩, ⟨469, false, (594291/1000000)⟩, ⟨146, false, (538477/1000000)⟩, ⟨246, true, (79/500)⟩, ⟨346, true, (40201/200000)⟩, ⟨16, true, (135479/1000000)⟩, ⟨569, true, (255341/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [53, 80, 83, 32, 25, 90, 23], ⟨279, true, (42199/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [52, 72, 10, 84, 101, 27], ⟨57, true, (54727/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [53, 73, 11, 85, 55, 87], ⟨347, false, (244289/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 37, 14, 80, 49, 97, 96], ⟨237, true, (34447/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 38, 15, 81, 95, 8], ⟨247, true, (158123/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [8, 39, 16, 82, 63, 13], ⟨127, false, (145987/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 40, 17, 83, 63, 49, 43], ⟨279, false, (581099/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [10, 41, 18, 84, 93, 12], ⟨347, true, (138939/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (138939/1000000)⟩, ⟨279, false, (581099/1000000)⟩, ⟨127, false, (145987/250000)⟩, ⟨247, true, (158123/1000000)⟩, ⟨237, true, (34447/250000)⟩, ⟨347, false, (244289/1000000)⟩, ⟨57, true, (54727/250000)⟩, ⟨279, true, (42199/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (138939/1000000)⟩, ⟨279, false, (581099/1000000)⟩, ⟨127, false, (145987/250000)⟩, ⟨247, true, (158123/1000000)⟩, ⟨237, true, (34447/250000)⟩, ⟨347, false, (244289/1000000)⟩, ⟨57, true, (54727/250000)⟩, ⟨279, true, (42199/100000)⟩, ⟨267, true, (106447/1000000)⟩, ⟨156, false, (96691/200000)⟩, ⟨469, false, (594291/1000000)⟩, ⟨146, false, (538477/1000000)⟩, ⟨16, true, (135479/1000000)⟩, ⟨569, true, (255341/1000000)⟩, ⟨378, true, (155323/1000000)⟩, ⟨467, true, (25379/250000)⟩, ⟨567, true, (64051/500000)⟩, ⟨169, true, (21331/200000)⟩, ⟨368, true, (40961/250000)⟩, ⟨135, false, (677893/1000000)⟩, ⟨14, true, (244771/500000)⟩, ⟨257, true, (35029/250000)⟩, ⟨167, true, (108811/500000)⟩, ⟨78, true, (10221/50000)⟩, ⟨149, true, (120593/1000000)⟩, ⟨129, true, (10377/100000)⟩, ⟨157, true, (90441/500000)⟩, ⟨234, true, (117059/1000000)⟩, ⟨378, false, (263529/1000000)⟩, ⟨138, false, (330434667027/500000000000)⟩, ⟨358, false, (449529/1000000)⟩, ⟨134, false, (199232312781/250000000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨128, false, (80517715327/100000000000)⟩, ⟨259, false, (31061/50000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨59, false, (829608249/1562500000)⟩, ⟨58, false, (23668748667/31250000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨45, false, (643516865451/1000000000000)⟩, ⟨38, false, (235357379379/500000000000)⟩, ⟨13, false, (271710743689/500000000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨34, false, (330574925649/500000000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨25, false, (141530874879/250000000000)⟩, ⟨24, false, (33658750101/62500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (366949572483/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (550471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 19, 20, 21, 23, 25, 35, 39, 42, 43, 49, 51, 52, 54, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [73, 12, 58], ⟨13, true, (321479/1000000)⟩⟩, ⟨.polynomial 47, [74, 71, 19], ⟨38, true, (87461/250000)⟩⟩, ⟨.polynomial 48, [8, 25, 51], ⟨58, true, (64541/125000)⟩⟩, ⟨.polynomial 49, [6, 24, 59], ⟨245, true, (391239/1000000)⟩⟩, ⟨.polynomial 1, [67, 66, 17], ⟨259, true, (441341/1000000)⟩⟩, ⟨.polynomial 3, [5, 64, 61], ⟨345, true, (324939/1000000)⟩⟩, ⟨.polynomial 4, [65, 20, 55], ⟨358, true, (341323/1000000)⟩⟩, ⟨.polynomial 50, [63, 22, 23], ⟨456, true, (161309/500000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (161309/500000)⟩, ⟨358, true, (341323/1000000)⟩, ⟨345, true, (324939/1000000)⟩, ⟨259, true, (441341/1000000)⟩, ⟨245, true, (391239/1000000)⟩, ⟨58, true, (64541/125000)⟩, ⟨38, true, (87461/250000)⟩, ⟨13, true, (321479/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [61, 23, 30], ⟨146, true, (206069/500000)⟩⟩, ⟨.polynomial 6, [83, 79, 82, 6, 51], ⟨56, true, (210769/1000000)⟩⟩, ⟨.polynomial 8, [6, 72, 74, 73, 44], ⟨246, true, (81233/500000)⟩⟩, ⟨.polynomial 51, [76, 73, 0, 36, 46], ⟨126, true, (23441/250000)⟩⟩, ⟨.polynomial 52, [11, 5, 10, 72, 56], ⟨138, true, (196831/500000)⟩⟩, ⟨.polynomial 10, [81, 6, 79, 73, 42], ⟨235, true, (221561/1000000)⟩⟩, ⟨.polynomial 53, [41, 69, 10, 75, 46], ⟨248, true, (52579/500000)⟩⟩, ⟨.polynomial 54, [80, 30, 4, 68, 26], ⟨247, true, (31779/200000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (31779/200000)⟩, ⟨248, true, (52579/500000)⟩, ⟨235, true, (221561/1000000)⟩, ⟨138, true, (196831/500000)⟩, ⟨126, true, (23441/250000)⟩, ⟨246, true, (81233/500000)⟩, ⟨56, true, (210769/1000000)⟩, ⟨146, true, (206069/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [0, 40, 80, 69, 52], ⟨479, true, (12489/125000)⟩⟩, ⟨.polynomial 56, [74, 32, 9, 70, 28], ⟨457, true, (47001/500000)⟩⟩, ⟨.polynomial 13, [92, 67, 15, 77, 48], ⟨57, true, (110351/500000)⟩⟩, ⟨.polynomial 15, [95, 43, 90, 84, 59], ⟨129, true, (6713/62500)⟩⟩, ⟨.polynomial 16, [19, 70, 91, 80, 59], ⟨139, true, (38167/250000)⟩⟩, ⟨.polynomial 57, [8, 71, 0, 72, 40], ⟨189, true, (6347/50000)⟩⟩, ⟨.polynomial 58, [79, 39, 13, 72, 31], ⟨149, true, (1551/12500)⟩⟩, ⟨.polynomial 59, [21, 75, 46, 84, 51], ⟨48, true, (195601/1000000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (195601/1000000)⟩, ⟨149, true, (1551/12500)⟩, ⟨189, true, (6347/50000)⟩, ⟨139, true, (38167/250000)⟩, ⟨129, true, (6713/62500)⟩, ⟨57, true, (110351/500000)⟩, ⟨457, true, (47001/500000)⟩, ⟨479, true, (12489/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [18, 94, 79, 97, 85, 14, 54], ⟨46, true, (130069/1000000)⟩⟩, ⟨.polynomial 20, [52, 95, 14, 23, 92, 1, 71], ⟨346, true, (12671/62500)⟩⟩, ⟨.polynomial 21, [12, 96, 89, 24, 93, 23, 72], ⟨356, true, (238707/1000000)⟩⟩, ⟨.polynomial 22, [90, 96, 89, 24, 22, 97, 73], ⟨569, true, (290693/1000000)⟩⟩, ⟨.polynomial 23, [36, 97, 35, 98, 90, 51, 74], ⟨679, true, (229641/1000000)⟩⟩, ⟨.polynomial 24, [87, 93, 46, 56, 8, 18, 65], ⟨369, true, (121549/1000000)⟩⟩, ⟨.polynomial 60, [23, 105, 27, 97, 28, 93, 74], ⟨268, true, (18279/125000)⟩⟩, ⟨.polynomial 26, [51, 90, 84, 105, 103, 91, 63], ⟨17, true, (82261/250000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (82261/250000)⟩, ⟨268, true, (18279/125000)⟩, ⟨369, true, (121549/1000000)⟩, ⟨679, true, (229641/1000000)⟩, ⟨569, true, (290693/1000000)⟩, ⟨356, true, (238707/1000000)⟩, ⟨346, true, (12671/62500)⟩, ⟨46, true, (130069/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [104, 25, 84, 106, 8, 91, 64], ⟨78, true, (224963/1000000)⟩⟩, ⟨.polynomial 28, [24, 92, 48, 93, 86, 6, 65], ⟨167, true, (3237/12500)⟩⟩, ⟨.polynomial 61, [20, 87, 93, 99, 38, 91, 65], ⟨257, true, (70977/500000)⟩⟩, ⟨.polynomial 30, [109, 87, 28, 107, 33, 17, 73], ⟨347, true, (152921/1000000)⟩⟩, ⟨.polynomial 62, [35, 88, 23, 108, 34, 89, 41], ⟨18, true, (101359/250000)⟩⟩, ⟨.polynomial 63, [112, 27, 100], ⟨25, true, (396769/1000000)⟩⟩, ⟨.polynomial 64, [113, 108, 7], ⟨28, true, (41529/125000)⟩⟩, ⟨.polynomial 32, [112, 14, 13], ⟨34, true, (85161/200000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (85161/200000)⟩, ⟨28, true, (41529/125000)⟩, ⟨25, true, (396769/1000000)⟩, ⟨18, true, (101359/250000)⟩, ⟨347, true, (152921/1000000)⟩, ⟨257, true, (70977/500000)⟩, ⟨167, true, (3237/12500)⟩, ⟨78, true, (224963/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [112, 8, 93], ⟨14, true, (128761/250000)⟩⟩, ⟨.polynomial 36, [22, 8, 90], ⟨58, true, (107733/200000)⟩⟩, ⟨.polynomial 65, [109, 30, 100], ⟨123, true, (69941/250000)⟩⟩, ⟨.polynomial 37, [110, 105, 13], ⟨239, true, (307549/1000000)⟩⟩, ⟨.polynomial 38, [28, 9, 26], ⟨245, true, (394851/1000000)⟩⟩, ⟨.polynomial 39, [108, 107, 17], ⟨259, true, (476693/1000000)⟩⟩, ⟨.polynomial 66, [48, 54, 12], ⟨126, false, (218541/1000000)⟩⟩, ⟨.polynomial 66, [35, 55, 13], ⟨127, true, (459171/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (459171/1000000)⟩, ⟨126, false, (218541/1000000)⟩, ⟨259, true, (476693/1000000)⟩, ⟨245, true, (394851/1000000)⟩, ⟨239, true, (307549/1000000)⟩, ⟨123, true, (69941/250000)⟩, ⟨58, true, (107733/200000)⟩, ⟨14, true, (128761/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [12, 107, 30], ⟨345, true, (339923/1000000)⟩⟩, ⟨.polynomial 67, [31, 64, 65], ⟨456, true, (16181/50000)⟩⟩, ⟨.polynomial 42, [103, 65, 16], ⟨146, true, (113369/250000)⟩⟩, ⟨.polynomial 43, [66, 34, 22], ⟨469, true, (431069/1000000)⟩⟩, ⟨.polynomial 68, [14, 86], ⟨29, true, (155829/1000000)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (660077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [101, 117, 44, 129, 14, 81, 5], ⟨346, true, (204389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [102, 118, 45, 130, 53, 121, 48], ⟨368, true, (87993/500000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (87993/500000)⟩, ⟨346, true, (204389/1000000)⟩, ⟨135, false, (660077/1000000)⟩, ⟨29, true, (155829/1000000)⟩, ⟨469, true, (431069/1000000)⟩, ⟨146, true, (113369/250000)⟩, ⟨456, true, (16181/50000)⟩, ⟨345, true, (339923/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨368, true, (87993/500000)⟩, ⟨346, true, (204389/1000000)⟩, ⟨135, false, (660077/1000000)⟩, ⟨29, true, (155829/1000000)⟩, ⟨469, true, (431069/1000000)⟩, ⟨146, true, (113369/250000)⟩, ⟨456, true, (16181/50000)⟩, ⟨127, true, (459171/1000000)⟩, ⟨126, false, (218541/1000000)⟩, ⟨259, true, (476693/1000000)⟩, ⟨245, true, (394851/1000000)⟩, ⟨239, true, (307549/1000000)⟩, ⟨123, true, (69941/250000)⟩, ⟨58, true, (107733/200000)⟩, ⟨14, true, (128761/250000)⟩, ⟨28, true, (41529/125000)⟩, ⟨18, true, (101359/250000)⟩, ⟨347, true, (152921/1000000)⟩, ⟨257, true, (70977/500000)⟩, ⟨167, true, (3237/12500)⟩, ⟨78, true, (224963/1000000)⟩, ⟨17, true, (82261/250000)⟩, ⟨268, true, (18279/125000)⟩, ⟨369, true, (121549/1000000)⟩, ⟨356, true, (238707/1000000)⟩, ⟨46, true, (130069/1000000)⟩, ⟨48, true, (195601/1000000)⟩, ⟨149, true, (1551/12500)⟩, ⟨189, true, (6347/50000)⟩, ⟨139, true, (38167/250000)⟩, ⟨129, true, (6713/62500)⟩, ⟨57, true, (110351/500000)⟩, ⟨457, true, (47001/500000)⟩, ⟨247, true, (31779/200000)⟩, ⟨248, true, (52579/500000)⟩, ⟨138, true, (196831/500000)⟩, ⟨126, true, (23441/250000)⟩, ⟨246, true, (81233/500000)⟩, ⟨56, true, (210769/1000000)⟩, ⟨38, true, (87461/250000)⟩, ⟨13, true, (321479/1000000)⟩, ⟨279, false, (581099/1000000)⟩, ⟨127, false, (145987/250000)⟩, ⟨347, false, (244289/1000000)⟩, ⟨267, true, (106447/1000000)⟩, ⟨156, false, (96691/200000)⟩, ⟨469, false, (594291/1000000)⟩, ⟨157, true, (90441/500000)⟩, ⟨234, true, (117059/1000000)⟩, ⟨378, false, (263529/1000000)⟩, ⟨138, false, (330434667027/500000000000)⟩, ⟨358, false, (449529/1000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨128, false, (80517715327/100000000000)⟩, ⟨259, false, (31061/50000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨59, false, (829608249/1562500000)⟩, ⟨58, false, (23668748667/31250000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨45, false, (643516865451/1000000000000)⟩, ⟨38, false, (235357379379/500000000000)⟩, ⟨13, false, (271710743689/500000000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨34, false, (330574925649/500000000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨24, false, (33658750101/62500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (550471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 44, 45, 46, 54, 55, 57, 58, 61, 64, 65, 66, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 129, 130, 131, 132] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 22, 86, 91, 88, 33, 71], ⟨467, true, (5373/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [66, 2, 26, 90, 41, 15], ⟨16, true, (135693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 26, 40, 91, 28, 81, 76], ⟨468, true, (31223/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [66, 79, 1, 92, 34, 80, 50], ⟨567, true, (64947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [66, 4, 90, 93, 44, 20], ⟨16, true, (143617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 5, 91, 94, 92, 34, 33], ⟨169, true, (55747/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 78, 27, 94, 45, 85, 41], ⟨378, true, (16651/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 12, 43, 44, 16, 80, 76], ⟨569, true, (300689/1000000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (300689/1000000)⟩, ⟨378, true, (16651/100000)⟩, ⟨169, true, (55747/500000)⟩, ⟨16, true, (143617/1000000)⟩, ⟨567, true, (64947/500000)⟩, ⟨468, true, (31223/250000)⟩, ⟨16, true, (135693/1000000)⟩, ⟨467, true, (5373/50000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 80, 15, 41, 90, 35], ⟨479, true, (50287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [64, 13, 89, 46, 92, 39], ⟨126, true, (18889/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [64, 2, 90, 91, 20, 92], ⟨246, true, (81503/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [65, 3, 91, 92, 67, 86, 38], ⟨146, false, (107591/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,8, false⟩, [66, 4, 92, 93, 65, 82, 40], ⟨168, false, (496613/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [55, 32, 57, 3, 43, 54], ⟨269, false, (24737/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 46, 91, 31, 99, 3, 95], ⟨267, true, (107483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [67, 47, 92, 32, 26, 97, 24], ⟨279, true, (222519/500000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (222519/500000)⟩, ⟨267, true, (107483/1000000)⟩, ⟨269, false, (24737/125000)⟩, ⟨168, false, (496613/1000000)⟩, ⟨146, false, (107591/200000)⟩, ⟨246, true, (81503/500000)⟩, ⟨126, true, (18889/200000)⟩, ⟨479, true, (50287/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [68, 48, 93, 33, 39, 20, 8], ⟨679, true, (246523/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [68, 85, 10, 94, 107, 30], ⟨57, true, (225323/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [69, 86, 11, 95, 47, 87, 46], ⟨179, true, (22473/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 38, 18, 91, 67, 31, 104], ⟨237, true, (2217/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 39, 19, 92, 103, 9], ⟨247, true, (16681/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 40, 20, 93, 77, 29], ⟨127, false, (563369/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 41, 21, 94, 77, 52, 8], ⟨279, false, (278701/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [11, 42, 22, 95, 102, 58, 23], ⟨378, true, (33481/200000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (33481/200000)⟩, ⟨279, false, (278701/500000)⟩, ⟨127, false, (563369/1000000)⟩, ⟨247, true, (16681/100000)⟩, ⟨237, true, (2217/15625)⟩, ⟨179, true, (22473/200000)⟩, ⟨57, true, (225323/1000000)⟩, ⟨679, true, (246523/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨378, true, (33481/200000)⟩, ⟨279, false, (278701/500000)⟩, ⟨127, false, (563369/1000000)⟩, ⟨247, true, (16681/100000)⟩, ⟨237, true, (2217/15625)⟩, ⟨179, true, (22473/200000)⟩, ⟨57, true, (225323/1000000)⟩, ⟨679, true, (246523/1000000)⟩, ⟨279, true, (222519/500000)⟩, ⟨267, true, (107483/1000000)⟩, ⟨168, false, (496613/1000000)⟩, ⟨146, false, (107591/200000)⟩, ⟨126, true, (18889/200000)⟩, ⟨479, true, (50287/500000)⟩, ⟨569, true, (300689/1000000)⟩, ⟨169, true, (55747/500000)⟩, ⟨16, true, (143617/1000000)⟩, ⟨567, true, (64947/500000)⟩, ⟨468, true, (31223/250000)⟩, ⟨467, true, (5373/50000)⟩, ⟨368, true, (87993/500000)⟩, ⟨135, false, (660077/1000000)⟩, ⟨29, true, (155829/1000000)⟩, ⟨456, true, (16181/50000)⟩, ⟨127, true, (459171/1000000)⟩, ⟨28, true, (41529/125000)⟩, ⟨18, true, (101359/250000)⟩, ⟨347, true, (152921/1000000)⟩, ⟨257, true, (70977/500000)⟩, ⟨167, true, (3237/12500)⟩, ⟨78, true, (224963/1000000)⟩, ⟨129, true, (6713/62500)⟩, ⟨248, true, (52579/500000)⟩, ⟨347, false, (244289/1000000)⟩, ⟨156, false, (96691/200000)⟩, ⟨469, false, (594291/1000000)⟩, ⟨378, false, (263529/1000000)⟩, ⟨138, false, (330434667027/500000000000)⟩, ⟨358, false, (449529/1000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨128, false, (80517715327/100000000000)⟩, ⟨259, false, (31061/50000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨59, false, (829608249/1562500000)⟩, ⟨58, false, (23668748667/31250000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨45, false, (643516865451/1000000000000)⟩, ⟨38, false, (235357379379/500000000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨24, false, (33658750101/62500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (550471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 30, 31, 39, 40, 41, 42, 43, 44, 54, 58, 67, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [11, 29, 19, 57, 60, 23], ⟨457, true, (96511/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 30, 20, 58, 12], ⟨167, false, (67499/200000)⟩⟩, ⟨.polynomial 46, [74, 18, 63], ⟨13, true, (329617/1000000)⟩⟩, ⟨.polynomial 47, [75, 72, 23], ⟨38, true, (180993/500000)⟩⟩, ⟨.polynomial 48, [10, 34, 57], ⟨58, true, (271643/500000)⟩⟩, ⟨.polynomial 69, [73, 17, 66], ⟨123, true, (56089/200000)⟩⟩, ⟨.polynomial 49, [9, 34, 5], ⟨245, true, (16211/40000)⟩⟩, ⟨.polynomial 70, [10, 31, 64], ⟨124, true, (718981/1000000)⟩⟩]
def state19 : List Endpoint := [⟨124, true, (718981/1000000)⟩, ⟨245, true, (16211/40000)⟩, ⟨123, true, (56089/200000)⟩, ⟨58, true, (271643/500000)⟩, ⟨38, true, (180993/500000)⟩, ⟨13, true, (329617/1000000)⟩, ⟨167, false, (67499/200000)⟩, ⟨457, true, (96511/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 71, [11, 16, 21], ⟨249, true, (356211/500000)⟩⟩, ⟨.polynomial 1, [75, 74, 23], ⟨259, true, (486689/1000000)⟩⟩, ⟨.polynomial 72, [22, 19, 39], ⟨127, true, (57611/125000)⟩⟩, ⟨.polynomial 2, [20, 76, 18], ⟨279, true, (223503/500000)⟩⟩, ⟨.polynomial 3, [39, 74, 11], ⟨345, true, (10701/31250)⟩⟩, ⟨.polynomial 4, [75, 13, 66], ⟨358, true, (70681/200000)⟩⟩, ⟨.polynomial 50, [13, 33, 31], ⟨456, true, (66773/200000)⟩⟩, ⟨.polynomial 5, [72, 34, 44], ⟨146, true, (22971/50000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (22971/50000)⟩, ⟨456, true, (66773/200000)⟩, ⟨358, true, (70681/200000)⟩, ⟨345, true, (10701/31250)⟩, ⟨279, true, (223503/500000)⟩, ⟨127, true, (57611/125000)⟩, ⟨259, true, (486689/1000000)⟩, ⟨249, true, (356211/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [89, 85, 88, 11, 65], ⟨56, true, (43219/200000)⟩⟩, ⟨.polynomial 7, [14, 86, 89, 43, 66], ⟨16, true, (5809/40000)⟩⟩, ⟨.polynomial 73, [12, 50, 85, 10, 58], ⟨234, true, (11967/100000)⟩⟩, ⟨.polynomial 8, [12, 84, 10, 85, 60], ⟨246, true, (6693/40000)⟩⟩, ⟨.polynomial 51, [12, 85, 0, 51, 62], ⟨126, true, (48861/500000)⟩⟩, ⟨.polynomial 52, [18, 7, 17, 84, 71], ⟨138, true, (12849/31250)⟩⟩, ⟨.polynomial 10, [16, 8, 89, 85, 59], ⟨235, true, (113717/500000)⟩⟩, ⟨.polynomial 74, [4, 79, 26, 87, 56], ⟨248, true, (109061/1000000)⟩⟩]
def state21 : List Endpoint := [⟨248, true, (109061/1000000)⟩, ⟨235, true, (113717/500000)⟩, ⟨138, true, (12849/31250)⟩, ⟨126, true, (48861/500000)⟩, ⟨246, true, (6693/40000)⟩, ⟨234, true, (11967/100000)⟩, ⟨16, true, (5809/40000)⟩, ⟨56, true, (43219/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [84, 43, 9, 81, 35], ⟨457, true, (49141/500000)⟩⟩, ⟨.polynomial 13, [98, 78, 20, 87, 63], ⟨57, true, (226279/1000000)⟩⟩, ⟨.polynomial 16, [23, 80, 96, 89, 72], ⟨139, true, (154093/1000000)⟩⟩, ⟨.polynomial 57, [5, 81, 0, 82, 48], ⟨189, true, (33383/250000)⟩⟩, ⟨.polynomial 58, [88, 43, 12, 82, 62], ⟨149, true, (16901/125000)⟩⟩, ⟨.polynomial 75, [8, 48, 38, 13, 27], ⟨246, true, (177427/1000000)⟩⟩, ⟨.polynomial 76, [0, 45, 95, 14, 65], ⟨126, true, (5259/50000)⟩⟩, ⟨.polynomial 77, [20, 50, 40, 88, 29], ⟨247, true, (88183/500000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (88183/500000)⟩, ⟨126, true, (5259/50000)⟩, ⟨246, true, (177427/1000000)⟩, ⟨149, true, (16901/125000)⟩, ⟨189, true, (33383/250000)⟩, ⟨139, true, (154093/1000000)⟩, ⟨57, true, (226279/1000000)⟩, ⟨457, true, (49141/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 78, [0, 37, 20, 89, 34], ⟨479, true, (108967/1000000)⟩⟩, ⟨.polynomial 59, [29, 89, 63, 97, 69], ⟨48, true, (41427/200000)⟩⟩, ⟨.polynomial 79, [56, 88, 104, 24, 78], ⟨129, true, (56271/500000)⟩⟩, ⟨.polynomial 18, [22, 104, 94, 107, 99, 18, 73], ⟨46, true, (134789/1000000)⟩⟩, ⟨.polynomial 21, [13, 105, 102, 32, 104, 31, 87], ⟨356, true, (248577/1000000)⟩⟩, ⟨.polynomial 80, [8, 62, 2, 3, 28, 63, 80], ⟨89, true, (426219/1000000)⟩⟩, ⟨.polynomial 22, [104, 0, 103, 33, 28, 107, 89], ⟨569, true, (19973/62500)⟩⟩, ⟨.polynomial 81, [44, 64, 27, 65, 4, 69, 41], ⟨89, true, (216449/500000)⟩⟩]
def state23 : List Endpoint := [⟨89, true, (216449/500000)⟩, ⟨569, true, (19973/62500)⟩, ⟨89, true, (426219/1000000)⟩, ⟨356, true, (248577/1000000)⟩, ⟨46, true, (134789/1000000)⟩, ⟨129, true, (56271/500000)⟩, ⟨48, true, (41427/200000)⟩, ⟨479, true, (108967/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨89, true, (216449/500000)⟩, ⟨569, true, (19973/62500)⟩, ⟨356, true, (248577/1000000)⟩, ⟨46, true, (134789/1000000)⟩, ⟨129, true, (56271/500000)⟩, ⟨48, true, (41427/200000)⟩, ⟨479, true, (108967/1000000)⟩, ⟨247, true, (88183/500000)⟩, ⟨126, true, (5259/50000)⟩, ⟨246, true, (177427/1000000)⟩, ⟨149, true, (16901/125000)⟩, ⟨189, true, (33383/250000)⟩, ⟨139, true, (154093/1000000)⟩, ⟨57, true, (226279/1000000)⟩, ⟨457, true, (49141/500000)⟩, ⟨248, true, (109061/1000000)⟩, ⟨138, true, (12849/31250)⟩, ⟨16, true, (5809/40000)⟩, ⟨56, true, (43219/200000)⟩, ⟨146, true, (22971/50000)⟩, ⟨358, true, (70681/200000)⟩, ⟨279, true, (223503/500000)⟩, ⟨38, true, (180993/500000)⟩, ⟨13, true, (329617/1000000)⟩, ⟨167, false, (67499/200000)⟩, ⟨279, false, (278701/500000)⟩, ⟨127, false, (563369/1000000)⟩, ⟨237, true, (2217/15625)⟩, ⟨267, true, (107483/1000000)⟩, ⟨168, false, (496613/1000000)⟩, ⟨146, false, (107591/200000)⟩, ⟨169, true, (55747/500000)⟩, ⟨567, true, (64947/500000)⟩, ⟨468, true, (31223/250000)⟩, ⟨467, true, (5373/50000)⟩, ⟨135, false, (660077/1000000)⟩, ⟨78, true, (224963/1000000)⟩, ⟨347, false, (244289/1000000)⟩, ⟨156, false, (96691/200000)⟩, ⟨138, false, (330434667027/500000000000)⟩, ⟨358, false, (449529/1000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨128, false, (80517715327/100000000000)⟩, ⟨259, false, (31061/50000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨58, false, (23668748667/31250000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨45, false, (643516865451/1000000000000)⟩, ⟨38, false, (235357379379/500000000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨24, false, (33658750101/62500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (550471/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 23, 24, 26, 28, 36, 37, 38, 41, 42, 44, 49, 50, 51, 55, 57, 58, 59, 61, 70, 73, 74, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [28, 0, 21, 69, 65, 36, 52], ⟨679, true, (128631/500000)⟩⟩, ⟨.polynomial 82, [57, 69, 17, 67, 21, 9, 36], ⟨268, true, (159871/1000000)⟩⟩, ⟨.polynomial 83, [63, 23, 33, 29, 14, 30, 28], ⟨369, true, (13127/100000)⟩⟩, ⟨.polynomial 27, [74, 23, 60, 76, 8, 65, 44], ⟨78, true, (229849/1000000)⟩⟩, ⟨.polynomial 28, [23, 66, 38, 67, 62, 6, 45], ⟨167, true, (139031/500000)⟩⟩, ⟨.polynomial 28, [24, 67, 39, 68, 63, 7, 29], ⟨345, true, (370367/1000000)⟩⟩, ⟨.polynomial 84, [40, 26, 63, 8, 39, 68, 47], ⟨678, true, (80873/500000)⟩⟩, ⟨.polynomial 30, [80, 64, 27, 78, 29, 21, 53], ⟨347, true, (157957/1000000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (157957/1000000)⟩, ⟨678, true, (80873/500000)⟩, ⟨345, true, (370367/1000000)⟩, ⟨167, true, (139031/500000)⟩, ⟨78, true, (229849/1000000)⟩, ⟨369, true, (13127/100000)⟩, ⟨268, true, (159871/1000000)⟩, ⟨679, true, (128631/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [31, 65, 24, 79, 30, 66, 45], ⟨18, true, (419821/1000000)⟩⟩, ⟨.polynomial 85, [73, 17, 24, 70, 76, 28, 38], ⟨234, true, (25231/200000)⟩⟩, ⟨.polynomial 86, [82, 28, 12], ⟨35, true, (69709/125000)⟩⟩, ⟨.polynomial 33, [83, 28, 72], ⟨13, true, (13249/40000)⟩⟩, ⟨.polynomial 36, [25, 8, 66], ⟨58, true, (68641/125000)⟩⟩, ⟨.polynomial 65, [81, 21, 74], ⟨123, true, (14559/50000)⟩⟩, ⟨.polynomial 87, [23, 22, 33], ⟨124, true, (742027/1000000)⟩⟩, ⟨.polynomial 39, [81, 80, 16], ⟨259, true, (15799/31250)⟩⟩]
def state25 : List Endpoint := [⟨259, true, (15799/31250)⟩, ⟨124, true, (742027/1000000)⟩, ⟨123, true, (14559/50000)⟩, ⟨58, true, (68641/125000)⟩, ⟨13, true, (13249/40000)⟩, ⟨35, true, (69709/125000)⟩, ⟨234, true, (25231/200000)⟩, ⟨18, true, (419821/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [42, 44, 11], ⟨126, false, (5557/31250)⟩⟩, ⟨.polynomial 66, [25, 45, 12], ⟨127, true, (19629/40000)⟩⟩, ⟨.polynomial 67, [32, 52, 50], ⟨456, true, (83909/250000)⟩⟩, ⟨.polynomial 42, [77, 53, 14], ⟨146, true, (239261/500000)⟩⟩, ⟨.polynomial 42, [50, 54, 15], ⟨147, false, (152433/1000000)⟩⟩, ⟨.polynomial 43, [55, 27, 20], ⟨469, true, (473689/1000000)⟩⟩, ⟨.polynomial 88, [54, 76, 15], ⟨568, true, (1202/3125)⟩⟩, ⟨.polynomial 45, [17], ⟨135, false, (629633/1000000)⟩⟩]
def state26 : List Endpoint := [⟨135, false, (629633/1000000)⟩, ⟨568, true, (1202/3125)⟩, ⟨469, true, (473689/1000000)⟩, ⟨147, false, (152433/1000000)⟩, ⟨146, true, (239261/500000)⟩, ⟨456, true, (83909/250000)⟩, ⟨127, true, (19629/40000)⟩, ⟨126, false, (5557/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 33, 27, 98, 46, 91, 88], ⟨368, true, (181619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 23, 94, 99, 96, 32, 82], ⟨467, true, (22259/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [76, 1, 95, 98, 14, 17], ⟨16, true, (29677/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [77, 2, 96, 99, 97, 39, 38], ⟨169, true, (56539/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [77, 42, 41, 99, 50, 92, 48], ⟨378, true, (85857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 9, 37, 38, 13, 88, 84], ⟨569, true, (328653/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,8, false⟩, [73, 0, 95, 96, 72, 86, 41], ⟨168, false, (247813/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [57, 26, 59, 39, 35, 56], ⟨269, false, (15447/100000)⟩⟩]
def state27 : List Endpoint := [⟨269, false, (15447/100000)⟩, ⟨168, false, (247813/500000)⟩, ⟨569, true, (328653/1000000)⟩, ⟨378, true, (85857/500000)⟩, ⟨169, true, (56539/500000)⟩, ⟨16, true, (29677/200000)⟩, ⟨467, true, (22259/200000)⟩, ⟨368, true, (181619/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨269, false, (15447/100000)⟩, ⟨168, false, (247813/500000)⟩, ⟨569, true, (328653/1000000)⟩, ⟨378, true, (85857/500000)⟩, ⟨169, true, (56539/500000)⟩, ⟨16, true, (29677/200000)⟩, ⟨467, true, (22259/200000)⟩, ⟨368, true, (181619/1000000)⟩, ⟨135, false, (629633/1000000)⟩, ⟨568, true, (1202/3125)⟩, ⟨469, true, (473689/1000000)⟩, ⟨147, false, (152433/1000000)⟩, ⟨456, true, (83909/250000)⟩, ⟨127, true, (19629/40000)⟩, ⟨126, false, (5557/31250)⟩, ⟨124, true, (742027/1000000)⟩, ⟨123, true, (14559/50000)⟩, ⟨58, true, (68641/125000)⟩, ⟨35, true, (69709/125000)⟩, ⟨234, true, (25231/200000)⟩, ⟨18, true, (419821/1000000)⟩, ⟨347, true, (157957/1000000)⟩, ⟨167, true, (139031/500000)⟩, ⟨78, true, (229849/1000000)⟩, ⟨369, true, (13127/100000)⟩, ⟨679, true, (128631/500000)⟩, ⟨356, true, (248577/1000000)⟩, ⟨129, true, (56271/500000)⟩, ⟨126, true, (5259/50000)⟩, ⟨246, true, (177427/1000000)⟩, ⟨149, true, (16901/125000)⟩, ⟨139, true, (154093/1000000)⟩, ⟨457, true, (49141/500000)⟩, ⟨248, true, (109061/1000000)⟩, ⟨138, true, (12849/31250)⟩, ⟨279, false, (278701/500000)⟩, ⟨267, true, (107483/1000000)⟩, ⟨347, false, (244289/1000000)⟩, ⟨156, false, (96691/200000)⟩, ⟨138, false, (330434667027/500000000000)⟩, ⟨358, false, (449529/1000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨128, false, (80517715327/100000000000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 31, 34, 36, 40, 41, 42, 44, 46, 47, 48, 57, 60, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [35, 25, 59, 36, 44, 11, 30], ⟨146, false, (267903/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [42, 33, 57, 22, 63, 30, 61], ⟨267, true, (55233/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [43, 34, 58, 23, 33, 32, 52], ⟨179, true, (115089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [44, 35, 59, 24, 27, 13, 5], ⟨679, true, (271467/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [44, 53, 7, 60, 22, 21], ⟨57, true, (114489/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,6, false⟩, [45, 54, 8, 61, 31, 14], ⟨567, true, (131001/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 28, 12, 59, 25, 22, 68], ⟨237, true, (151371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 29, 13, 60, 22, 36], ⟨247, true, (92463/500000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (92463/500000)⟩, ⟨237, true, (151371/1000000)⟩, ⟨567, true, (131001/1000000)⟩, ⟨57, true, (114489/500000)⟩, ⟨679, true, (271467/1000000)⟩, ⟨179, true, (115089/1000000)⟩, ⟨267, true, (55233/500000)⟩, ⟨146, false, (267903/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [7, 30, 14, 61, 52, 22], ⟨127, false, (109841/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [8, 31, 15, 62, 52, 36, 9], ⟨279, false, (540569/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [9, 32, 16, 63, 68, 44, 17], ⟨378, true, (174469/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [10, 33, 17, 64, 65, 23], ⟨457, true, (100437/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [11, 34, 18, 65, 11], ⟨167, false, (331511/1000000)⟩⟩, ⟨.polynomial 46, [79, 18, 68], ⟨13, true, (66877/200000)⟩⟩, ⟨.polynomial 47, [80, 77, 21], ⟨38, true, (367619/1000000)⟩⟩, ⟨.polynomial 48, [10, 38, 64], ⟨58, true, (551827/1000000)⟩⟩]
def state29 : List Endpoint := [⟨58, true, (551827/1000000)⟩, ⟨38, true, (367619/1000000)⟩, ⟨13, true, (66877/200000)⟩, ⟨167, false, (331511/1000000)⟩, ⟨457, true, (100437/1000000)⟩, ⟨378, true, (174469/1000000)⟩, ⟨279, false, (540569/1000000)⟩, ⟨127, false, (109841/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 70, [8, 29, 69], ⟨124, true, (768651/1000000)⟩⟩, ⟨.polynomial 72, [45, 15, 39], ⟨127, true, (123427/250000)⟩⟩, ⟨.polynomial 2, [16, 77, 14], ⟨279, true, (474933/1000000)⟩⟩, ⟨.polynomial 2, [9, 17, 78], ⟨679, false, (337103/1000000)⟩⟩, ⟨.polynomial 4, [76, 9, 69], ⟨358, true, (360469/1000000)⟩⟩, ⟨.polynomial 50, [9, 27, 15], ⟨456, true, (342733/1000000)⟩⟩, ⟨.polynomial 5, [75, 28, 44], ⟨146, true, (482357/1000000)⟩⟩, ⟨.polynomial 73, [39, 56, 84, 6, 65], ⟨234, true, (128221/1000000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (128221/1000000)⟩, ⟨146, true, (482357/1000000)⟩, ⟨456, true, (342733/1000000)⟩, ⟨358, true, (360469/1000000)⟩, ⟨679, false, (337103/1000000)⟩, ⟨279, true, (474933/1000000)⟩, ⟨127, true, (123427/250000)⟩, ⟨124, true, (768651/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨234, true, (128221/1000000)⟩, ⟨146, true, (482357/1000000)⟩, ⟨456, true, (342733/1000000)⟩, ⟨358, true, (360469/1000000)⟩, ⟨679, false, (337103/1000000)⟩, ⟨279, true, (474933/1000000)⟩, ⟨127, true, (123427/250000)⟩, ⟨124, true, (768651/1000000)⟩, ⟨58, true, (551827/1000000)⟩, ⟨38, true, (367619/1000000)⟩, ⟨13, true, (66877/200000)⟩, ⟨167, false, (331511/1000000)⟩, ⟨279, false, (540569/1000000)⟩, ⟨127, false, (109841/200000)⟩, ⟨247, true, (92463/500000)⟩, ⟨237, true, (151371/1000000)⟩, ⟨179, true, (115089/1000000)⟩, ⟨267, true, (55233/500000)⟩, ⟨146, false, (267903/500000)⟩, ⟨168, false, (247813/500000)⟩, ⟨169, true, (56539/500000)⟩, ⟨467, true, (22259/200000)⟩, ⟨135, false, (629633/1000000)⟩, ⟨123, true, (14559/50000)⟩, ⟨18, true, (419821/1000000)⟩, ⟨167, true, (139031/500000)⟩, ⟨78, true, (229849/1000000)⟩, ⟨129, true, (56271/500000)⟩, ⟨149, true, (16901/125000)⟩, ⟨347, false, (244289/1000000)⟩, ⟨156, false, (96691/200000)⟩, ⟨138, false, (330434667027/500000000000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨15, false, (21246324237/40000000000)⟩, ⟨14, false, (705319/1000000)⟩, ⟨35, false, (23997983133/31250000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (323850067877/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (50767687219/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (550471/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 21, 22, 23, 25, 28, 30, 32, 40, 44, 46, 47, 51, 54, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 89, [6, 48, 27, 17, 12], ⟨126, true, (3373/31250)⟩⟩, ⟨.polynomial 52, [11, 4, 10, 47, 38], ⟨138, true, (105119/250000)⟩⟩, ⟨.polynomial 10, [25, 5, 52, 48, 33], ⟨235, true, (236287/1000000)⟩⟩, ⟨.polynomial 74, [3, 44, 17, 50, 32], ⟨248, true, (59607/500000)⟩⟩, ⟨.polynomial 56, [47, 25, 6, 46, 22], ⟨457, true, (101669/1000000)⟩⟩, ⟨.polynomial 15, [61, 33, 58, 12, 41], ⟨129, true, (59589/500000)⟩⟩, ⟨.polynomial 16, [16, 45, 59, 52, 41], ⟨139, true, (9683/62500)⟩⟩, ⟨.polynomial 58, [50, 27, 8, 46, 37], ⟨149, true, (70143/500000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (70143/500000)⟩, ⟨139, true, (9683/62500)⟩, ⟨129, true, (59589/500000)⟩, ⟨457, true, (101669/1000000)⟩, ⟨248, true, (59607/500000)⟩, ⟨235, true, (236287/1000000)⟩, ⟨138, true, (105119/250000)⟩, ⟨126, true, (3373/31250)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 75, [7, 29, 25, 9, 19], ⟨246, true, (196967/1000000)⟩⟩, ⟨.polynomial 90, [26, 29, 57, 34, 13], ⟨126, true, (56883/500000)⟩⟩, ⟨.polynomial 77, [16, 31, 27, 52, 21], ⟨247, true, (196737/1000000)⟩⟩, ⟨.polynomial 21, [8, 63, 60, 20, 62, 19, 49], ⟨356, true, (25363/100000)⟩⟩, ⟨.polynomial 91, [2, 38, 29, 36, 18, 64, 23], ⟨28, true, (44659/125000)⟩⟩, ⟨.polynomial 91, [24, 51, 3, 39, 19, 65, 30], ⟨18, false, (309703/500000)⟩⟩, ⟨.polynomial 81, [30, 1, 19, 38, 8, 40, 27], ⟨89, true, (30487/62500)⟩⟩, ⟨.polynomial 23, [32, 0, 20, 67, 63, 41, 53], ⟨679, true, (14091/50000)⟩⟩]
def state32 : List Endpoint := [⟨679, true, (14091/50000)⟩, ⟨89, true, (30487/62500)⟩, ⟨18, false, (309703/500000)⟩, ⟨28, true, (44659/125000)⟩, ⟨356, true, (25363/100000)⟩, ⟨247, true, (196737/1000000)⟩, ⟨126, true, (56883/500000)⟩, ⟨246, true, (196967/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 82, [56, 67, 14, 65, 19, 6, 38], ⟨268, true, (5471/31250)⟩⟩, ⟨.polynomial 83, [61, 22, 37, 32, 10, 34, 30], ⟨369, true, (142751/1000000)⟩⟩, ⟨.polynomial 28, [19, 63, 39, 64, 60, 6, 50], ⟨167, true, (288549/1000000)⟩⟩, ⟨.polynomial 62, [29, 60, 17, 73, 28, 61, 5], ⟨347, true, (168533/1000000)⟩⟩, ⟨.polynomial 85, [67, 10, 16, 64, 70, 21, 39], ⟨234, true, (67113/500000)⟩⟩, ⟨.polynomial 65, [72, 11, 65], ⟨123, true, (149883/500000)⟩⟩, ⟨.polynomial 37, [73, 70, 4], ⟨239, true, (328751/1000000)⟩⟩, ⟨.polynomial 87, [14, 13, 24], ⟨124, true, (79309/100000)⟩⟩]
def state33 : List Endpoint := [⟨124, true, (79309/100000)⟩, ⟨239, true, (328751/1000000)⟩, ⟨123, true, (149883/500000)⟩, ⟨234, true, (67113/500000)⟩, ⟨347, true, (168533/1000000)⟩, ⟨167, true, (288549/1000000)⟩, ⟨369, true, (142751/1000000)⟩, ⟨268, true, (5471/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨124, true, (79309/100000)⟩, ⟨239, true, (328751/1000000)⟩, ⟨123, true, (149883/500000)⟩, ⟨234, true, (67113/500000)⟩, ⟨347, true, (168533/1000000)⟩, ⟨167, true, (288549/1000000)⟩, ⟨268, true, (5471/31250)⟩, ⟨679, true, (14091/50000)⟩, ⟨247, true, (196737/1000000)⟩, ⟨126, true, (56883/500000)⟩, ⟨246, true, (196967/1000000)⟩, ⟨149, true, (70143/500000)⟩, ⟨129, true, (59589/500000)⟩, ⟨457, true, (101669/1000000)⟩, ⟨267, true, (55233/500000)⟩, ⟨467, true, (22259/200000)⟩, ⟨345, false, (449529/1000000)⟩, ⟨249, false, (173629/200000)⟩, ⟨124, false, (41888387681/50000000000)⟩, ⟨28, false, (26486123871/62500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 8, 13, 14, 15, 16, 18, 19, 41, 45, 56, 57, 58, 62, 65, 66, 69, 72, 73, 76, 78, 79] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 87, [18, 10, 9], ⟨146, false, (105407/200000)⟩⟩, ⟨.polynomial 92, [19, 9, 22], ⟨127, false, (548031/1000000)⟩⟩, ⟨.polynomial 66, [11, 16, 7], ⟨127, true, (512781/1000000)⟩⟩, ⟨.polynomial 42, [24, 18, 8], ⟨146, true, (123211/250000)⟩⟩, ⟨.polynomial 42, [3, 19, 9], ⟨147, false, (127191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [24, 11, 30, 32, 31, 13, 25], ⟨467, true, (23153/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [24, 2, 15, 16, 24], ⟨246, false, (115579/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, false⟩, [25, 28, 4, 15, 10, 9], ⟨237, true, (19069/125000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (19069/125000)⟩, ⟨246, false, (115579/500000)⟩, ⟨467, true, (23153/200000)⟩, ⟨147, false, (127191/1000000)⟩, ⟨146, true, (123211/250000)⟩, ⟨127, true, (512781/1000000)⟩, ⟨127, false, (548031/1000000)⟩, ⟨146, false, (105407/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [26, 29, 5, 16, 25, 20], ⟨279, false, (134979/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [7, 14, 23, 18, 9, 17], ⟨246, true, (100351/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [1, 17, 33, 24, 2, 11], ⟨236, true, (46769/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [2, 18, 34, 25, 29, 6, 22], ⟨146, false, (8051/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [28, 25, 34, 16, 1, 2, 36], ⟨267, true, (115403/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [1, 18, 7, 34, 6, 22], ⟨267, false, (55971/500000)⟩⟩]
def state35 : List Endpoint := [⟨267, false, (55971/500000)⟩, ⟨267, true, (115403/1000000)⟩, ⟨146, false, (8051/15625)⟩, ⟨236, true, (46769/500000)⟩, ⟨246, true, (100351/500000)⟩, ⟨279, false, (134979/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 1) (u := 0) (low := (115403/1000000)) (high := (55971/500000))
    hstate35 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpmp
