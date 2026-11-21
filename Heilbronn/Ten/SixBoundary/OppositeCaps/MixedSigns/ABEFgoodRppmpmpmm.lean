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

/-! The scalar contradiction of the AB/EF route Rppmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,8) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,8) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 2, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 2, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,8) true) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (2,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (34346151037/250000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (562965301573/3781250000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (412811401053/1375000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨34, true, (297541263141/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (279807260977/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((279807260977/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (303150748583/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((303150748583/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (18396491903/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((18396491903/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,1) true (1225245609/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((1225245609/1953125000))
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
    cap_seed hs (0,4,8) false (300353/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((300353/500000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (34346151037/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-34346151037/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (4,5,1) true (28060992641/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-28060992641/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,8,9) true (562965301573/3781250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-562965301573/3781250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (412811401053/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-412811401053/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (124222057629/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-124222057629/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (297541263141/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-297541263141/1000000000000))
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
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (1,[57, 458]), (-1,[58, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (1,[789, 245]), (-1,[589, 247]), (-1,[579, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 3 5 8 9
def clause : Clause := [[(-1,[358, 269]), (-1,[589, 236]), (-1,[389, 256]), (1,[359, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 9 0 3 4 8
def clause : Clause := [[(1,[34, 289]), (-1,[348, 29]), (-1,[48, 239]), (-1,[38, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [[(-1,[457, 138]), (-1,[578, 134]), (-1,[478, 135]), (1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(1,[357, 148]), (-1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (1,[489, 257]), (-1,[289, 457]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (1,[17, 458]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (-1,[479, 58]), (1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 8 4 1 6 7
def clause : Clause := [[(-1,[146, 578]), (1,[167, 458]), (-1,[467, 158]), (-1,[147, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def terms : SignedPoly := earSupportTerms (0,6,4,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨0,3,4,8,9⟩
def clause : Clause := [[(1,[34, 89]), (-1,[38, 49]), (-1,[39, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(-1,[345, 578]), (1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [[(-1,[245, 19]), (1,[459, 12]), (-1,[259, 14]), (1,[249, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (1,[569, 124]), (-1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [[(-1,[34, 578]), (-1,[348, 57]), (1,[48, 357]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [[(-1,[234, 578]), (-1,[348, 257]), (1,[248, 357]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(1,[137]), (1,[378]), (-1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C133

namespace C134
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨2,0,1,7,9⟩
def clause : Clause := [[(-1,[12, 279]), (-1,[27, 129]), (1,[29, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨1,4,6,8,9⟩
def clause : Clause := [[(1,[146, 189]), (-1,[148, 169]), (-1,[149, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(1,[257, 789]), (-1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(-1,[347, 578]), (1,[357, 478]), (-1,[378, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(1,[347, 167]), (-1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 2 9 4 5 1 8
def clause : Clause := [[(-1,[145, 289]), (1,[158, 249]), (-1,[148, 259]), (-1,[458, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 6 2 1 7 9
def clause : Clause := [[(1,[127, 369]), (-1,[179, 236]), (-1,[279, 136]), (-1,[129, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(-1,[134, 578]), (1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (1,[489, 567]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C174

namespace C175
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C175

namespace C176
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨2,4,5,1,9⟩
def clause : Clause := [[(-1,[245, 129]), (-1,[124, 259]), (1,[249, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨4,5,1,6,9⟩
def clause : Clause := [[(1,[145, 469]), (-1,[456, 149]), (-1,[459, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(1,[257, 178]), (-1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(1,[357, 178]), (-1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(-1,[367, 789]), (-1,[378, 679]), (1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (1,[478, 679]), (-1,[479, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨9,2,5,7,8⟩
def clause : Clause := [[(-1,[259, 789]), (1,[279, 589]), (-1,[289, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨9,4,6,7,8⟩
def clause : Clause := [[(-1,[469, 789]), (-1,[479, 689]), (1,[489, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (-1,[179, 689]), (1,[189, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (1,[679, 24]), (-1,[279, 46]), (-1,[269, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 0 6 2 5 7 9
def clause : Clause := [[(-1,[257, 69]), (-1,[579, 26]), (1,[279, 56]), (-1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 2 4 5 1 8 9
def clause : Clause := [[(1,[158, 249]), (-1,[189, 245]), (-1,[589, 124]), (-1,[159, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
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
def rel : Relation := Relation.six 2 1 3 4 5 7
def clause : Clause := [[(1,[345, 127]), (-1,[457, 123]), (-1,[357, 124]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 2 1 4 7 8 9
def clause : Clause := [[(-1,[478, 129]), (-1,[789, 124]), (1,[489, 127]), (-1,[479, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 2 6 4 5 7 8
def clause : Clause := [[(-1,[457, 268]), (-1,[578, 246]), (-1,[478, 256]), (1,[458, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 2 7 3 4 8 9
def clause : Clause := [[(-1,[348, 279]), (-1,[489, 237]), (-1,[389, 247]), (1,[349, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 2 9 3 1 7 8
def clause : Clause := [[(1,[137, 289]), (-1,[178, 239]), (-1,[378, 129]), (-1,[138, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (1,[157, 249]), (-1,[147, 259]), (-1,[457, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 3 4 2 1 6 7
def clause : Clause := [[(-1,[126, 347]), (-1,[167, 234]), (-1,[267, 134]), (1,[127, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (1,[567, 124]), (-1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 4 6 2 5 1 7
def clause : Clause := [[(-1,[125, 467]), (-1,[157, 246]), (1,[127, 456]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 5 1 2 7 8 9
def clause : Clause := [[(-1,[278, 159]), (-1,[789, 125]), (-1,[289, 157]), (1,[279, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 5 1 3 6 8 9
def clause : Clause := [[(-1,[368, 159]), (1,[689, 135]), (-1,[389, 156]), (-1,[369, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 5 1 6 7 8 9
def clause : Clause := [[(-1,[678, 159]), (-1,[789, 156]), (-1,[689, 157]), (1,[679, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 5 6 3 7 8 9
def clause : Clause := [[(-1,[378, 569]), (-1,[789, 356]), (-1,[389, 567]), (1,[379, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C215

namespace C216
def rel : Relation := Relation.six 5 7 3 4 6 8
def clause : Clause := [[(-1,[346, 578]), (1,[468, 357]), (-1,[368, 457]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C216

namespace C217
def rel : Relation := Relation.six 6 7 2 5 1 9
def clause : Clause := [[(1,[125, 679]), (-1,[159, 267]), (-1,[129, 567]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C217

namespace C218
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(1,[145, 679]), (-1,[159, 467]), (-1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C218

namespace C219
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (-1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C219

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause, C216.clause, C217.clause, C218.clause, C219.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C78.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C79.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C79.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 6 4 9 1 true (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,6,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,6,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (6,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (6,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C133.terms (by
      have h := p.upper_area.2
      norm_num [C133.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C175.terms (by
      have h := p.upper_area.1
      norm_num [C175.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel false (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel false (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel true (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel true (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel false (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel true (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel false (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel true (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel true (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel true (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel true (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel false (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel true (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel false (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel false (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel false (by decide) (by decide +kernel)),
    (by rw [← C216.index_eq]; exact equation_clause hs C216.rel true (by decide) (by decide +kernel)),
    (by rw [← C217.index_eq]; exact equation_clause hs C217.rel true (by decide) (by decide +kernel)),
    (by rw [← C218.index_eq]; exact equation_clause hs C218.rel true (by decide) (by decide +kernel)),
    (by rw [← C219.index_eq]; exact equation_clause hs C219.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 81, 67], ⟨268, false, (313859/1000000)⟩⟩, ⟨.polynomial 1, [19, 72, 39], ⟨17, false, (34739/62500)⟩⟩, ⟨.polynomial 2, [59, 57, 34], ⟨125, true, (40423/125000)⟩⟩, ⟨.polynomial 3, [5, 45, 33], ⟨478, false, (18193/100000)⟩⟩, ⟨.polynomial 4, [82, 71, 80, 73, 24], ⟨56, true, (5383/40000)⟩⟩, ⟨.polynomial 5, [88, 59, 87, 63, 17], ⟨29, true, (2607/25000)⟩⟩, ⟨.polynomial 6, [71, 65, 69, 66, 14], ⟨234, true, (54257/500000)⟩⟩, ⟨.polynomial 7, [68, 58, 65, 64, 16], ⟨246, true, (201/1600)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (201/1600)⟩, ⟨234, true, (54257/500000)⟩, ⟨29, true, (2607/25000)⟩, ⟨56, true, (5383/40000)⟩, ⟨478, false, (18193/100000)⟩, ⟨125, true, (40423/125000)⟩, ⟨17, false, (34739/62500)⟩, ⟨268, false, (313859/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 56, 83, 58, 31], ⟨358, true, (15919/100000)⟩⟩, ⟨.polynomial 9, [88, 55, 85, 58, 30], ⟨346, true, (56207/500000)⟩⟩, ⟨.polynomial 10, [87, 1, 85, 57, 32], ⟨138, true, (50743/250000)⟩⟩, ⟨.polynomial 11, [4, 58, 76, 61, 17], ⟨235, true, (74249/500000)⟩⟩, ⟨.polynomial 12, [95, 50, 83, 72, 30], ⟨247, true, (121981/1000000)⟩⟩, ⟨.polynomial 13, [6, 46, 71, 61, 18], ⟨248, true, (58417/500000)⟩⟩, ⟨.polynomial 14, [74, 55, 0, 58, 27], ⟨148, true, (152187/500000)⟩⟩, ⟨.polynomial 15, [1, 55, 73, 56, 15], ⟨245, true, (73083/200000)⟩⟩]
def state1 : List Endpoint := [⟨245, true, (73083/200000)⟩, ⟨148, true, (152187/500000)⟩, ⟨248, true, (58417/500000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨235, true, (74249/500000)⟩, ⟨138, true, (50743/250000)⟩, ⟨346, true, (56207/500000)⟩, ⟨358, true, (15919/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [2, 56, 74, 57, 29], ⟨489, true, (74091/250000)⟩⟩, ⟨.polynomial 16, [7, 58, 65, 60, 24], ⟨468, true, (52899/500000)⟩⟩, ⟨.polynomial 17, [25, 14, 66, 60, 59], ⟨347, false, (32223/100000)⟩⟩, ⟨.polynomial 18, [97, 60, 92, 10, 26], ⟨58, true, (337911/1000000)⟩⟩, ⟨.polynomial 19, [93, 50, 0, 62, 22], ⟨57, true, (155933/1000000)⟩⟩, ⟨.polynomial 20, [9, 62, 5, 12, 28], ⟨258, true, (183869/1000000)⟩⟩, ⟨.polynomial 21, [0, 62, 78, 63, 35], ⟨589, true, (27519/200000)⟩⟩, ⟨.polynomial 22, [70, 64, 14, 67, 30], ⟨158, true, (138057/500000)⟩⟩]
def state2 : List Endpoint := [⟨158, true, (138057/500000)⟩, ⟨589, true, (27519/200000)⟩, ⟨258, true, (183869/1000000)⟩, ⟨57, true, (155933/1000000)⟩, ⟨58, true, (337911/1000000)⟩, ⟨347, false, (32223/100000)⟩, ⟨468, true, (52899/500000)⟩, ⟨489, true, (74091/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [106, 61, 92, 84, 42], ⟨129, true, (98663/1000000)⟩⟩, ⟨.polynomial 24, [102, 10, 97, 14, 31], ⟨18, true, (33017/200000)⟩⟩, ⟨.polynomial 25, [103, 57, 94, 73, 42], ⟨139, true, (21793/200000)⟩⟩, ⟨.polynomial 26, [102, 68, 7, 75, 31], ⟨48, true, (13197/62500)⟩⟩, ⟨.polynomial 26, [103, 69, 8, 76, 45], ⟨358, true, (181897/1000000)⟩⟩, ⟨.polynomial 27, [104, 12, 95, 77, 46], ⟨389, true, (160697/1000000)⟩⟩, ⟨.polynomial 28, [88, 61, 5, 70, 39], ⟨149, true, (102341/1000000)⟩⟩, ⟨.polynomial 29, [15, 106, 72, 115, 17, 109, 54], ⟨258, true, (238623/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (238623/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨389, true, (160697/1000000)⟩, ⟨358, true, (181897/1000000)⟩, ⟨48, true, (13197/62500)⟩, ⟨139, true, (21793/200000)⟩, ⟨18, true, (33017/200000)⟩, ⟨129, true, (98663/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [82, 99, 73, 108, 80, 27, 36], ⟨46, true, (124467/1000000)⟩⟩, ⟨.polynomial 31, [26, 100, 25, 108, 97, 5, 57], ⟨346, true, (129593/1000000)⟩⟩, ⟨.polynomial 32, [3, 114, 9, 6, 92, 8, 46], ⟨89, true, (188943/1000000)⟩⟩, ⟨.polynomial 33, [32, 102, 90, 15, 92, 9, 59], ⟨156, true, (123/800)⟩⟩, ⟨.polynomial 34, [93, 1, 87, 16, 92, 103, 60], ⟨569, true, (149931/1000000)⟩⟩, ⟨.polynomial 35, [83, 95, 65, 30, 10, 29, 49], ⟨369, true, (101783/1000000)⟩⟩, ⟨.polynomial 36, [68, 96, 15, 25, 67, 24, 51], ⟨789, true, (13361/100000)⟩⟩, ⟨.polynomial 37, [115, 7, 106, 27, 114, 96, 64], ⟨368, true, (93921/1000000)⟩⟩]
def state4 : List Endpoint := [⟨368, true, (93921/1000000)⟩, ⟨789, true, (13361/100000)⟩, ⟨369, true, (101783/1000000)⟩, ⟨569, true, (149931/1000000)⟩, ⟨156, true, (123/800)⟩, ⟨89, true, (188943/1000000)⟩, ⟨346, true, (129593/1000000)⟩, ⟨46, true, (124467/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [11, 91, 17, 104, 10, 97, 39], ⟨359, true, (28457/200000)⟩⟩, ⟨.polynomial 39, [89, 35, 13, 103, 116, 99, 64], ⟨289, true, (67303/200000)⟩⟩, ⟨.polynomial 40, [84, 31, 72, 91, 77, 89, 44], ⟨137, true, (1769/6250)⟩⟩, ⟨.polynomial 41, [73, 92, 88, 87, 14, 81, 44], ⟨357, true, (60049/500000)⟩⟩, ⟨.polynomial 42, [122, 79, 15, 115, 119, 86, 59], ⟨347, true, (21741/200000)⟩⟩, ⟨.polynomial 43, [122, 80, 34, 116, 120, 83, 26], ⟨18, true, (109813/500000)⟩⟩, ⟨.polynomial 44, [121, 80, 16, 117, 120, 81, 27], ⟨89, true, (8297/40000)⟩⟩, ⟨.polynomial 45, [33, 42, 19, 104, 127, 90, 73], ⟨568, true, (176243/1000000)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (176243/1000000)⟩, ⟨89, true, (8297/40000)⟩, ⟨18, true, (109813/500000)⟩, ⟨347, true, (21741/200000)⟩, ⟨357, true, (60049/500000)⟩, ⟨137, true, (1769/6250)⟩, ⟨289, true, (67303/200000)⟩, ⟨359, true, (28457/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [41, 12, 97, 105, 113, 91, 60], ⟨356, true, (158313/1000000)⟩⟩, ⟨.polynomial 47, [35, 78, 7, 91, 107, 79, 49], ⟨257, true, (190673/1000000)⟩⟩, ⟨.polynomial 48, [122, 80, 88, 30, 121, 26, 52], ⟨17, true, (9029/40000)⟩⟩, ⟨.polynomial 49, [122, 28, 85, 31, 121, 81, 53], ⟨79, true, (190713/1000000)⟩⟩, ⟨.polynomial 50, [45, 28, 112, 23, 117, 93, 58], ⟨258, true, (136477/500000)⟩⟩, ⟨.polynomial 51, [92, 83, 89, 29, 91, 5, 55], ⟨167, true, (184861/1000000)⟩⟩, ⟨.polynomial 52, [114, 121, 126, 106, 136, 36, 80], ⟨168, true, (156201/1000000)⟩⟩, ⟨.polynomial 53, [113, 122, 125, 107, 49, 37, 81], ⟨689, true, (158059/1000000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (158059/1000000)⟩, ⟨168, true, (156201/1000000)⟩, ⟨167, true, (184861/1000000)⟩, ⟨258, true, (136477/500000)⟩, ⟨79, true, (190713/1000000)⟩, ⟨17, true, (9029/40000)⟩, ⟨257, true, (190673/1000000)⟩, ⟨356, true, (158313/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨689, true, (158059/1000000)⟩, ⟨168, true, (156201/1000000)⟩, ⟨167, true, (184861/1000000)⟩, ⟨258, true, (136477/500000)⟩, ⟨79, true, (190713/1000000)⟩, ⟨17, true, (9029/40000)⟩, ⟨257, true, (190673/1000000)⟩, ⟨356, true, (158313/1000000)⟩, ⟨89, true, (8297/40000)⟩, ⟨18, true, (109813/500000)⟩, ⟨347, true, (21741/200000)⟩, ⟨357, true, (60049/500000)⟩, ⟨137, true, (1769/6250)⟩, ⟨359, true, (28457/200000)⟩, ⟨368, true, (93921/1000000)⟩, ⟨789, true, (13361/100000)⟩, ⟨369, true, (101783/1000000)⟩, ⟨569, true, (149931/1000000)⟩, ⟨346, true, (129593/1000000)⟩, ⟨46, true, (124467/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨389, true, (160697/1000000)⟩, ⟨358, true, (181897/1000000)⟩, ⟨48, true, (13197/62500)⟩, ⟨139, true, (21793/200000)⟩, ⟨129, true, (98663/1000000)⟩, ⟨158, true, (138057/500000)⟩, ⟨57, true, (155933/1000000)⟩, ⟨58, true, (337911/1000000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨138, true, (50743/250000)⟩, ⟨246, true, (201/1600)⟩, ⟨234, true, (54257/500000)⟩, ⟨29, true, (2607/25000)⟩, ⟨56, true, (5383/40000)⟩, ⟨17, false, (34739/62500)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28, 29, 31, 32, 35, 36, 43, 45, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 90, 91, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116, 118, 119, 120, 121, 123, 124, 127, 131, 132, 133, 134, 137, 138] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [32, 15, 84, 73, 86, 67, 41], ⟨278, true, (64683/500000)⟩⟩, ⟨.polynomial 55, [70, 0, 83, 68, 85, 65, 50], ⟨789, true, (148579/1000000)⟩⟩, ⟨.polynomial 56, [74, 75, 77, 69, 79, 66, 45], ⟨178, true, (181487/1000000)⟩⟩, ⟨.polynomial 57, [99, 1, 25, 7, 96, 66, 54], ⟨379, true, (164099/1000000)⟩⟩, ⟨.polynomial 58, [101, 23, 35], ⟨24, true, (85773/250000)⟩⟩, ⟨.polynomial 59, [99, 24, 23], ⟨34, true, (17353/50000)⟩⟩, ⟨.polynomial 60, [100, 96, 20], ⟨38, true, (279921/1000000)⟩⟩, ⟨.polynomial 61, [99, 34, 78], ⟨45, true, (341933/1000000)⟩⟩]
def state7 : List Endpoint := [⟨45, true, (341933/1000000)⟩, ⟨38, true, (279921/1000000)⟩, ⟨34, true, (17353/50000)⟩, ⟨24, true, (85773/250000)⟩, ⟨379, true, (164099/1000000)⟩, ⟨178, true, (181487/1000000)⟩, ⟨789, true, (148579/1000000)⟩, ⟨278, true, (64683/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [100, 13, 76], ⟨14, true, (16469/40000)⟩⟩, ⟨.polynomial 63, [101, 13, 75], ⟨49, true, (376713/1000000)⟩⟩, ⟨.polynomial 64, [98, 88, 26], ⟨239, true, (287783/1000000)⟩⟩, ⟨.polynomial 65, [40, 17, 82], ⟨245, true, (202827/500000)⟩⟩, ⟨.polynomial 66, [95, 90, 29], ⟨259, true, (335931/1000000)⟩⟩, ⟨.polynomial 67, [94, 93, 15], ⟨127, true, (370861/1000000)⟩⟩, ⟨.polynomial 68, [24, 25, 85], ⟨345, true, (321803/1000000)⟩⟩, ⟨.polynomial 69, [25, 27, 83], ⟨134, true, (96949/200000)⟩⟩]
def state8 : List Endpoint := [⟨134, true, (96949/200000)⟩, ⟨345, true, (321803/1000000)⟩, ⟨127, true, (370861/1000000)⟩, ⟨259, true, (335931/1000000)⟩, ⟨245, true, (202827/500000)⟩, ⟨239, true, (287783/1000000)⟩, ⟨49, true, (376713/1000000)⟩, ⟨14, true, (16469/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [26, 12, 82], ⟨349, true, (91451/250000)⟩⟩, ⟨.polynomial 71, [85, 84, 14], ⟨148, true, (367487/1000000)⟩⟩, ⟨.polynomial 72, [85, 84, 16], ⟨489, true, (334579/1000000)⟩⟩, ⟨.polynomial 73, [6, 79], ⟨59, true, (119337/1000000)⟩⟩, ⟨.polynomial 74, [11, 75], ⟨15, true, (134021/1000000)⟩⟩, ⟨.polynomial 75, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 76, [], ⟨348, false, (249/1000)⟩⟩, ⟨.polynomial 77, [], ⟨459, false, (249/1000)⟩⟩]
def state9 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (134021/1000000)⟩, ⟨59, true, (119337/1000000)⟩, ⟨489, true, (334579/1000000)⟩, ⟨148, true, (367487/1000000)⟩, ⟨349, true, (91451/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 78, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 79, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [86, 109, 60, 123, 20, 58, 11], ⟨346, true, (172221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [87, 110, 61, 124, 20, 114, 49], ⟨368, true, (131889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [87, 107, 118, 125, 20, 16, 98], ⟨456, true, (314273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 108, 119, 126, 20, 114, 11], ⟨146, true, (218233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 109, 120, 127, 122, 59, 97], ⟨467, true, (98391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [90, 110, 121, 128, 21, 115, 12], ⟨469, true, (409289/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (409289/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (218233/500000)⟩, ⟨456, true, (314273/1000000)⟩, ⟨368, true, (131889/1000000)⟩, ⟨346, true, (172221/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [90, 5, 51, 126, 127, 23], ⟨16, true, (93699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [91, 6, 52, 127, 124, 57, 53], ⟨169, true, (12083/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [91, 108, 1, 128, 62, 56, 60], ⟨568, true, (13687/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [91, 7, 125, 129, 131, 63], ⟨56, true, (140937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [92, 8, 126, 130, 15, 111, 62], ⟨156, true, (26547/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [91, 105, 42, 129, 98, 11], ⟨27, false, (512471/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,3, true⟩, [92, 106, 43, 130, 96, 95], ⟨37, false, (662527/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [93, 107, 44, 131, 34, 124], ⟨247, true, (4063/31250)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (4063/31250)⟩, ⟨37, false, (662527/1000000)⟩, ⟨27, false, (512471/1000000)⟩, ⟨156, true, (26547/125000)⟩, ⟨56, true, (140937/1000000)⟩, ⟨568, true, (13687/62500)⟩, ⟨169, true, (12083/125000)⟩, ⟨16, true, (93699/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [94, 108, 45, 132, 138, 88], ⟨127, false, (159629/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [95, 109, 46, 133, 74, 88, 66], ⟨279, false, (157473/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [96, 110, 47, 134, 35, 118, 72], ⟨378, true, (6511/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,2, true⟩, [93, 117, 124, 131, 21, 17], ⟨26, false, (212087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [92, 14, 125, 75, 92], ⟨246, false, (338283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [93, 15, 126, 76, 32, 114, 110], ⟨569, true, (215191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [94, 114, 32, 6, 33, 115, 111], ⟨579, true, (23807/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [94, 15, 125, 78, 145, 38, 138], ⟨16, true, (12689/100000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (12689/100000)⟩, ⟨579, true, (23807/200000)⟩, ⟨569, true, (215191/1000000)⟩, ⟨246, false, (338283/1000000)⟩, ⟨26, false, (212087/1000000)⟩, ⟨378, true, (6511/50000)⟩, ⟨279, false, (157473/250000)⟩, ⟨127, false, (159629/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨16, true, (12689/100000)⟩, ⟨579, true, (23807/200000)⟩, ⟨569, true, (215191/1000000)⟩, ⟨246, false, (338283/1000000)⟩, ⟨26, false, (212087/1000000)⟩, ⟨378, true, (6511/50000)⟩, ⟨279, false, (157473/250000)⟩, ⟨127, false, (159629/250000)⟩, ⟨37, false, (662527/1000000)⟩, ⟨27, false, (512471/1000000)⟩, ⟨156, true, (26547/125000)⟩, ⟨56, true, (140937/1000000)⟩, ⟨568, true, (13687/62500)⟩, ⟨169, true, (12083/125000)⟩, ⟨469, true, (409289/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (218233/500000)⟩, ⟨456, true, (314273/1000000)⟩, ⟨368, true, (131889/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨15, true, (134021/1000000)⟩, ⟨59, true, (119337/1000000)⟩, ⟨489, true, (334579/1000000)⟩, ⟨148, true, (367487/1000000)⟩, ⟨349, true, (91451/250000)⟩, ⟨134, true, (96949/200000)⟩, ⟨345, true, (321803/1000000)⟩, ⟨245, true, (202827/500000)⟩, ⟨239, true, (287783/1000000)⟩, ⟨49, true, (376713/1000000)⟩, ⟨14, true, (16469/40000)⟩, ⟨45, true, (341933/1000000)⟩, ⟨789, true, (148579/1000000)⟩, ⟨689, true, (158059/1000000)⟩, ⟨168, true, (156201/1000000)⟩, ⟨258, true, (136477/500000)⟩, ⟨257, true, (190673/1000000)⟩, ⟨356, true, (158313/1000000)⟩, ⟨89, true, (8297/40000)⟩, ⟨18, true, (109813/500000)⟩, ⟨347, true, (21741/200000)⟩, ⟨357, true, (60049/500000)⟩, ⟨359, true, (28457/200000)⟩, ⟨369, true, (101783/1000000)⟩, ⟨46, true, (124467/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨389, true, (160697/1000000)⟩, ⟨358, true, (181897/1000000)⟩, ⟨48, true, (13197/62500)⟩, ⟨139, true, (21793/200000)⟩, ⟨129, true, (98663/1000000)⟩, ⟨58, true, (337911/1000000)⟩, ⟨138, true, (50743/250000)⟩, ⟨234, true, (54257/500000)⟩, ⟨17, false, (34739/62500)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 46, 48, 49, 51, 54, 55, 56, 57, 58, 59, 61, 64, 67, 68, 69, 70, 71, 72, 73, 76, 78, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 129, 131, 132, 133, 135, 136, 137, 138, 139, 140, 142, 144, 145, 146] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [68, 10, 96, 97, 56, 29, 28], ⟨346, true, (35331/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [68, 3, 95, 98, 31, 99], ⟨246, true, (141977/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [69, 4, 96, 99, 72, 92, 50], ⟨146, false, (153087/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [68, 92, 47, 46, 55, 51, 86], ⟨179, true, (97811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [64, 86, 89, 93, 38, 58], ⟨57, true, (171841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [65, 87, 90, 94, 38, 28, 47], ⟨17, true, (225853/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [66, 88, 91, 95, 53, 17, 109], ⟨67, true, (11307/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [67, 89, 92, 96, 39, 31, 48], ⟨79, true, (103329/500000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (103329/500000)⟩, ⟨67, true, (11307/100000)⟩, ⟨17, true, (225853/1000000)⟩, ⟨57, true, (171841/1000000)⟩, ⟨179, true, (97811/1000000)⟩, ⟨146, false, (153087/250000)⟩, ⟨246, true, (141977/1000000)⟩, ⟨346, true, (35331/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [68, 90, 93, 97, 6, 105, 103], ⟨267, true, (105379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [69, 91, 94, 98, 74, 102], ⟨347, false, (122173/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [70, 92, 95, 99, 39, 60], ⟨357, true, (63659/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [71, 93, 96, 100, 39, 103, 66], ⟨137, true, (338161/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [72, 94, 97, 101, 11, 52, 30], ⟨367, true, (149883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [73, 95, 98, 102, 35, 75], ⟨378, false, (9963/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [74, 96, 99, 103, 41, 59, 63], ⟨379, true, (50859/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 5,6, false⟩, [75, 97, 100, 104, 32, 27], ⟨567, true, (134791/1000000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (134791/1000000)⟩, ⟨379, true, (50859/250000)⟩, ⟨378, false, (9963/31250)⟩, ⟨367, true, (149883/1000000)⟩, ⟨137, true, (338161/1000000)⟩, ⟨357, true, (63659/500000)⟩, ⟨347, false, (122173/500000)⟩, ⟨267, true, (105379/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [76, 98, 101, 105, 32, 26, 53], ⟨167, true, (241241/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [77, 99, 102, 106, 31, 19, 53], ⟨679, true, (118001/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [15, 1, 33, 104, 117, 16], ⟨247, true, (133073/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [16, 2, 34, 105, 84, 111, 59], ⟨357, false, (275069/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [17, 3, 35, 106, 84, 111], ⟨137, false, (143829/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [79, 56, 105, 106, 77, 121, 52], ⟨237, true, (129489/1000000)⟩⟩, ⟨.polynomial 80, [22, 42], ⟨69, true, (51203/500000)⟩⟩, ⟨.polynomial 81, [49, 93], ⟨248, true, (120383/1000000)⟩⟩]
def state15 : List Endpoint := [⟨248, true, (120383/1000000)⟩, ⟨69, true, (51203/500000)⟩, ⟨237, true, (129489/1000000)⟩, ⟨137, false, (143829/250000)⟩, ⟨357, false, (275069/1000000)⟩, ⟨247, true, (133073/1000000)⟩, ⟨679, true, (118001/500000)⟩, ⟨167, true, (241241/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨248, true, (120383/1000000)⟩, ⟨69, true, (51203/500000)⟩, ⟨237, true, (129489/1000000)⟩, ⟨137, false, (143829/250000)⟩, ⟨357, false, (275069/1000000)⟩, ⟨247, true, (133073/1000000)⟩, ⟨679, true, (118001/500000)⟩, ⟨167, true, (241241/1000000)⟩, ⟨567, true, (134791/1000000)⟩, ⟨379, true, (50859/250000)⟩, ⟨378, false, (9963/31250)⟩, ⟨367, true, (149883/1000000)⟩, ⟨137, true, (338161/1000000)⟩, ⟨357, true, (63659/500000)⟩, ⟨347, false, (122173/500000)⟩, ⟨267, true, (105379/1000000)⟩, ⟨79, true, (103329/500000)⟩, ⟨67, true, (11307/100000)⟩, ⟨17, true, (225853/1000000)⟩, ⟨57, true, (171841/1000000)⟩, ⟨179, true, (97811/1000000)⟩, ⟨146, false, (153087/250000)⟩, ⟨246, true, (141977/1000000)⟩, ⟨346, true, (35331/200000)⟩, ⟨16, true, (12689/100000)⟩, ⟨579, true, (23807/200000)⟩, ⟨569, true, (215191/1000000)⟩, ⟨246, false, (338283/1000000)⟩, ⟨26, false, (212087/1000000)⟩, ⟨378, true, (6511/50000)⟩, ⟨279, false, (157473/250000)⟩, ⟨127, false, (159629/250000)⟩, ⟨37, false, (662527/1000000)⟩, ⟨27, false, (512471/1000000)⟩, ⟨169, true, (12083/125000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (218233/500000)⟩, ⟨368, true, (131889/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, true, (334579/1000000)⟩, ⟨148, true, (367487/1000000)⟩, ⟨239, true, (287783/1000000)⟩, ⟨258, true, (136477/500000)⟩, ⟨257, true, (190673/1000000)⟩, ⟨347, true, (21741/200000)⟩, ⟨369, true, (101783/1000000)⟩, ⟨46, true, (124467/1000000)⟩, ⟨149, true, (102341/1000000)⟩, ⟨48, true, (13197/62500)⟩, ⟨129, true, (98663/1000000)⟩, ⟨17, false, (34739/62500)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨259, false, (720309/1000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨15, false, (392088757/625000000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 39, 40, 42, 43, 45, 49, 50, 55, 62, 63, 67, 70, 71, 72, 75, 77, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [100, 47, 22], ⟨24, true, (89861/250000)⟩⟩, ⟨.polynomial 83, [101, 18, 16], ⟨27, true, (311449/1000000)⟩⟩, ⟨.polynomial 84, [100, 49, 25], ⟨34, true, (197061/500000)⟩⟩, ⟨.polynomial 85, [101, 27, 87], ⟨13, true, (31289/100000)⟩⟩, ⟨.polynomial 86, [102, 21, 15], ⟨37, true, (355953/1000000)⟩⟩, ⟨.polynomial 87, [103, 100, 42], ⟨38, true, (317889/1000000)⟩⟩, ⟨.polynomial 88, [104, 7, 52], ⟨39, true, (297189/1000000)⟩⟩, ⟨.polynomial 89, [104, 26, 89], ⟨45, true, (357841/1000000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (357841/1000000)⟩, ⟨39, true, (297189/1000000)⟩, ⟨38, true, (317889/1000000)⟩, ⟨37, true, (355953/1000000)⟩, ⟨13, true, (31289/100000)⟩, ⟨34, true, (197061/500000)⟩, ⟨27, true, (311449/1000000)⟩, ⟨24, true, (89861/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 1, [105, 26, 87], ⟨14, true, (411853/1000000)⟩⟩, ⟨.polynomial 90, [106, 25, 86], ⟨49, true, (196329/500000)⟩⟩, ⟨.polynomial 91, [15, 54, 92], ⟨245, true, (208373/500000)⟩⟩, ⟨.polynomial 92, [100, 98, 37], ⟨259, true, (401191/1000000)⟩⟩, ⟨.polynomial 93, [100, 27, 19], ⟨127, true, (21981/50000)⟩⟩, ⟨.polynomial 94, [28, 100, 19], ⟨279, true, (434381/1000000)⟩⟩, ⟨.polynomial 95, [59, 27, 96], ⟨345, true, (329023/1000000)⟩⟩, ⟨.polynomial 96, [60, 27, 94], ⟨134, true, (269933/500000)⟩⟩]
def state17 : List Endpoint := [⟨134, true, (269933/500000)⟩, ⟨345, true, (329023/1000000)⟩, ⟨279, true, (434381/1000000)⟩, ⟨127, true, (21981/50000)⟩, ⟨259, true, (401191/1000000)⟩, ⟨245, true, (208373/500000)⟩, ⟨49, true, (196329/500000)⟩, ⟨14, true, (411853/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [61, 25, 93], ⟨349, true, (405141/1000000)⟩⟩, ⟨.polynomial 98, [99, 52, 25], ⟨456, true, (163091/500000)⟩⟩, ⟨.polynomial 99, [53, 95, 24], ⟨469, true, (427393/1000000)⟩⟩, ⟨.polynomial 100, [13, 9, 12, 68, 89], ⟨89, true, (48141/200000)⟩⟩, ⟨.polynomial 5, [19, 70, 121, 110, 83], ⟨29, true, (115247/1000000)⟩⟩, ⟨.polynomial 6, [115, 21, 113, 112, 80], ⟨234, true, (29419/250000)⟩⟩, ⟨.polynomial 7, [11, 109, 112, 111, 82], ⟨246, true, (143409/1000000)⟩⟩, ⟨.polynomial 8, [122, 109, 17, 8, 93], ⟨358, true, (193519/1000000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (193519/1000000)⟩, ⟨246, true, (143409/1000000)⟩, ⟨234, true, (29419/250000)⟩, ⟨29, true, (115247/1000000)⟩, ⟨89, true, (48141/200000)⟩, ⟨469, true, (427393/1000000)⟩, ⟨456, true, (163091/500000)⟩, ⟨349, true, (405141/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [20, 110, 18, 8, 94], ⟨138, true, (25757/100000)⟩⟩, ⟨.polynomial 102, [22, 106, 17, 111, 83], ⟨48, true, (132213/500000)⟩⟩, ⟨.polynomial 103, [23, 105, 123, 10, 94], ⟨347, true, (11709/100000)⟩⟩, ⟨.polynomial 104, [5, 108, 16, 113, 85], ⟨248, true, (33039/250000)⟩⟩, ⟨.polynomial 105, [119, 63, 5, 107, 49], ⟨247, true, (13329/100000)⟩⟩, ⟨.polynomial 18, [128, 110, 21, 5, 87], ⟨58, true, (191879/500000)⟩⟩, ⟨.polynomial 19, [22, 105, 0, 112, 84], ⟨57, true, (3749/20000)⟩⟩, ⟨.polynomial 21, [74, 111, 19, 112, 95], ⟨589, true, (19901/100000)⟩⟩]
def state19 : List Endpoint := [⟨589, true, (19901/100000)⟩, ⟨57, true, (3749/20000)⟩, ⟨58, true, (191879/500000)⟩, ⟨247, true, (13329/100000)⟩, ⟨248, true, (33039/250000)⟩, ⟨347, true, (11709/100000)⟩, ⟨48, true, (132213/500000)⟩, ⟨138, true, (25757/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 22, [117, 113, 8, 115, 90], ⟨158, true, (57001/200000)⟩⟩, ⟨.polynomial 106, [18, 108, 9, 115, 87], ⟨357, true, (1651/12500)⟩⟩, ⟨.polynomial 23, [135, 82, 130, 125, 102], ⟨129, true, (49917/500000)⟩⟩, ⟨.polynomial 25, [31, 111, 131, 120, 101], ⟨139, true, (113989/1000000)⟩⟩, ⟨.polynomial 26, [30, 117, 6, 122, 103], ⟨358, true, (207057/1000000)⟩⟩, ⟨.polynomial 27, [31, 77, 17, 123, 104], ⟨389, true, (107161/500000)⟩⟩, ⟨.polynomial 28, [128, 114, 3, 118, 98], ⟨149, true, (25623/250000)⟩⟩, ⟨.polynomial 107, [28, 135, 27, 30, 78, 77, 101], ⟨15, true, (8117/50000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (8117/50000)⟩, ⟨149, true, (25623/250000)⟩, ⟨389, true, (107161/500000)⟩, ⟨358, true, (207057/1000000)⟩, ⟨139, true, (113989/1000000)⟩, ⟨129, true, (49917/500000)⟩, ⟨357, true, (1651/12500)⟩, ⟨158, true, (57001/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 108, [24, 135, 81, 138, 126, 64, 95], ⟨46, true, (139397/1000000)⟩⟩, ⟨.polynomial 109, [122, 36, 4, 138, 127, 10, 99], ⟨78, true, (125531/500000)⟩⟩, ⟨.polynomial 35, [126, 132, 76, 20, 6, 19, 105], ⟨369, true, (4253/40000)⟩⟩, ⟨.polynomial 36, [118, 133, 11, 14, 68, 15, 107], ⟨789, true, (154781/1000000)⟩⟩, ⟨.polynomial 110, [130, 145, 18, 138, 38, 135, 114], ⟨128, true, (97219/250000)⟩⟩, ⟨.polynomial 111, [74, 145, 3, 138, 39, 60, 77], ⟨268, true, (104083/1000000)⟩⟩, ⟨.polynomial 112, [31, 133, 126, 139, 29, 135, 73], ⟨359, true, (113701/500000)⟩⟩, ⟨.polynomial 39, [133, 26, 21, 89, 41, 137, 117], ⟨289, true, (24657/62500)⟩⟩]
def state21 : List Endpoint := [⟨289, true, (24657/62500)⟩, ⟨359, true, (113701/500000)⟩, ⟨268, true, (104083/1000000)⟩, ⟨128, true, (97219/250000)⟩, ⟨789, true, (154781/1000000)⟩, ⟨369, true, (4253/40000)⟩, ⟨78, true, (125531/500000)⟩, ⟨46, true, (139397/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨289, true, (24657/62500)⟩, ⟨359, true, (113701/500000)⟩, ⟨268, true, (104083/1000000)⟩, ⟨128, true, (97219/250000)⟩, ⟨789, true, (154781/1000000)⟩, ⟨369, true, (4253/40000)⟩, ⟨46, true, (139397/1000000)⟩, ⟨15, true, (8117/50000)⟩, ⟨149, true, (25623/250000)⟩, ⟨389, true, (107161/500000)⟩, ⟨358, true, (207057/1000000)⟩, ⟨139, true, (113989/1000000)⟩, ⟨129, true, (49917/500000)⟩, ⟨357, true, (1651/12500)⟩, ⟨158, true, (57001/200000)⟩, ⟨57, true, (3749/20000)⟩, ⟨247, true, (13329/100000)⟩, ⟨248, true, (33039/250000)⟩, ⟨347, true, (11709/100000)⟩, ⟨138, true, (25757/100000)⟩, ⟨246, true, (143409/1000000)⟩, ⟨234, true, (29419/250000)⟩, ⟨29, true, (115247/1000000)⟩, ⟨469, true, (427393/1000000)⟩, ⟨456, true, (163091/500000)⟩, ⟨134, true, (269933/500000)⟩, ⟨279, true, (434381/1000000)⟩, ⟨127, true, (21981/50000)⟩, ⟨259, true, (401191/1000000)⟩, ⟨245, true, (208373/500000)⟩, ⟨14, true, (411853/1000000)⟩, ⟨45, true, (357841/1000000)⟩, ⟨38, true, (317889/1000000)⟩, ⟨13, true, (31289/100000)⟩, ⟨34, true, (197061/500000)⟩, ⟨27, true, (311449/1000000)⟩, ⟨24, true, (89861/250000)⟩, ⟨237, true, (129489/1000000)⟩, ⟨137, false, (143829/250000)⟩, ⟨357, false, (275069/1000000)⟩, ⟨378, false, (9963/31250)⟩, ⟨137, true, (338161/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨267, true, (105379/1000000)⟩, ⟨67, true, (11307/100000)⟩, ⟨179, true, (97811/1000000)⟩, ⟨346, true, (35331/200000)⟩, ⟨16, true, (12689/100000)⟩, ⟨579, true, (23807/200000)⟩, ⟨26, false, (212087/1000000)⟩, ⟨378, true, (6511/50000)⟩, ⟨279, false, (157473/250000)⟩, ⟨127, false, (159629/250000)⟩, ⟨27, false, (512471/1000000)⟩, ⟨169, true, (12083/125000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (218233/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, true, (367487/1000000)⟩, ⟨239, true, (287783/1000000)⟩, ⟨257, true, (190673/1000000)⟩, ⟨17, false, (34739/62500)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 25, 26, 27, 29, 30, 32, 34, 35, 36, 37, 39, 40, 42, 44, 45, 46, 47, 50, 51, 52, 58, 60, 62, 63, 65, 68, 71, 72, 73, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 89, 90, 92, 99, 100, 101, 102, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 113, [31, 95, 24, 22, 6, 28, 71], ⟨56, true, (144969/1000000)⟩⟩, ⟨.polynomial 114, [92, 96, 57, 29, 25, 13, 72], ⟨156, true, (50471/200000)⟩⟩, ⟨.polynomial 115, [90, 39, 30, 20, 100, 15, 75], ⟨379, true, (109189/500000)⟩⟩, ⟨.polynomial 116, [100, 11, 98, 94, 31, 59, 75], ⟨569, true, (45563/200000)⟩⟩, ⟨.polynomial 41, [87, 29, 54, 95, 14, 91, 68], ⟨357, true, (2261/15625)⟩⟩, ⟨.polynomial 42, [112, 91, 15, 110, 37, 95, 47], ⟨58, true, (194459/500000)⟩⟩, ⟨.polynomial 43, [39, 92, 25, 111, 38, 93, 48], ⟨18, true, (5283/15625)⟩⟩, ⟨.polynomial 46, [28, 5, 32, 104, 109, 31, 79], ⟨356, true, (49239/250000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (49239/250000)⟩, ⟨18, true, (5283/15625)⟩, ⟨58, true, (194459/500000)⟩, ⟨357, true, (2261/15625)⟩, ⟨569, true, (45563/200000)⟩, ⟨379, true, (109189/500000)⟩, ⟨156, true, (50471/200000)⟩, ⟨56, true, (144969/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 117, [67, 105, 11, 32, 25, 6, 80], ⟨568, true, (111997/500000)⟩⟩, ⟨.polynomial 118, [43, 92, 103, 24, 41, 99, 48], ⟨48, true, (60821/200000)⟩⟩, ⟨.polynomial 119, [31, 93, 104, 71, 110, 100, 49], ⟨248, true, (67847/500000)⟩⟩, ⟨.polynomial 47, [0, 59, 11, 101, 109, 94, 74], ⟨257, true, (104879/500000)⟩⟩, ⟨.polynomial 48, [42, 95, 99, 6, 117, 26, 77], ⟨17, true, (137223/500000)⟩⟩, ⟨.polynomial 51, [69, 96, 68, 27, 100, 4, 78], ⟨167, true, (60789/250000)⟩⟩, ⟨.polynomial 120, [108, 61, 4, 106, 46, 70, 92], ⟨168, true, (45897/200000)⟩⟩, ⟨.polynomial 121, [44, 69, 103, 111, 43, 71, 86], ⟨156, true, (32019/125000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (32019/125000)⟩, ⟨168, true, (45897/200000)⟩, ⟨167, true, (60789/250000)⟩, ⟨17, true, (137223/500000)⟩, ⟨257, true, (104879/500000)⟩, ⟨248, true, (67847/500000)⟩, ⟨48, true, (60821/200000)⟩, ⟨568, true, (111997/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 122, [45, 61, 104, 43, 44, 103, 87], ⟨157, true, (17001/125000)⟩⟩, ⟨.polynomial 123, [53, 71, 47, 112, 126, 40, 89], ⟨69, true, (64993/500000)⟩⟩, ⟨.polynomial 124, [112, 0, 8, 23, 50, 41, 96], ⟨689, true, (231353/1000000)⟩⟩, ⟨.polynomial 54, [40, 23, 117, 69, 79, 105, 85], ⟨278, true, (8339/50000)⟩⟩, ⟨.polynomial 55, [108, 0, 48, 106, 118, 103, 93], ⟨789, true, (170091/1000000)⟩⟩, ⟨.polynomial 56, [112, 71, 114, 107, 46, 104, 89], ⟨178, true, (51177/250000)⟩⟩, ⟨.polynomial 125, [58, 67, 52, 48, 131, 107, 94], ⟨79, true, (5133/20000)⟩⟩, ⟨.polynomial 58, [131, 29, 43], ⟨24, true, (187903/500000)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (187903/500000)⟩, ⟨79, true, (5133/20000)⟩, ⟨178, true, (51177/250000)⟩, ⟨789, true, (170091/1000000)⟩, ⟨278, true, (8339/50000)⟩, ⟨689, true, (231353/1000000)⟩, ⟨69, true, (64993/500000)⟩, ⟨157, true, (17001/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨24, true, (187903/500000)⟩, ⟨79, true, (5133/20000)⟩, ⟨178, true, (51177/250000)⟩, ⟨789, true, (170091/1000000)⟩, ⟨689, true, (231353/1000000)⟩, ⟨157, true, (17001/125000)⟩, ⟨156, true, (32019/125000)⟩, ⟨168, true, (45897/200000)⟩, ⟨167, true, (60789/250000)⟩, ⟨17, true, (137223/500000)⟩, ⟨257, true, (104879/500000)⟩, ⟨248, true, (67847/500000)⟩, ⟨48, true, (60821/200000)⟩, ⟨356, true, (49239/250000)⟩, ⟨18, true, (5283/15625)⟩, ⟨58, true, (194459/500000)⟩, ⟨357, true, (2261/15625)⟩, ⟨569, true, (45563/200000)⟩, ⟨379, true, (109189/500000)⟩, ⟨56, true, (144969/1000000)⟩, ⟨359, true, (113701/500000)⟩, ⟨268, true, (104083/1000000)⟩, ⟨369, true, (4253/40000)⟩, ⟨46, true, (139397/1000000)⟩, ⟨15, true, (8117/50000)⟩, ⟨149, true, (25623/250000)⟩, ⟨389, true, (107161/500000)⟩, ⟨139, true, (113989/1000000)⟩, ⟨129, true, (49917/500000)⟩, ⟨57, true, (3749/20000)⟩, ⟨247, true, (13329/100000)⟩, ⟨347, true, (11709/100000)⟩, ⟨138, true, (25757/100000)⟩, ⟨246, true, (143409/1000000)⟩, ⟨234, true, (29419/250000)⟩, ⟨279, true, (434381/1000000)⟩, ⟨38, true, (317889/1000000)⟩, ⟨27, true, (311449/1000000)⟩, ⟨137, false, (143829/250000)⟩, ⟨378, false, (9963/31250)⟩, ⟨137, true, (338161/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨267, true, (105379/1000000)⟩, ⟨67, true, (11307/100000)⟩, ⟨346, true, (35331/200000)⟩, ⟨26, false, (212087/1000000)⟩, ⟨378, true, (6511/50000)⟩, ⟨279, false, (157473/250000)⟩, ⟨127, false, (159629/250000)⟩, ⟨27, false, (512471/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨17, false, (34739/62500)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 26, 29, 30, 31, 32, 33, 35, 36, 39, 40, 42, 43, 44, 45, 50, 56, 59, 62, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 77, 81, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 126, [98, 93, 21], ⟨28, true, (290083/1000000)⟩⟩, ⟨.polynomial 59, [97, 24, 45], ⟨34, true, (102263/250000)⟩⟩, ⟨.polynomial 61, [97, 31, 82], ⟨45, true, (7469/20000)⟩⟩, ⟨.polynomial 62, [98, 12, 80], ⟨14, true, (230223/500000)⟩⟩, ⟨.polynomial 63, [99, 5, 79], ⟨49, true, (8853/20000)⟩⟩, ⟨.polynomial 64, [96, 90, 27], ⟨239, true, (11693/40000)⟩⟩, ⟨.polynomial 65, [36, 16, 86], ⟨245, true, (27253/62500)⟩⟩, ⟨.polynomial 127, [0, 68, 58], ⟨259, false, (343793/500000)⟩⟩]
def state25 : List Endpoint := [⟨259, false, (343793/500000)⟩, ⟨245, true, (27253/62500)⟩, ⟨239, true, (11693/40000)⟩, ⟨49, true, (8853/20000)⟩, ⟨14, true, (230223/500000)⟩, ⟨45, true, (7469/20000)⟩, ⟨34, true, (102263/250000)⟩, ⟨28, true, (290083/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 128, [95, 94, 14], ⟨125, true, (55269/125000)⟩⟩, ⟨.polynomial 66, [96, 94, 26], ⟨259, true, (82763/200000)⟩⟩, ⟨.polynomial 67, [96, 52, 18], ⟨127, true, (88307/200000)⟩⟩, ⟨.polynomial 129, [97, 32, 18], ⟨128, true, (53321/125000)⟩⟩, ⟨.polynomial 130, [33, 97, 16], ⟨289, true, (107109/250000)⟩⟩, ⟨.polynomial 68, [44, 29, 93], ⟨345, true, (177397/500000)⟩⟩, ⟨.polynomial 69, [45, 54, 91], ⟨134, true, (548251/1000000)⟩⟩, ⟨.polynomial 70, [46, 33, 90], ⟨349, true, (107117/250000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (107117/250000)⟩, ⟨134, true, (548251/1000000)⟩, ⟨345, true, (177397/500000)⟩, ⟨289, true, (107109/250000)⟩, ⟨128, true, (53321/125000)⟩, ⟨127, true, (88307/200000)⟩, ⟨259, true, (82763/200000)⟩, ⟨125, true, (55269/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 131, [54, 55, 18], ⟨138, false, (43089/62500)⟩⟩, ⟨.polynomial 71, [94, 93, 19], ⟨148, true, (97677/250000)⟩⟩, ⟨.polynomial 72, [94, 93, 21], ⟨489, true, (356091/1000000)⟩⟩, ⟨.polynomial 132, [56, 66], ⟨29, true, (374/3125)⟩⟩, ⟨.polynomial 133, [6], ⟨135, false, (322603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [91, 108, 40, 119, 19, 55, 7], ⟨346, true, (3003/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [71, 64, 65, 120, 58, 112, 68], ⟨368, true, (72999/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 44, 116, 121, 19, 112, 5], ⟨146, true, (461657/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (461657/1000000)⟩, ⟨368, true, (72999/500000)⟩, ⟨346, true, (3003/15625)⟩, ⟨135, false, (322603/500000)⟩, ⟨29, true, (374/3125)⟩, ⟨489, true, (356091/1000000)⟩, ⟨148, true, (97677/250000)⟩, ⟨138, false, (43089/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [93, 45, 117, 122, 119, 54, 100], ⟨467, true, (6281/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [94, 46, 118, 123, 20, 113, 6], ⟨469, true, (436983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 47, 119, 124, 35, 15, 28], ⟨167, true, (263291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [96, 48, 120, 125, 28, 62, 30], ⟨679, true, (118643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [96, 6, 51, 124, 122, 55, 53], ⟨169, true, (97887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [96, 6, 122, 125, 126, 44], ⟨56, true, (149549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [96, 107, 39, 125, 30, 119], ⟨247, true, (67059/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [97, 108, 40, 126, 30, 42, 19], ⟨278, true, (38303/200000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (38303/200000)⟩, ⟨247, true, (67059/500000)⟩, ⟨56, true, (149549/1000000)⟩, ⟨169, true, (97887/1000000)⟩, ⟨679, true, (118643/500000)⟩, ⟨167, true, (263291/1000000)⟩, ⟨469, true, (436983/1000000)⟩, ⟨467, true, (6281/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [98, 109, 41, 127, 12, 93, 60], ⟨279, false, (125563/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [99, 110, 42, 128, 31, 18], ⟨347, true, (120013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [100, 111, 43, 129, 70, 118, 66], ⟨378, true, (5673/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [99, 117, 121, 126, 45, 51, 40], ⟨567, true, (14823/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [98, 12, 122, 69, 98], ⟨126, false, (262683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [99, 13, 123, 70, 27, 115, 111], ⟨569, true, (263679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [100, 115, 27, 7, 28, 116, 112], ⟨579, true, (127383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [100, 13, 124, 72, 138, 35, 133], ⟨16, true, (13207/100000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (13207/100000)⟩, ⟨579, true, (127383/1000000)⟩, ⟨569, true, (263679/1000000)⟩, ⟨126, false, (262683/1000000)⟩, ⟨567, true, (14823/100000)⟩, ⟨378, true, (5673/40000)⟩, ⟨347, true, (120013/1000000)⟩, ⟨279, false, (125563/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [100, 46, 126, 127, 74, 26, 25], ⟨346, true, (48713/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [33, 3, 126, 128, 34, 129], ⟨246, true, (30569/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [34, 4, 127, 129, 104, 123, 67], ⟨146, false, (600173/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [35, 5, 128, 130, 54, 122, 24], ⟨468, true, (92443/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [36, 6, 129, 131, 105, 122], ⟨469, false, (625457/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [93, 18, 87, 131, 95, 97], ⟨16, false, (168787/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [13, 18, 131, 88, 117, 141, 41], ⟨46, false, (351269/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [14, 19, 132, 89, 106, 49, 119], ⟨168, false, (26223/50000)⟩⟩]
def state30 : List Endpoint := [⟨168, false, (26223/50000)⟩, ⟨46, false, (351269/1000000)⟩, ⟨16, false, (168787/500000)⟩, ⟨469, false, (625457/1000000)⟩, ⟨468, true, (92443/500000)⟩, ⟨146, false, (600173/1000000)⟩, ⟨246, true, (30569/200000)⟩, ⟨346, true, (48713/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨168, false, (26223/50000)⟩, ⟨46, false, (351269/1000000)⟩, ⟨16, false, (168787/500000)⟩, ⟨469, false, (625457/1000000)⟩, ⟨468, true, (92443/500000)⟩, ⟨146, false, (600173/1000000)⟩, ⟨246, true, (30569/200000)⟩, ⟨346, true, (48713/250000)⟩, ⟨16, true, (13207/100000)⟩, ⟨579, true, (127383/1000000)⟩, ⟨569, true, (263679/1000000)⟩, ⟨126, false, (262683/1000000)⟩, ⟨567, true, (14823/100000)⟩, ⟨378, true, (5673/40000)⟩, ⟨347, true, (120013/1000000)⟩, ⟨278, true, (38303/200000)⟩, ⟨56, true, (149549/1000000)⟩, ⟨169, true, (97887/1000000)⟩, ⟨469, true, (436983/1000000)⟩, ⟨467, true, (6281/62500)⟩, ⟨146, true, (461657/1000000)⟩, ⟨368, true, (72999/500000)⟩, ⟨135, false, (322603/500000)⟩, ⟨148, true, (97677/250000)⟩, ⟨138, false, (43089/62500)⟩, ⟨349, true, (107117/250000)⟩, ⟨134, true, (548251/1000000)⟩, ⟨289, true, (107109/250000)⟩, ⟨128, true, (53321/125000)⟩, ⟨259, true, (82763/200000)⟩, ⟨125, true, (55269/125000)⟩, ⟨259, false, (343793/500000)⟩, ⟨239, true, (11693/40000)⟩, ⟨14, true, (230223/500000)⟩, ⟨45, true, (7469/20000)⟩, ⟨178, true, (51177/250000)⟩, ⟨789, true, (170091/1000000)⟩, ⟨689, true, (231353/1000000)⟩, ⟨156, true, (32019/125000)⟩, ⟨168, true, (45897/200000)⟩, ⟨257, true, (104879/500000)⟩, ⟨248, true, (67847/500000)⟩, ⟨48, true, (60821/200000)⟩, ⟨356, true, (49239/250000)⟩, ⟨18, true, (5283/15625)⟩, ⟨58, true, (194459/500000)⟩, ⟨357, true, (2261/15625)⟩, ⟨359, true, (113701/500000)⟩, ⟨268, true, (104083/1000000)⟩, ⟨46, true, (139397/1000000)⟩, ⟨15, true, (8117/50000)⟩, ⟨149, true, (25623/250000)⟩, ⟨389, true, (107161/500000)⟩, ⟨139, true, (113989/1000000)⟩, ⟨129, true, (49917/500000)⟩, ⟨138, true, (25757/100000)⟩, ⟨347, false, (122173/500000)⟩, ⟨26, false, (212087/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 22, 23, 24, 25, 27, 30, 31, 32, 33, 35, 36, 38, 39, 40, 42, 44, 45, 50, 51, 52, 54, 55, 58, 59, 60, 61, 62, 63, 64, 68, 69, 71, 72, 73, 74, 75, 76, 80, 89, 93, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [65, 84, 46, 14, 53, 51, 79], ⟨179, true, (99139/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [63, 79, 82, 85, 35, 46], ⟨57, true, (1927/10000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [64, 80, 83, 86, 35, 52, 46], ⟨17, true, (7053/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [65, 81, 84, 87, 52, 19, 100], ⟨67, true, (119021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [66, 82, 85, 88, 97, 34, 32], ⟨127, true, (62263/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [67, 83, 86, 89, 11, 96, 53], ⟨267, true, (6933/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [68, 84, 87, 90, 98, 35, 33], ⟨279, true, (488331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [69, 85, 88, 91, 33, 94, 62], ⟨137, true, (38121/100000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (38121/100000)⟩, ⟨279, true, (488331/1000000)⟩, ⟨267, true, (6933/62500)⟩, ⟨127, true, (62263/125000)⟩, ⟨67, true, (119021/1000000)⟩, ⟨17, true, (7053/25000)⟩, ⟨57, true, (1927/10000)⟩, ⟨179, true, (99139/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [70, 86, 89, 92, 15, 51, 29], ⟨367, true, (171227/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [71, 87, 90, 93, 34, 56, 61], ⟨379, true, (67939/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [72, 88, 91, 94, 30, 48, 49], ⟨167, true, (29491/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [73, 89, 92, 95, 29, 21, 48], ⟨679, true, (583/2000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, true⟩, [17, 1, 31, 94, 88, 70, 69], ⟨27, false, (25489/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [18, 2, 32, 95, 85, 15], ⟨17, false, (554969/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [19, 3, 33, 96, 107, 20], ⟨247, true, (139891/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [20, 4, 34, 97, 83, 26], ⟨127, false, (62869/100000)⟩⟩]
def state32 : List Endpoint := [⟨127, false, (62869/100000)⟩, ⟨247, true, (139891/1000000)⟩, ⟨17, false, (554969/1000000)⟩, ⟨27, false, (25489/50000)⟩, ⟨679, true, (583/2000)⟩, ⟨167, true, (29491/100000)⟩, ⟨379, true, (67939/250000)⟩, ⟨367, true, (171227/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [21, 5, 35, 98, 42, 23], ⟨347, true, (24399/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [22, 6, 36, 99, 82, 104, 60], ⟨357, false, (260173/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,8, true⟩, [23, 7, 37, 100, 41, 22], ⟨478, true, (94071/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [24, 8, 38, 101, 24], ⟨167, false, (406677/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 8,9, false⟩, [25, 9, 39, 102, 80, 97, 57], ⟨789, false, (327773/1000000)⟩⟩, ⟨.polynomial 82, [123, 70, 27], ⟨24, true, (192621/500000)⟩⟩, ⟨.polynomial 134, [124, 38, 113], ⟨25, true, (335549/1000000)⟩⟩, ⟨.polynomial 83, [125, 19, 17], ⟨27, true, (322949/1000000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (322949/1000000)⟩, ⟨25, true, (335549/1000000)⟩, ⟨24, true, (192621/500000)⟩, ⟨789, false, (327773/1000000)⟩, ⟨167, false, (406677/1000000)⟩, ⟨478, true, (94071/1000000)⟩, ⟨357, false, (260173/1000000)⟩, ⟨347, true, (24399/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨27, true, (322949/1000000)⟩, ⟨25, true, (335549/1000000)⟩, ⟨24, true, (192621/500000)⟩, ⟨789, false, (327773/1000000)⟩, ⟨167, false, (406677/1000000)⟩, ⟨478, true, (94071/1000000)⟩, ⟨357, false, (260173/1000000)⟩, ⟨347, true, (24399/200000)⟩, ⟨127, false, (62869/100000)⟩, ⟨247, true, (139891/1000000)⟩, ⟨17, false, (554969/1000000)⟩, ⟨27, false, (25489/50000)⟩, ⟨679, true, (583/2000)⟩, ⟨167, true, (29491/100000)⟩, ⟨379, true, (67939/250000)⟩, ⟨367, true, (171227/1000000)⟩, ⟨137, true, (38121/100000)⟩, ⟨279, true, (488331/1000000)⟩, ⟨267, true, (6933/62500)⟩, ⟨127, true, (62263/125000)⟩, ⟨67, true, (119021/1000000)⟩, ⟨17, true, (7053/25000)⟩, ⟨57, true, (1927/10000)⟩, ⟨179, true, (99139/1000000)⟩, ⟨168, false, (26223/50000)⟩, ⟨46, false, (351269/1000000)⟩, ⟨469, false, (625457/1000000)⟩, ⟨468, true, (92443/500000)⟩, ⟨146, false, (600173/1000000)⟩, ⟨346, true, (48713/250000)⟩, ⟨16, true, (13207/100000)⟩, ⟨579, true, (127383/1000000)⟩, ⟨569, true, (263679/1000000)⟩, ⟨567, true, (14823/100000)⟩, ⟨378, true, (5673/40000)⟩, ⟨278, true, (38303/200000)⟩, ⟨169, true, (97887/1000000)⟩, ⟨467, true, (6281/62500)⟩, ⟨368, true, (72999/500000)⟩, ⟨135, false, (322603/500000)⟩, ⟨138, false, (43089/62500)⟩, ⟨259, false, (343793/500000)⟩, ⟨239, true, (11693/40000)⟩, ⟨178, true, (51177/250000)⟩, ⟨789, true, (170091/1000000)⟩, ⟨168, true, (45897/200000)⟩, ⟨257, true, (104879/500000)⟩, ⟨248, true, (67847/500000)⟩, ⟨48, true, (60821/200000)⟩, ⟨357, true, (2261/15625)⟩, ⟨46, true, (139397/1000000)⟩, ⟨149, true, (25623/250000)⟩, ⟨129, true, (49917/500000)⟩, ⟨347, false, (122173/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 36, 37, 39, 41, 43, 45, 46, 48, 55, 56, 59, 60, 63, 64, 65, 66, 70, 73, 75, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 84, [92, 50, 29], ⟨34, true, (427249/1000000)⟩⟩, ⟨.polynomial 85, [93, 31, 81], ⟨13, true, (31807/100000)⟩⟩, ⟨.polynomial 87, [94, 91, 40], ⟨38, true, (165999/500000)⟩⟩, ⟨.polynomial 89, [94, 25, 81], ⟨45, true, (3787/10000)⟩⟩, ⟨.polynomial 1, [95, 25, 80], ⟨14, true, (11703/25000)⟩⟩, ⟨.polynomial 91, [14, 51, 83], ⟨245, true, (442649/1000000)⟩⟩, ⟨.polynomial 135, [15, 25, 82], ⟨124, true, (146199/200000)⟩⟩, ⟨.polynomial 136, [16, 24, 82], ⟨249, true, (360611/500000)⟩⟩]
def state34 : List Endpoint := [⟨249, true, (360611/500000)⟩, ⟨124, true, (146199/200000)⟩, ⟨245, true, (442649/1000000)⟩, ⟨14, true, (11703/25000)⟩, ⟨45, true, (3787/10000)⟩, ⟨38, true, (165999/500000)⟩, ⟨13, true, (31807/100000)⟩, ⟨34, true, (427249/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [93, 91, 40], ⟨259, true, (449679/1000000)⟩⟩, ⟨.polynomial 93, [93, 27, 22], ⟨127, true, (249419/500000)⟩⟩, ⟨.polynomial 94, [28, 93, 22], ⟨279, true, (123857/250000)⟩⟩, ⟨.polynomial 95, [18, 60, 89], ⟨345, true, (359699/1000000)⟩⟩, ⟨.polynomial 96, [19, 28, 88], ⟨134, true, (119241/200000)⟩⟩, ⟨.polynomial 97, [20, 27, 88], ⟨349, true, (486751/1000000)⟩⟩, ⟨.polynomial 98, [92, 51, 47], ⟨456, true, (170863/500000)⟩⟩, ⟨.polynomial 3, [93, 20, 88], ⟨458, true, (280071/1000000)⟩⟩]
def state35 : List Endpoint := [⟨458, true, (280071/1000000)⟩, ⟨456, true, (170863/500000)⟩, ⟨349, true, (486751/1000000)⟩, ⟨134, true, (119241/200000)⟩, ⟨345, true, (359699/1000000)⟩, ⟨279, true, (123857/250000)⟩, ⟨127, true, (249419/500000)⟩, ⟨259, true, (449679/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 137, [92, 53, 29], ⟨146, true, (244203/500000)⟩⟩, ⟨.polynomial 138, [93, 22, 60], ⟨148, true, (391779/1000000)⟩⟩, ⟨.polynomial 99, [55, 93, 30], ⟨469, true, (121249/250000)⟩⟩, ⟨.polynomial 139, [24, 94, 63], ⟨489, true, (178581/500000)⟩⟩, ⟨.polynomial 140, [115, 9, 20, 72, 28], ⟨29, true, (12457/100000)⟩⟩, ⟨.polynomial 6, [109, 68, 107, 14, 83], ⟨234, true, (31731/250000)⟩⟩, ⟨.polynomial 7, [16, 105, 14, 107, 63], ⟨246, true, (7871/50000)⟩⟩, ⟨.polynomial 8, [116, 105, 20, 11, 92], ⟨358, true, (42509/200000)⟩⟩]
def state36 : List Endpoint := [⟨358, true, (42509/200000)⟩, ⟨246, true, (7871/50000)⟩, ⟨234, true, (31731/250000)⟩, ⟨29, true, (12457/100000)⟩, ⟨489, true, (178581/500000)⟩, ⟨469, true, (121249/250000)⟩, ⟨148, true, (391779/1000000)⟩, ⟨146, true, (244203/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 104, [2, 8, 18, 106, 85], ⟨248, true, (70809/500000)⟩⟩, ⟨.polynomial 141, [12, 62, 54, 101, 53], ⟨347, true, (16253/125000)⟩⟩, ⟨.polynomial 18, [119, 10, 22, 2, 87], ⟨58, true, (405493/1000000)⟩⟩, ⟨.polynomial 22, [108, 11, 3, 106, 88], ⟨158, true, (58167/200000)⟩⟩, ⟨.polynomial 23, [123, 79, 118, 21, 96], ⟨129, true, (104491/1000000)⟩⟩, ⟨.polynomial 142, [27, 52, 119, 45, 39], ⟨139, true, (120701/1000000)⟩⟩, ⟨.polynomial 143, [17, 104, 0, 109, 69], ⟨149, true, (14023/125000)⟩⟩, ⟨.polynomial 144, [13, 67, 0, 76, 59], ⟨189, true, (106793/1000000)⟩⟩]
def state37 : List Endpoint := [⟨189, true, (106793/1000000)⟩, ⟨149, true, (14023/125000)⟩, ⟨139, true, (120701/1000000)⟩, ⟨129, true, (104491/1000000)⟩, ⟨158, true, (58167/200000)⟩, ⟨58, true, (405493/1000000)⟩, ⟨347, true, (16253/125000)⟩, ⟨248, true, (70809/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 145, [9, 68, 115, 15, 58], ⟨126, true, (48629/500000)⟩⟩, ⟨.polynomial 146, [23, 70, 51, 109, 37], ⟨247, true, (148637/1000000)⟩⟩, ⟨.polynomial 147, [0, 57, 23, 110, 42], ⟨479, true, (3869/40000)⟩⟩, ⟨.polynomial 148, [70, 66, 24, 108, 38], ⟨257, true, (107499/500000)⟩⟩, ⟨.polynomial 149, [10, 109, 70, 114, 42], ⟨478, true, (97173/1000000)⟩⟩, ⟨.polynomial 150, [53, 74, 52, 113, 41], ⟨347, true, (133359/1000000)⟩⟩, ⟨.polynomial 26, [35, 22, 11, 120, 105], ⟨358, true, (217567/1000000)⟩⟩, ⟨.polynomial 151, [81, 116, 30, 25, 102], ⟨359, true, (140669/500000)⟩⟩]
def state38 : List Endpoint := [⟨359, true, (140669/500000)⟩, ⟨358, true, (217567/1000000)⟩, ⟨347, true, (133359/1000000)⟩, ⟨478, true, (97173/1000000)⟩, ⟨257, true, (107499/500000)⟩, ⟨479, true, (3869/40000)⟩, ⟨247, true, (148637/1000000)⟩, ⟨126, true, (48629/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨359, true, (140669/500000)⟩, ⟨358, true, (217567/1000000)⟩, ⟨347, true, (133359/1000000)⟩, ⟨478, true, (97173/1000000)⟩, ⟨257, true, (107499/500000)⟩, ⟨479, true, (3869/40000)⟩, ⟨247, true, (148637/1000000)⟩, ⟨126, true, (48629/500000)⟩, ⟨189, true, (106793/1000000)⟩, ⟨149, true, (14023/125000)⟩, ⟨139, true, (120701/1000000)⟩, ⟨129, true, (104491/1000000)⟩, ⟨158, true, (58167/200000)⟩, ⟨248, true, (70809/500000)⟩, ⟨234, true, (31731/250000)⟩, ⟨29, true, (12457/100000)⟩, ⟨489, true, (178581/500000)⟩, ⟨469, true, (121249/250000)⟩, ⟨148, true, (391779/1000000)⟩, ⟨146, true, (244203/500000)⟩, ⟨458, true, (280071/1000000)⟩, ⟨456, true, (170863/500000)⟩, ⟨349, true, (486751/1000000)⟩, ⟨134, true, (119241/200000)⟩, ⟨345, true, (359699/1000000)⟩, ⟨279, true, (123857/250000)⟩, ⟨127, true, (249419/500000)⟩, ⟨259, true, (449679/1000000)⟩, ⟨249, true, (360611/500000)⟩, ⟨124, true, (146199/200000)⟩, ⟨245, true, (442649/1000000)⟩, ⟨14, true, (11703/25000)⟩, ⟨45, true, (3787/10000)⟩, ⟨38, true, (165999/500000)⟩, ⟨34, true, (427249/1000000)⟩, ⟨27, true, (322949/1000000)⟩, ⟨25, true, (335549/1000000)⟩, ⟨24, true, (192621/500000)⟩, ⟨357, false, (260173/1000000)⟩, ⟨127, false, (62869/100000)⟩, ⟨27, false, (25489/50000)⟩, ⟨679, true, (583/2000)⟩, ⟨167, true, (29491/100000)⟩, ⟨379, true, (67939/250000)⟩, ⟨367, true, (171227/1000000)⟩, ⟨137, true, (38121/100000)⟩, ⟨267, true, (6933/62500)⟩, ⟨67, true, (119021/1000000)⟩, ⟨179, true, (99139/1000000)⟩, ⟨168, false, (26223/50000)⟩, ⟨46, false, (351269/1000000)⟩, ⟨468, true, (92443/500000)⟩, ⟨146, false, (600173/1000000)⟩, ⟨346, true, (48713/250000)⟩, ⟨16, true, (13207/100000)⟩, ⟨579, true, (127383/1000000)⟩, ⟨378, true, (5673/40000)⟩, ⟨278, true, (38303/200000)⟩, ⟨169, true, (97887/1000000)⟩, ⟨467, true, (6281/62500)⟩, ⟨135, false, (322603/500000)⟩, ⟨138, false, (43089/62500)⟩, ⟨239, true, (11693/40000)⟩, ⟨48, true, (60821/200000)⟩, ⟨347, false, (122173/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 46, 48, 51, 52, 53, 54, 55, 56, 58, 60, 63, 64, 65, 67, 68, 69, 70, 71, 74, 75, 76, 77, 79, 80, 82, 88, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 152, [29, 96, 18, 101, 13, 54, 73], ⟨46, true, (147647/1000000)⟩⟩, ⟨.polynomial 153, [10, 102, 12, 0, 29, 55, 76], ⟨69, true, (139571/1000000)⟩⟩, ⟨.polynomial 108, [25, 98, 20, 101, 92, 56, 52], ⟨138, true, (296539/1000000)⟩⟩, ⟨.polynomial 108, [26, 99, 21, 102, 93, 57, 64], ⟨46, true, (151089/1000000)⟩⟩, ⟨.polynomial 154, [94, 2, 20, 103, 26, 100, 54], ⟨389, true, (260381/1000000)⟩⟩, ⟨.polynomial 155, [29, 12, 92, 99, 28, 97, 65], ⟨246, true, (160381/1000000)⟩⟩, ⟨.polynomial 156, [18, 100, 3, 98, 7, 13, 66], ⟨268, true, (5873/50000)⟩⟩, ⟨.polynomial 39, [97, 22, 70, 69, 40, 35, 85], ⟨289, true, (436213/1000000)⟩⟩]
def state39 : List Endpoint := [⟨289, true, (436213/1000000)⟩, ⟨268, true, (5873/50000)⟩, ⟨246, true, (160381/1000000)⟩, ⟨389, true, (260381/1000000)⟩, ⟨46, true, (151089/1000000)⟩, ⟨138, true, (296539/1000000)⟩, ⟨69, true, (139571/1000000)⟩, ⟨46, true, (147647/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 113, [40, 99, 29, 23, 4, 35, 82], ⟨56, true, (166617/1000000)⟩⟩, ⟨.polynomial 114, [96, 100, 28, 36, 30, 20, 83], ⟨156, true, (6137/20000)⟩⟩, ⟨.polynomial 157, [97, 2, 28, 37, 30, 21, 84], ⟨158, true, (304861/1000000)⟩⟩, ⟨.polynomial 158, [62, 21, 27, 99, 28, 8, 82], ⟨689, true, (232499/1000000)⟩⟩, ⟨.polynomial 159, [60, 106, 37, 100, 23, 56, 51], ⟨369, true, (11641/100000)⟩⟩, ⟨.polynomial 160, [49, 97, 17, 44, 48, 100, 88], ⟨57, true, (204163/1000000)⟩⟩, ⟨.polynomial 42, [114, 17, 15, 112, 47, 100, 78], ⟨58, true, (203387/500000)⟩⟩, ⟨.polynomial 46, [29, 5, 38, 107, 110, 36, 90], ⟨356, true, (54663/250000)⟩⟩]
def state40 : List Endpoint := [⟨356, true, (54663/250000)⟩, ⟨58, true, (203387/500000)⟩, ⟨57, true, (204163/1000000)⟩, ⟨369, true, (11641/100000)⟩, ⟨689, true, (232499/1000000)⟩, ⟨158, true, (304861/1000000)⟩, ⟨156, true, (6137/20000)⟩, ⟨56, true, (166617/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 118, [50, 98, 106, 2, 49, 102, 54], ⟨48, true, (551/1600)⟩⟩, ⟨.polynomial 119, [31, 99, 107, 21, 110, 103, 55], ⟨248, true, (19433/125000)⟩⟩, ⟨.polynomial 161, [47, 73, 27, 22, 29, 104, 92], ⟨157, true, (2903/20000)⟩⟩, ⟨.polynomial 47, [1, 74, 11, 105, 47, 101, 86], ⟨257, true, (28467/125000)⟩⟩, ⟨.polynomial 162, [43, 102, 17, 106, 110, 1, 88], ⟨357, true, (159201/1000000)⟩⟩, ⟨.polynomial 163, [72, 76, 9, 107, 38, 103, 88], ⟨567, true, (80661/500000)⟩⟩, ⟨.polynomial 48, [53, 104, 106, 7, 120, 11, 91], ⟨17, true, (298201/1000000)⟩⟩, ⟨.polynomial 164, [42, 50, 30, 108, 17, 106, 98], ⟨569, true, (28071/100000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (28071/100000)⟩, ⟨17, true, (298201/1000000)⟩, ⟨567, true, (80661/500000)⟩, ⟨357, true, (159201/1000000)⟩, ⟨257, true, (28467/125000)⟩, ⟨157, true, (2903/20000)⟩, ⟨248, true, (19433/125000)⟩, ⟨48, true, (551/1600)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨569, true, (28071/100000)⟩, ⟨17, true, (298201/1000000)⟩, ⟨567, true, (80661/500000)⟩, ⟨357, true, (159201/1000000)⟩, ⟨257, true, (28467/125000)⟩, ⟨248, true, (19433/125000)⟩, ⟨48, true, (551/1600)⟩, ⟨356, true, (54663/250000)⟩, ⟨369, true, (11641/100000)⟩, ⟨56, true, (166617/1000000)⟩, ⟨268, true, (5873/50000)⟩, ⟨246, true, (160381/1000000)⟩, ⟨389, true, (260381/1000000)⟩, ⟨46, true, (151089/1000000)⟩, ⟨138, true, (296539/1000000)⟩, ⟨359, true, (140669/500000)⟩, ⟨347, true, (133359/1000000)⟩, ⟨478, true, (97173/1000000)⟩, ⟨479, true, (3869/40000)⟩, ⟨247, true, (148637/1000000)⟩, ⟨126, true, (48629/500000)⟩, ⟨189, true, (106793/1000000)⟩, ⟨149, true, (14023/125000)⟩, ⟨139, true, (120701/1000000)⟩, ⟨129, true, (104491/1000000)⟩, ⟨469, true, (121249/250000)⟩, ⟨146, true, (244203/500000)⟩, ⟨134, true, (119241/200000)⟩, ⟨279, true, (123857/250000)⟩, ⟨127, true, (249419/500000)⟩, ⟨259, true, (449679/1000000)⟩, ⟨249, true, (360611/500000)⟩, ⟨245, true, (442649/1000000)⟩, ⟨14, true, (11703/25000)⟩, ⟨38, true, (165999/500000)⟩, ⟨24, true, (192621/500000)⟩, ⟨27, false, (25489/50000)⟩, ⟨679, true, (583/2000)⟩, ⟨167, true, (29491/100000)⟩, ⟨379, true, (67939/250000)⟩, ⟨137, true, (38121/100000)⟩, ⟨267, true, (6933/62500)⟩, ⟨67, true, (119021/1000000)⟩, ⟨179, true, (99139/1000000)⟩, ⟨168, false, (26223/50000)⟩, ⟨146, false, (600173/1000000)⟩, ⟨346, true, (48713/250000)⟩, ⟨16, true, (13207/100000)⟩, ⟨378, true, (5673/40000)⟩, ⟨278, true, (38303/200000)⟩, ⟨169, true, (97887/1000000)⟩, ⟨467, true, (6281/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 11, 15, 17, 18, 19, 20, 21, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 41, 43, 47, 49, 50, 51, 52, 54, 55, 57, 61, 64, 65, 66, 67, 69, 70, 71, 72, 73, 76, 77, 78, 80, 81, 82, 83, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 125, 126] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 120, [76, 47, 6, 74, 34, 26, 64], ⟨168, true, (13247/50000)⟩⟩, ⟨.polynomial 165, [77, 21, 6, 75, 80, 27, 45], ⟨234, true, (6571/50000)⟩⟩, ⟨.polynomial 121, [34, 52, 73, 22, 32, 28, 62], ⟨156, true, (310987/1000000)⟩⟩, ⟨.polynomial 122, [35, 46, 74, 32, 33, 73, 63], ⟨157, true, (151029/1000000)⟩⟩, ⟨.polynomial 123, [39, 54, 37, 81, 90, 29, 65], ⟨69, true, (72803/500000)⟩⟩, ⟨.polynomial 124, [81, 0, 11, 13, 39, 30, 69], ⟨689, true, (34431/125000)⟩⟩, ⟨.polynomial 55, [77, 55, 36, 23, 37, 74, 68], ⟨789, true, (186349/1000000)⟩⟩, ⟨.polynomial 56, [80, 55, 82, 24, 34, 75, 65], ⟨178, true, (220899/1000000)⟩⟩]
def state42 : List Endpoint := [⟨178, true, (220899/1000000)⟩, ⟨789, true, (186349/1000000)⟩, ⟨689, true, (34431/125000)⟩, ⟨69, true, (72803/500000)⟩, ⟨157, true, (151029/1000000)⟩, ⟨156, true, (310987/1000000)⟩, ⟨234, true, (6571/50000)⟩, ⟨168, true, (13247/50000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 166, [43, 60, 69], ⟨14, false, (731507/1000000)⟩⟩, ⟨.polynomial 58, [94, 22, 20], ⟨24, true, (40447/100000)⟩⟩, ⟨.polynomial 167, [95, 19, 88], ⟨25, true, (352617/1000000)⟩⟩, ⟨.polynomial 126, [96, 92, 21], ⟨28, true, (15173/50000)⟩⟩, ⟨.polynomial 59, [96, 25, 58], ⟨34, true, (438941/1000000)⟩⟩, ⟨.polynomial 62, [96, 14, 83], ⟨14, true, (484201/1000000)⟩⟩, ⟨.polynomial 62, [5, 97, 84], ⟨17, false, (545507/1000000)⟩⟩, ⟨.polynomial 64, [95, 92, 23], ⟨239, true, (30241/100000)⟩⟩]
def state43 : List Endpoint := [⟨239, true, (30241/100000)⟩, ⟨17, false, (545507/1000000)⟩, ⟨14, true, (484201/1000000)⟩, ⟨34, true, (438941/1000000)⟩, ⟨28, true, (15173/50000)⟩, ⟨25, true, (352617/1000000)⟩, ⟨24, true, (40447/100000)⟩, ⟨14, false, (731507/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 65, [35, 20, 88], ⟨245, true, (469373/1000000)⟩⟩, ⟨.polynomial 127, [77, 47, 70], ⟨245, false, (134791/200000)⟩⟩, ⟨.polynomial 127, [1, 78, 71], ⟨259, false, (654261/1000000)⟩⟩, ⟨.polynomial 168, [30, 39, 45], ⟨124, true, (149209/200000)⟩⟩, ⟨.polynomial 169, [81, 39, 90], ⟨127, false, (9783/15625)⟩⟩, ⟨.polynomial 170, [40, 49, 39], ⟨249, true, (74079/100000)⟩⟩, ⟨.polynomial 128, [100, 42, 19], ⟨125, true, (100249/200000)⟩⟩, ⟨.polynomial 66, [101, 100, 23], ⟨259, true, (46671/100000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (46671/100000)⟩, ⟨125, true, (100249/200000)⟩, ⟨249, true, (74079/100000)⟩, ⟨127, false, (9783/15625)⟩, ⟨124, true, (149209/200000)⟩, ⟨259, false, (654261/1000000)⟩, ⟨245, false, (134791/200000)⟩, ⟨245, true, (469373/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [44, 65, 62], ⟨127, true, (62887/125000)⟩⟩, ⟨.polynomial 129, [45, 35, 24], ⟨128, true, (239829/500000)⟩⟩, ⟨.polynomial 130, [36, 103, 20], ⟨289, true, (121477/250000)⟩⟩, ⟨.polynomial 68, [43, 30, 99], ⟨345, true, (9639/25000)⟩⟩, ⟨.polynomial 69, [44, 68, 98], ⟨134, true, (607569/1000000)⟩⟩, ⟨.polynomial 70, [45, 68, 47], ⟨349, true, (6273/12500)⟩⟩, ⟨.polynomial 171, [102, 81, 32], ⟨456, true, (177409/500000)⟩⟩, ⟨.polynomial 172, [103, 48, 99], ⟨458, true, (283173/1000000)⟩⟩]
def state45 : List Endpoint := [⟨458, true, (283173/1000000)⟩, ⟨456, true, (177409/500000)⟩, ⟨349, true, (6273/12500)⟩, ⟨134, true, (607569/1000000)⟩, ⟨345, true, (9639/25000)⟩, ⟨289, true, (121477/250000)⟩, ⟨128, true, (239829/500000)⟩, ⟨127, true, (62887/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 71, [102, 49, 24], ⟨148, true, (6423/15625)⟩⟩, ⟨.polynomial 173, [84, 51, 70], ⟨469, true, (488721/1000000)⟩⟩, ⟨.polynomial 72, [51, 52, 27], ⟨489, true, (380247/1000000)⟩⟩, ⟨.polynomial 174, [4, 80], ⟨145, true, (146653/1000000)⟩⟩, ⟨.polynomial 175, [0], ⟨134, false, (853347/1000000)⟩⟩, ⟨.polynomial 133, [9], ⟨135, false, (15361/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [104, 116, 47, 123, 25, 36, 10], ⟨346, true, (52653/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [75, 80, 81, 124, 73, 118, 87], ⟨368, true, (153913/1000000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (153913/1000000)⟩, ⟨346, true, (52653/250000)⟩, ⟨135, false, (15361/25000)⟩, ⟨134, false, (853347/1000000)⟩, ⟨145, true, (146653/1000000)⟩, ⟨489, true, (380247/1000000)⟩, ⟨469, true, (488721/1000000)⟩, ⟨148, true, (6423/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨368, true, (153913/1000000)⟩, ⟨346, true, (52653/250000)⟩, ⟨135, false, (15361/25000)⟩, ⟨134, false, (853347/1000000)⟩, ⟨145, true, (146653/1000000)⟩, ⟨489, true, (380247/1000000)⟩, ⟨469, true, (488721/1000000)⟩, ⟨148, true, (6423/15625)⟩, ⟨458, true, (283173/1000000)⟩, ⟨349, true, (6273/12500)⟩, ⟨134, true, (607569/1000000)⟩, ⟨345, true, (9639/25000)⟩, ⟨289, true, (121477/250000)⟩, ⟨128, true, (239829/500000)⟩, ⟨127, true, (62887/125000)⟩, ⟨259, true, (46671/100000)⟩, ⟨125, true, (100249/200000)⟩, ⟨249, true, (74079/100000)⟩, ⟨127, false, (9783/15625)⟩, ⟨124, true, (149209/200000)⟩, ⟨259, false, (654261/1000000)⟩, ⟨245, false, (134791/200000)⟩, ⟨245, true, (469373/1000000)⟩, ⟨239, true, (30241/100000)⟩, ⟨17, false, (545507/1000000)⟩, ⟨14, true, (484201/1000000)⟩, ⟨28, true, (15173/50000)⟩, ⟨25, true, (352617/1000000)⟩, ⟨24, true, (40447/100000)⟩, ⟨14, false, (731507/1000000)⟩, ⟨178, true, (220899/1000000)⟩, ⟨789, true, (186349/1000000)⟩, ⟨689, true, (34431/125000)⟩, ⟨157, true, (151029/1000000)⟩, ⟨156, true, (310987/1000000)⟩, ⟨234, true, (6571/50000)⟩, ⟨168, true, (13247/50000)⟩, ⟨17, true, (298201/1000000)⟩, ⟨357, true, (159201/1000000)⟩, ⟨257, true, (28467/125000)⟩, ⟨248, true, (19433/125000)⟩, ⟨48, true, (551/1600)⟩, ⟨356, true, (54663/250000)⟩, ⟨369, true, (11641/100000)⟩, ⟨56, true, (166617/1000000)⟩, ⟨268, true, (5873/50000)⟩, ⟨246, true, (160381/1000000)⟩, ⟨389, true, (260381/1000000)⟩, ⟨46, true, (151089/1000000)⟩, ⟨138, true, (296539/1000000)⟩, ⟨359, true, (140669/500000)⟩, ⟨347, true, (133359/1000000)⟩, ⟨478, true, (97173/1000000)⟩, ⟨247, true, (148637/1000000)⟩, ⟨126, true, (48629/500000)⟩, ⟨189, true, (106793/1000000)⟩, ⟨149, true, (14023/125000)⟩, ⟨139, true, (120701/1000000)⟩, ⟨129, true, (104491/1000000)⟩, ⟨38, true, (165999/500000)⟩, ⟨679, true, (583/2000)⟩, ⟨167, true, (29491/100000)⟩, ⟨267, true, (6933/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 74, 77, 78, 81, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 45, 88, 92, 25, 19, 7], ⟨146, true, (245289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 46, 89, 93, 91, 54, 53], ⟨467, true, (104127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [75, 3, 50, 93, 91, 59, 58], ⟨169, true, (5033/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [32, 81, 40, 93, 29, 43, 16], ⟨278, true, (43099/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [33, 82, 41, 94, 63, 87, 53], ⟨378, true, (149261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [77, 86, 59, 92, 44, 43, 38], ⟨567, true, (163667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [77, 5, 60, 52, 77], ⟨126, false, (21679/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [78, 6, 61, 53, 22, 86, 84], ⟨569, true, (12171/40000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (12171/40000)⟩, ⟨126, false, (21679/100000)⟩, ⟨567, true, (163667/1000000)⟩, ⟨378, true, (149261/1000000)⟩, ⟨278, true, (43099/200000)⟩, ⟨169, true, (5033/50000)⟩, ⟨467, true, (104127/1000000)⟩, ⟨146, true, (245289/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [79, 86, 22, 61, 78, 66], ⟨279, false, (306591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [80, 87, 23, 62, 26, 65], ⟨479, true, (98609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [81, 88, 24, 63, 25, 89, 87], ⟨579, true, (133051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [81, 17, 95, 57, 104, 36, 100], ⟨16, true, (33649/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [82, 18, 96, 58, 31, 70], ⟨126, true, (98487/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [33, 5, 97, 98, 35, 30], ⟨246, true, (86009/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [34, 6, 98, 99, 49, 25, 23], ⟨346, true, (110099/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [35, 7, 99, 100, 86, 19, 71], ⟨146, false, (73033/125000)⟩⟩]
def state48 : List Endpoint := [⟨146, false, (73033/125000)⟩, ⟨346, true, (110099/500000)⟩, ⟨246, true, (86009/500000)⟩, ⟨126, true, (98487/1000000)⟩, ⟨16, true, (33649/250000)⟩, ⟨579, true, (133051/1000000)⟩, ⟨479, true, (98609/1000000)⟩, ⟨279, false, (306591/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [36, 8, 100, 101, 56, 24, 21], ⟨468, true, (205569/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [37, 9, 101, 102, 87, 96], ⟨469, false, (122553/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [36, 79, 80, 5, 81, 42], ⟨16, false, (773/2500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [37, 80, 81, 6, 77, 10], ⟨269, false, (197213/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [11, 80, 104, 82, 16, 32], ⟨268, true, (120587/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [12, 81, 105, 83, 90, 51, 76], ⟨168, false, (503737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [90, 102, 60, 73, 79, 78, 99], ⟨179, true, (103393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [89, 99, 75, 103, 51, 50, 49], ⟨27, true, (170987/500000)⟩⟩]
def state49 : List Endpoint := [⟨27, true, (170987/500000)⟩, ⟨179, true, (103393/1000000)⟩, ⟨168, false, (503737/1000000)⟩, ⟨268, true, (120587/1000000)⟩, ⟨269, false, (197213/1000000)⟩, ⟨16, false, (773/2500)⟩, ⟨469, false, (122553/200000)⟩, ⟨468, true, (205569/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [90, 100, 76, 104, 72, 68, 112], ⟨67, true, (1017/8000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [91, 101, 77, 105, 44, 41, 38], ⟨127, true, (138173/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [92, 102, 78, 106, 12, 111, 5], ⟨267, true, (59973/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [93, 103, 79, 107, 44, 42, 39], ⟨279, true, (13521/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [94, 104, 80, 108, 38, 110, 77], ⟨137, true, (208641/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [95, 105, 81, 109, 14, 71, 29], ⟨367, true, (37553/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [96, 106, 82, 110, 39, 80, 77], ⟨379, true, (81737/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [97, 107, 83, 111, 30, 65, 67], ⟨167, true, (167067/500000)⟩⟩]
def state50 : List Endpoint := [⟨167, true, (167067/500000)⟩, ⟨379, true, (81737/250000)⟩, ⟨367, true, (37553/200000)⟩, ⟨137, true, (208641/500000)⟩, ⟨279, true, (13521/25000)⟩, ⟨267, true, (59973/500000)⟩, ⟨127, true, (138173/250000)⟩, ⟨67, true, (1017/8000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨167, true, (167067/500000)⟩, ⟨379, true, (81737/250000)⟩, ⟨367, true, (37553/200000)⟩, ⟨137, true, (208641/500000)⟩, ⟨279, true, (13521/25000)⟩, ⟨267, true, (59973/500000)⟩, ⟨127, true, (138173/250000)⟩, ⟨67, true, (1017/8000)⟩, ⟨27, true, (170987/500000)⟩, ⟨179, true, (103393/1000000)⟩, ⟨168, false, (503737/1000000)⟩, ⟨268, true, (120587/1000000)⟩, ⟨269, false, (197213/1000000)⟩, ⟨16, false, (773/2500)⟩, ⟨469, false, (122553/200000)⟩, ⟨468, true, (205569/1000000)⟩, ⟨146, false, (73033/125000)⟩, ⟨346, true, (110099/500000)⟩, ⟨246, true, (86009/500000)⟩, ⟨126, true, (98487/1000000)⟩, ⟨16, true, (33649/250000)⟩, ⟨579, true, (133051/1000000)⟩, ⟨479, true, (98609/1000000)⟩, ⟨569, true, (12171/40000)⟩, ⟨126, false, (21679/100000)⟩, ⟨567, true, (163667/1000000)⟩, ⟨378, true, (149261/1000000)⟩, ⟨169, true, (5033/50000)⟩, ⟨467, true, (104127/1000000)⟩, ⟨368, true, (153913/1000000)⟩, ⟨135, false, (15361/25000)⟩, ⟨134, false, (853347/1000000)⟩, ⟨469, true, (488721/1000000)⟩, ⟨148, true, (6423/15625)⟩, ⟨134, true, (607569/1000000)⟩, ⟨125, true, (100249/200000)⟩, ⟨124, true, (149209/200000)⟩, ⟨245, false, (134791/200000)⟩, ⟨239, true, (30241/100000)⟩, ⟨14, false, (731507/1000000)⟩, ⟨178, true, (220899/1000000)⟩, ⟨789, true, (186349/1000000)⟩, ⟨689, true, (34431/125000)⟩, ⟨157, true, (151029/1000000)⟩, ⟨234, true, (6571/50000)⟩, ⟨168, true, (13247/50000)⟩, ⟨357, true, (159201/1000000)⟩, ⟨257, true, (28467/125000)⟩, ⟨248, true, (19433/125000)⟩, ⟨48, true, (551/1600)⟩, ⟨356, true, (54663/250000)⟩, ⟨369, true, (11641/100000)⟩, ⟨46, true, (151089/1000000)⟩, ⟨478, true, (97173/1000000)⟩, ⟨189, true, (106793/1000000)⟩, ⟨149, true, (14023/125000)⟩, ⟨139, true, (120701/1000000)⟩, ⟨129, true, (104491/1000000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 34, 35, 38, 39, 42, 48, 51, 53, 55, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 80, 84, 87, 88, 89, 90, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [60, 69, 53, 73, 32, 23, 42], ⟨679, true, (336969/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [17, 1, 29, 72, 40, 14], ⟨17, false, (266959/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [18, 2, 30, 73, 38, 20], ⟨247, true, (8017/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [19, 3, 31, 74, 40, 38, 81], ⟨257, false, (342433/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [20, 4, 32, 75, 69, 28], ⟨127, false, (609483/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [21, 5, 33, 76, 69, 62, 17], ⟨279, false, (148077/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [22, 6, 34, 77, 40, 23], ⟨347, true, (14333/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [23, 7, 35, 78, 69, 82, 57], ⟨357, false, (242853/1000000)⟩⟩]
def state51 : List Endpoint := [⟨357, false, (242853/1000000)⟩, ⟨347, true, (14333/100000)⟩, ⟨279, false, (148077/250000)⟩, ⟨127, false, (609483/1000000)⟩, ⟨257, false, (342433/1000000)⟩, ⟨247, true, (8017/50000)⟩, ⟨17, false, (266959/500000)⟩, ⟨679, true, (336969/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [24, 8, 36, 79, 39, 82], ⟨137, false, (55063/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, false⟩, [25, 9, 37, 80, 70, 65, 60], ⟨379, false, (497699/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,8, true⟩, [26, 10, 38, 81, 43, 25], ⟨478, true, (52991/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [27, 11, 39, 82, 27], ⟨167, false, (387137/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, true⟩, [28, 12, 40, 83, 71, 57], ⟨178, false, (22473/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 8,9, false⟩, [29, 13, 41, 84, 71, 67, 55], ⟨789, false, (38491/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [28, 13, 36, 42, 58, 94, 52], ⟨237, true, (9357/62500)⟩⟩, ⟨.polynomial 82, [100, 67, 33], ⟨24, true, (416107/1000000)⟩⟩]
def state52 : List Endpoint := [⟨24, true, (416107/1000000)⟩, ⟨237, true, (9357/62500)⟩, ⟨789, false, (38491/125000)⟩, ⟨178, false, (22473/62500)⟩, ⟨167, false, (387137/1000000)⟩, ⟨478, true, (52991/500000)⟩, ⟨379, false, (497699/1000000)⟩, ⟨137, false, (55063/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 85, [100, 36, 90], ⟨13, true, (80149/250000)⟩⟩, ⟨.polynomial 87, [101, 98, 46], ⟨38, true, (339913/1000000)⟩⟩, ⟨.polynomial 176, [98, 37, 92], ⟨123, true, (284487/1000000)⟩⟩, ⟨.polynomial 91, [16, 66, 92], ⟨245, true, (120269/250000)⟩⟩, ⟨.polynomial 135, [17, 26, 91], ⟨124, true, (50377/62500)⟩⟩, ⟨.polynomial 135, [86, 27, 92], ⟨247, false, (222057/1000000)⟩⟩, ⟨.polynomial 177, [86, 40, 99], ⟨469, false, (38101/62500)⟩⟩, ⟨.polynomial 136, [20, 27, 45], ⟨249, true, (799789/1000000)⟩⟩]
def state53 : List Endpoint := [⟨249, true, (799789/1000000)⟩, ⟨469, false, (38101/62500)⟩, ⟨247, false, (222057/1000000)⟩, ⟨124, true, (50377/62500)⟩, ⟨245, true, (120269/250000)⟩, ⟨123, true, (284487/1000000)⟩, ⟨38, true, (339913/1000000)⟩, ⟨13, true, (80149/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 92, [102, 101, 47], ⟨259, true, (19611/40000)⟩⟩, ⟨.polynomial 94, [30, 102, 24], ⟨279, true, (109983/200000)⟩⟩, ⟨.polynomial 94, [20, 31, 103], ⟨679, false, (189681/500000)⟩⟩, ⟨.polynomial 178, [38, 104, 69], ⟨289, true, (97807/200000)⟩⟩, ⟨.polynomial 95, [21, 74, 101], ⟨345, true, (395531/1000000)⟩⟩, ⟨.polynomial 96, [22, 32, 100], ⟨134, true, (163403/250000)⟩⟩, ⟨.polynomial 97, [23, 31, 52], ⟨349, true, (568887/1000000)⟩⟩, ⟨.polynomial 98, [104, 59, 56], ⟨456, true, (180397/500000)⟩⟩]
def state54 : List Endpoint := [⟨456, true, (180397/500000)⟩, ⟨349, true, (568887/1000000)⟩, ⟨134, true, (163403/250000)⟩, ⟨345, true, (395531/1000000)⟩, ⟨289, true, (97807/200000)⟩, ⟨679, false, (189681/500000)⟩, ⟨279, true, (109983/200000)⟩, ⟨259, true, (19611/40000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨456, true, (180397/500000)⟩, ⟨349, true, (568887/1000000)⟩, ⟨134, true, (163403/250000)⟩, ⟨345, true, (395531/1000000)⟩, ⟨289, true, (97807/200000)⟩, ⟨679, false, (189681/500000)⟩, ⟨279, true, (109983/200000)⟩, ⟨259, true, (19611/40000)⟩, ⟨249, true, (799789/1000000)⟩, ⟨469, false, (38101/62500)⟩, ⟨247, false, (222057/1000000)⟩, ⟨124, true, (50377/62500)⟩, ⟨245, true, (120269/250000)⟩, ⟨123, true, (284487/1000000)⟩, ⟨38, true, (339913/1000000)⟩, ⟨13, true, (80149/250000)⟩, ⟨24, true, (416107/1000000)⟩, ⟨237, true, (9357/62500)⟩, ⟨789, false, (38491/125000)⟩, ⟨178, false, (22473/62500)⟩, ⟨167, false, (387137/1000000)⟩, ⟨478, true, (52991/500000)⟩, ⟨379, false, (497699/1000000)⟩, ⟨137, false, (55063/100000)⟩, ⟨357, false, (242853/1000000)⟩, ⟨279, false, (148077/250000)⟩, ⟨127, false, (609483/1000000)⟩, ⟨257, false, (342433/1000000)⟩, ⟨17, false, (266959/500000)⟩, ⟨679, true, (336969/1000000)⟩, ⟨167, true, (167067/500000)⟩, ⟨367, true, (37553/200000)⟩, ⟨137, true, (208641/500000)⟩, ⟨267, true, (59973/500000)⟩, ⟨127, true, (138173/250000)⟩, ⟨67, true, (1017/8000)⟩, ⟨27, true, (170987/500000)⟩, ⟨179, true, (103393/1000000)⟩, ⟨168, false, (503737/1000000)⟩, ⟨468, true, (205569/1000000)⟩, ⟨146, false, (73033/125000)⟩, ⟨16, true, (33649/250000)⟩, ⟨579, true, (133051/1000000)⟩, ⟨479, true, (98609/1000000)⟩, ⟨378, true, (149261/1000000)⟩, ⟨169, true, (5033/50000)⟩, ⟨467, true, (104127/1000000)⟩, ⟨368, true, (153913/1000000)⟩, ⟨135, false, (15361/25000)⟩, ⟨245, false, (134791/200000)⟩, ⟨239, true, (30241/100000)⟩, ⟨14, false, (731507/1000000)⟩, ⟨178, true, (220899/1000000)⟩, ⟨789, true, (186349/1000000)⟩, ⟨157, true, (151029/1000000)⟩, ⟨168, true, (13247/50000)⟩, ⟨248, true, (19433/125000)⟩, ⟨48, true, (551/1600)⟩, ⟨149, true, (14023/125000)⟩, ⟨129, true, (104491/1000000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 47, 48, 52, 53, 54, 58, 59, 60, 61, 62, 69, 70, 71, 72, 73, 75, 77, 80, 81, 87, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 3, [73, 21, 69], ⟨458, true, (145991/500000)⟩⟩, ⟨.polynomial 137, [72, 47, 31], ⟨146, true, (531261/1000000)⟩⟩, ⟨.polynomial 138, [73, 23, 54], ⟨148, true, (419881/1000000)⟩⟩, ⟨.polynomial 99, [49, 46, 32], ⟨469, true, (107941/200000)⟩⟩, ⟨.polynomial 139, [25, 47, 57], ⟨489, true, (19547/50000)⟩⟩, ⟨.polynomial 6, [18, 61, 83, 16, 68], ⟨234, true, (142931/1000000)⟩⟩, ⟨.polynomial 179, [18, 65, 17, 13, 70], ⟨125, true, (509293/1000000)⟩⟩, ⟨.polynomial 12, [23, 78, 89, 18, 17], ⟨14, true, (102369/200000)⟩⟩]
def state55 : List Endpoint := [⟨14, true, (102369/200000)⟩, ⟨125, true, (509293/1000000)⟩, ⟨234, true, (142931/1000000)⟩, ⟨489, true, (19547/50000)⟩, ⟨469, true, (107941/200000)⟩, ⟨148, true, (419881/1000000)⟩, ⟨146, true, (531261/1000000)⟩, ⟨458, true, (145991/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 13, [2, 3, 16, 83, 70], ⟨248, true, (20063/125000)⟩⟩, ⟨.polynomial 180, [9, 67, 81, 7, 18], ⟨145, true, (147441/1000000)⟩⟩, ⟨.polynomial 23, [95, 68, 91, 21, 61], ⟨129, true, (116737/1000000)⟩⟩, ⟨.polynomial 142, [26, 48, 92, 43, 39], ⟨139, true, (134767/1000000)⟩⟩, ⟨.polynomial 143, [14, 82, 0, 2, 60], ⟨149, true, (131267/1000000)⟩⟩, ⟨.polynomial 181, [46, 58, 89, 43, 18], ⟨126, true, (56869/500000)⟩⟩, ⟨.polynomial 182, [53, 59, 10, 69, 54], ⟨689, true, (5603/20000)⟩⟩, ⟨.polynomial 183, [51, 86, 97, 49, 25], ⟨17, true, (46837/125000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (46837/125000)⟩, ⟨689, true, (5603/20000)⟩, ⟨126, true, (56869/500000)⟩, ⟨149, true, (131267/1000000)⟩, ⟨139, true, (134767/1000000)⟩, ⟨129, true, (116737/1000000)⟩, ⟨145, true, (147441/1000000)⟩, ⟨248, true, (20063/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 184, [33, 69, 22, 60, 38], ⟨278, true, (13811/62500)⟩⟩, ⟨.polynomial 146, [51, 63, 50, 88, 37], ⟨247, true, (177469/1000000)⟩⟩, ⟨.polynomial 147, [0, 55, 24, 89, 44], ⟨479, true, (3563/31250)⟩⟩, ⟨.polynomial 185, [52, 0, 25, 65, 24], ⟨247, true, (186989/1000000)⟩⟩, ⟨.polynomial 186, [54, 89, 3, 74, 39], ⟨257, true, (117883/500000)⟩⟩, ⟨.polynomial 187, [0, 58, 55, 63, 46], ⟨157, true, (165307/1000000)⟩⟩, ⟨.polynomial 148, [5, 64, 28, 91, 40], ⟨257, true, (65391/250000)⟩⟩, ⟨.polynomial 148, [6, 65, 29, 92, 50], ⟨789, true, (29401/125000)⟩⟩]
def state57 : List Endpoint := [⟨789, true, (29401/125000)⟩, ⟨257, true, (65391/250000)⟩, ⟨157, true, (165307/1000000)⟩, ⟨257, true, (117883/500000)⟩, ⟨247, true, (186989/1000000)⟩, ⟨479, true, (3563/31250)⟩, ⟨247, true, (177469/1000000)⟩, ⟨278, true, (13811/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 150, [56, 70, 55, 95, 44], ⟨347, true, (7867/50000)⟩⟩, ⟨.polynomial 188, [57, 94, 69, 3, 44], ⟨357, true, (44137/250000)⟩⟩, ⟨.polynomial 189, [57, 2, 70, 55, 48], ⟨678, true, (189793/1000000)⟩⟩, ⟨.polynomial 190, [73, 3, 8, 0, 32], ⟨478, true, (121601/1000000)⟩⟩, ⟨.polynomial 191, [35, 4, 32, 70, 53], ⟨589, true, (152271/500000)⟩⟩, ⟨.polynomial 192, [25, 5, 10, 14, 34], ⟨489, true, (20941/50000)⟩⟩, ⟨.polynomial 193, [75, 6, 67, 15, 35], ⟨189, true, (138763/1000000)⟩⟩, ⟨.polynomial 194, [68, 47, 37, 23, 20, 113, 57], ⟨49, true, (27511/50000)⟩⟩]
def state58 : List Endpoint := [⟨49, true, (27511/50000)⟩, ⟨189, true, (138763/1000000)⟩, ⟨489, true, (20941/50000)⟩, ⟨589, true, (152271/500000)⟩, ⟨478, true, (121601/1000000)⟩, ⟨678, true, (189793/1000000)⟩, ⟨357, true, (44137/250000)⟩, ⟨347, true, (7867/50000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨49, true, (27511/50000)⟩, ⟨189, true, (138763/1000000)⟩, ⟨489, true, (20941/50000)⟩, ⟨589, true, (152271/500000)⟩, ⟨478, true, (121601/1000000)⟩, ⟨678, true, (189793/1000000)⟩, ⟨357, true, (44137/250000)⟩, ⟨347, true, (7867/50000)⟩, ⟨789, true, (29401/125000)⟩, ⟨257, true, (65391/250000)⟩, ⟨247, true, (186989/1000000)⟩, ⟨479, true, (3563/31250)⟩, ⟨17, true, (46837/125000)⟩, ⟨126, true, (56869/500000)⟩, ⟨149, true, (131267/1000000)⟩, ⟨129, true, (116737/1000000)⟩, ⟨145, true, (147441/1000000)⟩, ⟨248, true, (20063/125000)⟩, ⟨125, true, (509293/1000000)⟩, ⟨234, true, (142931/1000000)⟩, ⟨469, true, (107941/200000)⟩, ⟨148, true, (419881/1000000)⟩, ⟨146, true, (531261/1000000)⟩, ⟨458, true, (145991/500000)⟩, ⟨456, true, (180397/500000)⟩, ⟨349, true, (568887/1000000)⟩, ⟨134, true, (163403/250000)⟩, ⟨345, true, (395531/1000000)⟩, ⟨679, false, (189681/500000)⟩, ⟨279, true, (109983/200000)⟩, ⟨259, true, (19611/40000)⟩, ⟨249, true, (799789/1000000)⟩, ⟨469, false, (38101/62500)⟩, ⟨124, true, (50377/62500)⟩, ⟨245, true, (120269/250000)⟩, ⟨123, true, (284487/1000000)⟩, ⟨38, true, (339913/1000000)⟩, ⟨237, true, (9357/62500)⟩, ⟨167, false, (387137/1000000)⟩, ⟨379, false, (497699/1000000)⟩, ⟨137, false, (55063/100000)⟩, ⟨357, false, (242853/1000000)⟩, ⟨279, false, (148077/250000)⟩, ⟨127, false, (609483/1000000)⟩, ⟨167, true, (167067/500000)⟩, ⟨367, true, (37553/200000)⟩, ⟨267, true, (59973/500000)⟩, ⟨127, true, (138173/250000)⟩, ⟨67, true, (1017/8000)⟩, ⟨179, true, (103393/1000000)⟩, ⟨168, false, (503737/1000000)⟩, ⟨16, true, (33649/250000)⟩, ⟨579, true, (133051/1000000)⟩, ⟨378, true, (149261/1000000)⟩, ⟨169, true, (5033/50000)⟩, ⟨467, true, (104127/1000000)⟩, ⟨368, true, (153913/1000000)⟩, ⟨135, false, (15361/25000)⟩, ⟨245, false, (134791/200000)⟩, ⟨239, true, (30241/100000)⟩, ⟨48, true, (551/1600)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 18, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 45, 46, 49, 52, 54, 55, 56, 57, 58, 62, 63, 65, 66, 67, 69, 70, 73, 74, 76, 77, 78, 79, 80, 81, 82, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 195, [28, 69, 46, 0, 77, 82, 29], ⟨46, false, (153677/500000)⟩⟩, ⟨.polynomial 152, [34, 82, 22, 85, 18, 52, 65], ⟨46, true, (162627/1000000)⟩⟩, ⟨.polynomial 153, [16, 86, 17, 0, 33, 53, 68], ⟨69, true, (160001/1000000)⟩⟩, ⟨.polynomial 196, [12, 0, 55, 87, 33, 51, 45], ⟨56, true, (196773/1000000)⟩⟩, ⟨.polynomial 197, [53, 88, 33, 55, 19, 52, 47], ⟨69, true, (80783/500000)⟩⟩, ⟨.polynomial 30, [32, 86, 28, 88, 81, 1, 4], ⟨358, true, (267569/1000000)⟩⟩, ⟨.polynomial 108, [32, 87, 27, 89, 82, 57, 5], ⟨138, true, (182773/500000)⟩⟩, ⟨.polynomial 154, [83, 2, 9, 90, 32, 88, 6], ⟨389, true, (1391/4000)⟩⟩]
def state59 : List Endpoint := [⟨389, true, (1391/4000)⟩, ⟨138, true, (182773/500000)⟩, ⟨358, true, (267569/1000000)⟩, ⟨69, true, (80783/500000)⟩, ⟨56, true, (196773/1000000)⟩, ⟨69, true, (160001/1000000)⟩, ⟨46, true, (162627/1000000)⟩, ⟨46, false, (153677/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 198, [9, 42, 11, 41, 79, 25, 73], ⟨158, true, (74809/200000)⟩⟩, ⟨.polynomial 199, [17, 42, 10, 19, 58, 26, 74], ⟨178, true, (265399/1000000)⟩⟩, ⟨.polynomial 200, [32, 19, 65, 28, 82, 88, 48], ⟨245, true, (518263/1000000)⟩⟩, ⟨.polynomial 201, [33, 41, 65, 0, 25, 89, 43], ⟨125, true, (26643/50000)⟩⟩, ⟨.polynomial 110, [88, 97, 72, 47, 48, 45, 79], ⟨128, true, (488407/1000000)⟩⟩, ⟨.polynomial 202, [87, 48, 19, 46, 20, 1, 56], ⟨345, true, (8289/20000)⟩⟩, ⟨.polynomial 203, [18, 29, 22, 47, 25, 1, 57], ⟨489, true, (106429/250000)⟩⟩, ⟨.polynomial 155, [1, 28, 31, 95, 41, 93, 72], ⟨246, true, (197963/1000000)⟩⟩]
def state60 : List Endpoint := [⟨246, true, (197963/1000000)⟩, ⟨489, true, (106429/250000)⟩, ⟨345, true, (8289/20000)⟩, ⟨128, true, (488407/1000000)⟩, ⟨125, true, (26643/50000)⟩, ⟨245, true, (518263/1000000)⟩, ⟨178, true, (265399/1000000)⟩, ⟨158, true, (74809/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨246, true, (197963/1000000)⟩, ⟨489, true, (106429/250000)⟩, ⟨125, true, (26643/50000)⟩, ⟨178, true, (265399/1000000)⟩, ⟨158, true, (74809/200000)⟩, ⟨389, true, (1391/4000)⟩, ⟨138, true, (182773/500000)⟩, ⟨358, true, (267569/1000000)⟩, ⟨478, true, (121601/1000000)⟩, ⟨678, true, (189793/1000000)⟩, ⟨347, true, (7867/50000)⟩, ⟨789, true, (29401/125000)⟩, ⟨257, true, (65391/250000)⟩, ⟨247, true, (186989/1000000)⟩, ⟨17, true, (46837/125000)⟩, ⟨126, true, (56869/500000)⟩, ⟨149, true, (131267/1000000)⟩, ⟨129, true, (116737/1000000)⟩, ⟨234, true, (142931/1000000)⟩, ⟨469, true, (107941/200000)⟩, ⟨146, true, (531261/1000000)⟩, ⟨456, true, (180397/500000)⟩, ⟨134, true, (163403/250000)⟩, ⟨679, false, (189681/500000)⟩, ⟨279, true, (109983/200000)⟩, ⟨259, true, (19611/40000)⟩, ⟨249, true, (799789/1000000)⟩, ⟨124, true, (50377/62500)⟩, ⟨123, true, (284487/1000000)⟩, ⟨237, true, (9357/62500)⟩, ⟨379, false, (497699/1000000)⟩, ⟨137, false, (55063/100000)⟩, ⟨357, false, (242853/1000000)⟩, ⟨279, false, (148077/250000)⟩, ⟨127, false, (609483/1000000)⟩, ⟨167, true, (167067/500000)⟩, ⟨367, true, (37553/200000)⟩, ⟨127, true, (138173/250000)⟩, ⟨179, true, (103393/1000000)⟩, ⟨168, false, (503737/1000000)⟩, ⟨579, true, (133051/1000000)⟩, ⟨378, true, (149261/1000000)⟩, ⟨467, true, (104127/1000000)⟩, ⟨368, true, (153913/1000000)⟩, ⟨135, false, (15361/25000)⟩, ⟨245, false, (134791/200000)⟩, ⟨239, true, (30241/100000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 4, 6, 7, 8, 9, 10, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 35, 36, 38, 40, 42, 44, 45, 46, 47, 49, 51, 53, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 156, [4, 63, 6, 61, 7, 15, 44], ⟨268, true, (161471/1000000)⟩⟩, ⟨.polynomial 204, [58, 0, 54, 1, 9, 62, 49], ⟨267, true, (121589/1000000)⟩⟩, ⟨.polynomial 205, [61, 26, 3, 31, 7, 15, 51], ⟨278, true, (221677/1000000)⟩⟩, ⟨.polynomial 206, [57, 16, 19, 15, 59, 40, 36], ⟨145, true, (174107/1000000)⟩⟩, ⟨.polynomial 207, [7, 50, 45, 21, 10, 28, 35], ⟨289, true, (271237/500000)⟩⟩, ⟨.polynomial 114, [1, 65, 25, 30, 26, 22, 55], ⟨156, true, (72893/200000)⟩⟩, ⟨.polynomial 208, [2, 30, 61, 31, 63, 23, 56], ⟨157, true, (174011/1000000)⟩⟩, ⟨.polynomial 209, [22, 17, 42, 25, 5, 29, 41], ⟨346, true, (7441/31250)⟩⟩]
def state61 : List Endpoint := [⟨346, true, (7441/31250)⟩, ⟨157, true, (174011/1000000)⟩, ⟨156, true, (72893/200000)⟩, ⟨289, true, (271237/500000)⟩, ⟨145, true, (174107/1000000)⟩, ⟨278, true, (221677/1000000)⟩, ⟨267, true, (121589/1000000)⟩, ⟨268, true, (161471/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 159, [46, 71, 32, 66, 25, 44, 42], ⟨369, true, (2713/20000)⟩⟩, ⟨.polynomial 210, [70, 64, 7, 5, 21, 29, 60], ⟨567, true, (389/2000)⟩⟩, ⟨.polynomial 116, [71, 26, 70, 6, 35, 30, 61], ⟨569, true, (41611/125000)⟩⟩, ⟨.polynomial 211, [13, 53, 4, 11, 23, 31, 45], ⟨456, true, (7511/20000)⟩⟩, ⟨.polynomial 212, [9, 66, 23, 14, 7, 5, 45], ⟨158, true, (405777/1000000)⟩⟩, ⟨.polynomial 213, [56, 67, 18, 7, 4, 0, 57], ⟨689, true, (19947/62500)⟩⟩, ⟨.polynomial 214, [23, 68, 25, 8, 0, 7, 37], ⟨158, true, (104723/250000)⟩⟩, ⟨.polynomial 46, [33, 9, 37, 76, 43, 3, 66], ⟨356, true, (50641/200000)⟩⟩]
def state62 : List Endpoint := [⟨356, true, (50641/200000)⟩, ⟨158, true, (104723/250000)⟩, ⟨689, true, (19947/62500)⟩, ⟨158, true, (405777/1000000)⟩, ⟨456, true, (7511/20000)⟩, ⟨569, true, (41611/125000)⟩, ⟨567, true, (389/2000)⟩, ⟨369, true, (2713/20000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨356, true, (50641/200000)⟩, ⟨158, true, (104723/250000)⟩, ⟨689, true, (19947/62500)⟩, ⟨569, true, (41611/125000)⟩, ⟨567, true, (389/2000)⟩, ⟨346, true, (7441/31250)⟩, ⟨267, true, (121589/1000000)⟩, ⟨268, true, (161471/1000000)⟩, ⟨246, true, (197963/1000000)⟩, ⟨389, true, (1391/4000)⟩, ⟨478, true, (121601/1000000)⟩, ⟨789, true, (29401/125000)⟩, ⟨257, true, (65391/250000)⟩, ⟨17, true, (46837/125000)⟩, ⟨126, true, (56869/500000)⟩, ⟨149, true, (131267/1000000)⟩, ⟨129, true, (116737/1000000)⟩, ⟨234, true, (142931/1000000)⟩, ⟨469, true, (107941/200000)⟩, ⟨146, true, (531261/1000000)⟩, ⟨679, false, (189681/500000)⟩, ⟨259, true, (19611/40000)⟩, ⟨249, true, (799789/1000000)⟩, ⟨124, true, (50377/62500)⟩, ⟨379, false, (497699/1000000)⟩, ⟨357, false, (242853/1000000)⟩, ⟨168, false, (503737/1000000)⟩, ⟨579, true, (133051/1000000)⟩, ⟨378, true, (149261/1000000)⟩, ⟨467, true, (104127/1000000)⟩, ⟨368, true, (153913/1000000)⟩, ⟨245, false, (134791/200000)⟩, ⟨239, true, (30241/100000)⟩, ⟨489, false, (279807260977/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 5, 6, 8, 14, 15, 16, 21, 24, 27, 28, 30, 31, 32, 33, 34, 35, 36, 39, 41, 42, 43, 46, 48, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 80, 81, 82] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 215, [28, 3, 11, 0, 9, 4, 24], ⟨568, true, (88849/250000)⟩⟩, ⟨.polynomial 119, [18, 39, 45, 13, 46, 43, 26], ⟨248, true, (95257/500000)⟩⟩, ⟨.polynomial 216, [7, 40, 32, 44, 46, 6, 27], ⟨468, true, (7019/31250)⟩⟩, ⟨.polynomial 163, [0, 30, 5, 45, 21, 41, 36], ⟨567, true, (196131/1000000)⟩⟩, ⟨.polynomial 51, [23, 42, 33, 5, 44, 3, 38], ⟨167, true, (171333/500000)⟩⟩, ⟨.polynomial 165, [49, 19, 3, 48, 50, 24, 31], ⟨234, true, (38563/250000)⟩⟩, ⟨.polynomial 217, [45, 12, 22, 2, 27, 1, 26], ⟨125, true, (53301/100000)⟩⟩, ⟨.polynomial 218, [46, 36, 22, 3, 48, 2, 27], ⟨145, true, (35479/200000)⟩⟩]
def state63 : List Endpoint := [⟨145, true, (35479/200000)⟩, ⟨125, true, (53301/100000)⟩, ⟨234, true, (38563/250000)⟩, ⟨167, true, (171333/500000)⟩, ⟨567, true, (196131/1000000)⟩, ⟨468, true, (7019/31250)⟩, ⟨248, true, (95257/500000)⟩, ⟨568, true, (88849/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨145, true, (35479/200000)⟩, ⟨125, true, (53301/100000)⟩, ⟨234, true, (38563/250000)⟩, ⟨268, true, (161471/1000000)⟩, ⟨246, true, (197963/1000000)⟩, ⟨478, true, (121601/1000000)⟩, ⟨789, true, (29401/125000)⟩, ⟨17, true, (46837/125000)⟩, ⟨126, true, (56869/500000)⟩, ⟨146, true, (531261/1000000)⟩, ⟨249, true, (799789/1000000)⟩, ⟨124, true, (50377/62500)⟩, ⟨378, true, (149261/1000000)⟩, ⟨245, false, (134791/200000)⟩, ⟨239, true, (30241/100000)⟩, ⟨349, false, (32462041309/40000000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 15, 16, 18, 19, 21, 22, 27, 30, 31, 36, 39, 40, 43, 44, 45, 46, 48, 54, 55, 56] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 54, [2, 6, 10, 12, 14, 5, 15], ⟨278, true, (59279/250000)⟩⟩, ⟨.polynomial 219, [1, 0, 2, 6, 12, 19, 14], ⟨178, true, (16863/62500)⟩⟩, ⟨.polynomial 62, [23, 9, 21], ⟨14, true, (70087/125000)⟩⟩, ⟨.polynomial 168, [7, 11, 12], ⟨124, true, (421481/500000)⟩⟩, ⟨.polynomial 168, [20, 8, 12], ⟨146, false, (34753/62500)⟩⟩, ⟨.polynomial 71, [24, 10, 3], ⟨148, true, (484409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [23, 9, 26, 28, 3, 2, 0], ⟨146, true, (575761/1000000)⟩⟩]
def state64 : List Endpoint := [⟨146, true, (575761/1000000)⟩, ⟨148, true, (484409/1000000)⟩, ⟨146, false, (34753/62500)⟩, ⟨124, true, (421481/500000)⟩, ⟨14, true, (70087/125000)⟩, ⟨178, true, (16863/62500)⟩, ⟨278, true, (59279/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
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
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 0) (u := 2) (low := (575761/1000000)) (high := (34753/62500))
    hstate64 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpmm
