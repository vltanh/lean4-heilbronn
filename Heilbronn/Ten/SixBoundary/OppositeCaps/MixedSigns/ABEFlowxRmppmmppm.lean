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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRmppmm

/-! The scalar contradiction of the AB/EF route Rmppmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31247994453/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((82468911329/1100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((17828926474987/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-53706393759/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3262774917/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1234359605287/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1532953303/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-194042427/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-32964821109/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-152084993307/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((42236568437/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  let tb20 := (Bracket.fact (5,6,2) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht19 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨235, false, (83857/125000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (66151/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (85654657699/250000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3945046019/12500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (13762993467/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((13762993467/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (131373936519/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((131373936519/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (100436271/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((100436271/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (433849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((433849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (838905717/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((838905717/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (572148036833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((572148036833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (34106866491/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((34106866491/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (6768643233/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((6768643233/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (170033556087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((170033556087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (73169676921/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((73169676921/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (83857/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((83857/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (861709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((861709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (4550155286051/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((4550155286051/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (3148327225927/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3148327225927/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (159279417219/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((159279417219/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (433849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((433849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (200730297391/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((200730297391/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6198538955297/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6198538955297/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6212862220097/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6212862220097/11000000000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (18922940851/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-18922940851/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (118626063481/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-118626063481/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (66151/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-66151/500000))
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
    floor_seed hs (2,5,1) true (85654657699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85654657699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (250917742991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-250917742991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3945046019/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3945046019/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [[(-1,[567, 148]), (1,[678, 145]), (-1,[578, 146]), (-1,[568, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(1,[356, 578]), (-1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    signed_clause hs C68.terms (by
      have h := p.upper_area.2
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 64, 73, 66, 15], ⟨15, true, (54689/500000)⟩⟩, ⟨.polynomial 1, [75, 63, 73, 68, 17], ⟨56, true, (494/3125)⟩⟩, ⟨.polynomial 2, [76, 47, 73, 49, 21], ⟨358, true, (31589/250000)⟩⟩, ⟨.polynomial 3, [78, 37, 73, 48, 9], ⟨48, true, (105467/1000000)⟩⟩, ⟨.polynomial 4, [61, 34, 59, 37, 4], ⟨247, true, (72549/500000)⟩⟩, ⟨.polynomial 5, [51, 39, 50, 41, 11], ⟨148, true, (33413/250000)⟩⟩, ⟨.polynomial 6, [52, 36, 50, 39, 6], ⟨347, true, (140019/1000000)⟩⟩, ⟨.polynomial 7, [85, 48, 81, 60, 19], ⟨57, true, (26977/200000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (26977/200000)⟩, ⟨347, true, (140019/1000000)⟩, ⟨148, true, (33413/250000)⟩, ⟨247, true, (72549/500000)⟩, ⟨48, true, (105467/1000000)⟩, ⟨358, true, (31589/250000)⟩, ⟨56, true, (494/3125)⟩, ⟨15, true, (54689/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [82, 37, 7, 48, 13], ⟨59, true, (6847/62500)⟩⟩, ⟨.polynomial 9, [69, 38, 63, 49, 14], ⟨259, true, (140069/1000000)⟩⟩, ⟨.polynomial 10, [83, 42, 74, 56, 12], ⟨14, true, (176767/1000000)⟩⟩, ⟨.polynomial 11, [68, 50, 62, 57, 22], ⟨146, true, (77559/500000)⟩⟩, ⟨.polynomial 12, [38, 91, 60, 86, 2, 84, 27], ⟨256, true, (20843/200000)⟩⟩, ⟨.polynomial 13, [64, 81, 61, 2, 63, 82, 36], ⟨169, true, (99033/1000000)⟩⟩, ⟨.polynomial 14, [60, 6, 47, 88, 7, 13, 28], ⟨137, true, (208493/1000000)⟩⟩, ⟨.polynomial 15, [61, 77, 9, 87, 60, 80, 18], ⟨46, true, (94503/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (94503/1000000)⟩, ⟨137, true, (208493/1000000)⟩, ⟨169, true, (99033/1000000)⟩, ⟨256, true, (20843/200000)⟩, ⟨146, true, (77559/500000)⟩, ⟨14, true, (176767/1000000)⟩, ⟨259, true, (140069/1000000)⟩, ⟨59, true, (6847/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 68, 78, 76, 87, 3, 38], ⟨368, true, (117347/1000000)⟩⟩, ⟨.polynomial 17, [50, 69, 48, 71, 11, 70, 27], ⟨178, true, (103273/1000000)⟩⟩, ⟨.polynomial 18, [51, 8, 48, 72, 50, 71, 28], ⟨179, true, (104151/1000000)⟩⟩, ⟨.polynomial 19, [93, 67, 59, 96, 10, 77, 34], ⟨256, true, (121693/1000000)⟩⟩, ⟨.polynomial 20, [66, 68, 52, 78, 64, 71, 22], ⟨246, true, (139163/1000000)⟩⟩, ⟨.polynomial 21, [81, 54, 62, 78, 74, 67, 22], ⟨237, true, (55541/250000)⟩⟩, ⟨.polynomial 22, [75, 16, 47, 79, 74, 55, 23], ⟨278, true, (80921/500000)⟩⟩, ⟨.polynomial 23, [76, 55, 47, 80, 13, 56, 24], ⟨279, true, (162977/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (162977/1000000)⟩, ⟨278, true, (80921/500000)⟩, ⟨237, true, (55541/250000)⟩, ⟨246, true, (139163/1000000)⟩, ⟨256, true, (121693/1000000)⟩, ⟨179, true, (104151/1000000)⟩, ⟨178, true, (103273/1000000)⟩, ⟨368, true, (117347/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 57, 52, 70, 65, 12, 25], ⟨367, true, (40201/250000)⟩⟩, ⟨.polynomial 25, [53, 19, 50, 13, 52, 58, 26], ⟨678, true, (100481/1000000)⟩⟩, ⟨.polynomial 26, [100, 59, 25, 19, 99, 61, 31], ⟨47, true, (7621/62500)⟩⟩, ⟨.polynomial 27, [84, 51, 59, 80, 77, 62, 35], ⟨157, true, (23119/200000)⟩⟩, ⟨.polynomial 28, [71, 90, 27, 11, 101, 55, 46], ⟨168, true, (77603/500000)⟩⟩, ⟨.polynomial 29, [103, 11, 28, 67, 102, 54, 34], ⟨78, true, (4969/40000)⟩⟩, ⟨.polynomial 30, [102, 93, 5], ⟨37, true, (86701/250000)⟩⟩, ⟨.polynomial 31, [103, 93, 14], ⟨38, true, (303347/1000000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (303347/1000000)⟩, ⟨37, true, (86701/250000)⟩, ⟨78, true, (4969/40000)⟩, ⟨168, true, (77603/500000)⟩, ⟨157, true, (23119/200000)⟩, ⟨47, true, (7621/62500)⟩, ⟨678, true, (100481/1000000)⟩, ⟨367, true, (40201/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [24, 2, 57], ⟨58, true, (35211/100000)⟩⟩, ⟨.polynomial 33, [11, 86, 74], ⟨235, true, (102041/250000)⟩⟩, ⟨.polynomial 34, [29, 10, 64], ⟨249, true, (16043/40000)⟩⟩, ⟨.polynomial 35, [88, 12, 60], ⟨258, true, (173921/500000)⟩⟩, ⟨.polynomial 36, [87, 85, 7], ⟨128, true, (170603/500000)⟩⟩, ⟨.polynomial 37, [88, 85, 23], ⟨129, true, (285033/1000000)⟩⟩, ⟨.polynomial 38, [31, 75, 68], ⟨349, true, (326019/1000000)⟩⟩, ⟨.polynomial 39, [74, 72, 11], ⟨145, true, (60319/200000)⟩⟩]
def state4 : List Endpoint := [⟨145, true, (60319/200000)⟩, ⟨349, true, (326019/1000000)⟩, ⟨129, true, (285033/1000000)⟩, ⟨128, true, (170603/500000)⟩, ⟨258, true, (173921/500000)⟩, ⟨249, true, (16043/40000)⟩, ⟨235, true, (102041/250000)⟩, ⟨58, true, (35211/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨145, true, (60319/200000)⟩, ⟨349, true, (326019/1000000)⟩, ⟨129, true, (285033/1000000)⟩, ⟨128, true, (170603/500000)⟩, ⟨258, true, (173921/500000)⟩, ⟨249, true, (16043/40000)⟩, ⟨235, true, (102041/250000)⟩, ⟨58, true, (35211/100000)⟩, ⟨38, true, (303347/1000000)⟩, ⟨37, true, (86701/250000)⟩, ⟨168, true, (77603/500000)⟩, ⟨157, true, (23119/200000)⟩, ⟨47, true, (7621/62500)⟩, ⟨678, true, (100481/1000000)⟩, ⟨367, true, (40201/250000)⟩, ⟨279, true, (162977/1000000)⟩, ⟨246, true, (139163/1000000)⟩, ⟨256, true, (121693/1000000)⟩, ⟨179, true, (104151/1000000)⟩, ⟨178, true, (103273/1000000)⟩, ⟨46, true, (94503/1000000)⟩, ⟨137, true, (208493/1000000)⟩, ⟨14, true, (176767/1000000)⟩, ⟨59, true, (6847/62500)⟩, ⟨57, true, (26977/200000)⟩, ⟨148, true, (33413/250000)⟩, ⟨247, true, (72549/500000)⟩, ⟨48, true, (105467/1000000)⟩, ⟨358, true, (31589/250000)⟩, ⟨56, true, (494/3125)⟩, ⟨15, true, (54689/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (66151/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 73, 74, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 91, 93, 96, 97, 98, 99, 101, 102, 104, 105, 112, 113, 114, 116, 117, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [58, 57, 18], ⟨149, true, (290151/1000000)⟩⟩, ⟨.polynomial 41, [12, 55, 20], ⟨158, true, (77967/250000)⟩⟩, ⟨.polynomial 42, [57, 56, 15], ⟨568, true, (286481/1000000)⟩⟩, ⟨.polynomial 43, [12, 48], ⟨78, true, (38187/250000)⟩⟩, ⟨.polynomial 44, [10, 45], ⟨234, true, (136799/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨134, false, (139681/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [58, 22, 26, 90, 84, 8, 5], ⟨169, true, (145873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [58, 24, 36, 91, 90, 11], ⟨268, true, (96089/1000000)⟩⟩]
def state5 : List Endpoint := [⟨268, true, (96089/1000000)⟩, ⟨169, true, (145873/1000000)⟩, ⟨134, false, (139681/200000)⟩, ⟨234, true, (136799/1000000)⟩, ⟨78, true, (38187/250000)⟩, ⟨568, true, (286481/1000000)⟩, ⟨158, true, (77967/250000)⟩, ⟨149, true, (290151/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 0, 85, 92, 30, 81, 33], ⟨146, true, (201611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 78, 85, 93, 91, 15, 72], ⟨356, true, (46101/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 79, 86, 94, 34, 81, 63], ⟨567, true, (12489/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [58, 1, 40, 91, 19, 39], ⟨368, true, (71239/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 74, 91, 92, 39, 78, 37], ⟨468, true, (100753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [58, 1, 90, 93, 95, 20], ⟨56, true, (84979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [59, 2, 91, 94, 61, 42], ⟨356, false, (22609/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [60, 3, 92, 95, 45, 80, 13], ⟨156, true, (50341/250000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (50341/250000)⟩, ⟨356, false, (22609/40000)⟩, ⟨56, true, (84979/500000)⟩, ⟨468, true, (100753/1000000)⟩, ⟨368, true, (71239/500000)⟩, ⟨567, true, (12489/125000)⟩, ⟨356, true, (46101/125000)⟩, ⟨146, true, (201611/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [59, 76, 40, 28, 24, 82, 44], ⟨378, true, (25449/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 77, 88, 43, 19, 16, 73], ⟨179, true, (18277/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [56, 11, 87, 88, 13, 85, 19], ⟨346, true, (13903/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 30, 40, 83, 85, 78, 44], ⟨478, true, (97357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 9, 34, 84, 102, 6], ⟨57, true, (150639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 10, 35, 85, 86, 5], ⟨157, true, (58377/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 0, 80, 82, 42, 8, 101], ⟨67, true, (106953/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [55, 1, 81, 83, 95, 27, 26], ⟨278, true, (182027/1000000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (182027/1000000)⟩, ⟨67, true, (106953/1000000)⟩, ⟨157, true, (58377/500000)⟩, ⟨57, true, (150639/1000000)⟩, ⟨478, true, (97357/1000000)⟩, ⟨346, true, (13903/62500)⟩, ⟨179, true, (18277/125000)⟩, ⟨378, true, (25449/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨278, true, (182027/1000000)⟩, ⟨67, true, (106953/1000000)⟩, ⟨157, true, (58377/500000)⟩, ⟨57, true, (150639/1000000)⟩, ⟨478, true, (97357/1000000)⟩, ⟨346, true, (13903/62500)⟩, ⟨179, true, (18277/125000)⟩, ⟨378, true, (25449/200000)⟩, ⟨156, true, (50341/250000)⟩, ⟨356, false, (22609/40000)⟩, ⟨468, true, (100753/1000000)⟩, ⟨368, true, (71239/500000)⟩, ⟨567, true, (12489/125000)⟩, ⟨356, true, (46101/125000)⟩, ⟨146, true, (201611/1000000)⟩, ⟨169, true, (145873/1000000)⟩, ⟨134, false, (139681/200000)⟩, ⟨234, true, (136799/1000000)⟩, ⟨78, true, (38187/250000)⟩, ⟨568, true, (286481/1000000)⟩, ⟨349, true, (326019/1000000)⟩, ⟨249, true, (16043/40000)⟩, ⟨235, true, (102041/250000)⟩, ⟨168, true, (77603/500000)⟩, ⟨47, true, (7621/62500)⟩, ⟨279, true, (162977/1000000)⟩, ⟨256, true, (121693/1000000)⟩, ⟨46, true, (94503/1000000)⟩, ⟨59, true, (6847/62500)⟩, ⟨148, true, (33413/250000)⟩, ⟨15, true, (54689/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (66151/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 25, 29, 30, 34, 36, 39, 41, 44, 47, 49, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 108, 109] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [32, 2, 54, 56, 5, 13, 58], ⟨367, true, (170571/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 3, 55, 57, 11, 20, 24], ⟨678, true, (143259/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [33, 8, 55, 56, 70, 23], ⟨247, true, (83891/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [34, 9, 56, 57, 66, 23], ⟨347, true, (37189/250000)⟩⟩, ⟨.polynomial 46, [5, 16], ⟨35, true, (142743/200000)⟩⟩, ⟨.polynomial 47, [79, 32, 10], ⟨34, true, (409951/1000000)⟩⟩, ⟨.polynomial 48, [80, 7, 5], ⟨37, true, (92631/250000)⟩⟩, ⟨.polynomial 49, [81, 78, 18], ⟨38, true, (164239/500000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (164239/500000)⟩, ⟨37, true, (92631/250000)⟩, ⟨34, true, (409951/1000000)⟩, ⟨35, true, (142743/200000)⟩, ⟨347, true, (37189/250000)⟩, ⟨247, true, (83891/500000)⟩, ⟨678, true, (143259/1000000)⟩, ⟨367, true, (170571/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [32, 11, 64], ⟨45, true, (14623/40000)⟩⟩, ⟨.polynomial 51, [12, 27, 60], ⟨58, true, (396387/1000000)⟩⟩, ⟨.polynomial 52, [7, 35, 63], ⟨249, true, (423759/1000000)⟩⟩, ⟨.polynomial 53, [37, 77, 19], ⟨125, true, (416057/1000000)⟩⟩, ⟨.polynomial 54, [79, 12, 63], ⟨258, true, (368027/1000000)⟩⟩, ⟨.polynomial 55, [79, 78, 28], ⟨129, true, (331873/1000000)⟩⟩, ⟨.polynomial 56, [10, 71, 67], ⟨349, true, (83689/250000)⟩⟩, ⟨.polynomial 57, [71, 69, 17], ⟨145, true, (151377/500000)⟩⟩]
def state9 : List Endpoint := [⟨145, true, (151377/500000)⟩, ⟨349, true, (83689/250000)⟩, ⟨129, true, (331873/1000000)⟩, ⟨258, true, (368027/1000000)⟩, ⟨125, true, (416057/1000000)⟩, ⟨249, true, (423759/1000000)⟩, ⟨58, true, (396387/1000000)⟩, ⟨45, true, (14623/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 58, [70, 69, 22], ⟨149, true, (41527/125000)⟩⟩, ⟨.polynomial 59, [29, 68, 15], ⟨568, true, (336171/1000000)⟩⟩, ⟨.polynomial 60, [93, 8, 10, 48, 62], ⟨18, true, (8443/50000)⟩⟩, ⟨.polynomial 0, [14, 91, 94, 47, 61], ⟨15, true, (14647/125000)⟩⟩, ⟨.polynomial 1, [15, 91, 94, 10, 63], ⟨56, true, (36071/200000)⟩⟩, ⟨.polynomial 2, [16, 83, 13, 85, 66], ⟨358, true, (17099/125000)⟩⟩, ⟨.polynomial 3, [16, 77, 13, 84, 59], ⟨48, true, (68779/500000)⟩⟩, ⟨.polynomial 61, [40, 52, 91, 85, 39], ⟨248, true, (93003/1000000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (93003/1000000)⟩, ⟨48, true, (68779/500000)⟩, ⟨358, true, (17099/125000)⟩, ⟨56, true, (36071/200000)⟩, ⟨15, true, (14647/125000)⟩, ⟨18, true, (8443/50000)⟩, ⟨568, true, (336171/1000000)⟩, ⟨149, true, (41527/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [92, 77, 13, 78, 55], ⟨247, true, (85999/500000)⟩⟩, ⟨.polynomial 5, [88, 80, 87, 9, 62], ⟨148, true, (27573/200000)⟩⟩, ⟨.polynomial 6, [89, 79, 11, 80, 57], ⟨347, true, (7519/50000)⟩⟩, ⟨.polynomial 62, [22, 82, 18, 5, 68], ⟨345, true, (6753/50000)⟩⟩, ⟨.polynomial 8, [23, 80, 8, 87, 64], ⟨59, true, (28543/250000)⟩⟩, ⟨.polynomial 63, [24, 41, 8, 89, 38], ⟨57, true, (77917/500000)⟩⟩, ⟨.polynomial 9, [52, 82, 18, 89, 66], ⟨259, true, (88763/500000)⟩⟩, ⟨.polynomial 10, [106, 14, 103, 94, 64], ⟨14, true, (39657/200000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (39657/200000)⟩, ⟨259, true, (88763/500000)⟩, ⟨57, true, (77917/500000)⟩, ⟨59, true, (28543/250000)⟩, ⟨345, true, (6753/50000)⟩, ⟨347, true, (7519/50000)⟩, ⟨148, true, (27573/200000)⟩, ⟨247, true, (85999/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨14, true, (39657/200000)⟩, ⟨259, true, (88763/500000)⟩, ⟨57, true, (77917/500000)⟩, ⟨59, true, (28543/250000)⟩, ⟨345, true, (6753/50000)⟩, ⟨347, true, (7519/50000)⟩, ⟨148, true, (27573/200000)⟩, ⟨247, true, (85999/500000)⟩, ⟨248, true, (93003/1000000)⟩, ⟨48, true, (68779/500000)⟩, ⟨358, true, (17099/125000)⟩, ⟨56, true, (36071/200000)⟩, ⟨15, true, (14647/125000)⟩, ⟨18, true, (8443/50000)⟩, ⟨568, true, (336171/1000000)⟩, ⟨149, true, (41527/125000)⟩, ⟨349, true, (83689/250000)⟩, ⟨129, true, (331873/1000000)⟩, ⟨258, true, (368027/1000000)⟩, ⟨125, true, (416057/1000000)⟩, ⟨38, true, (164239/500000)⟩, ⟨37, true, (92631/250000)⟩, ⟨35, true, (142743/200000)⟩, ⟨478, true, (97357/1000000)⟩, ⟨378, true, (25449/200000)⟩, ⟨567, true, (12489/125000)⟩, ⟨356, true, (46101/125000)⟩, ⟨146, true, (201611/1000000)⟩, ⟨134, false, (139681/200000)⟩, ⟨235, true, (102041/250000)⟩, ⟨256, true, (121693/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 24, 25, 27, 36, 39, 44, 45, 46, 48, 54, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [69, 15, 17, 63, 39], ⟨139, true, (288743/1000000)⟩⟩, ⟨.polynomial 65, [31, 21, 15, 77, 19, 74, 45], ⟨268, true, (15193/125000)⟩⟩, ⟨.polynomial 15, [65, 72, 8, 75, 64, 74, 36], ⟨46, true, (95071/1000000)⟩⟩, ⟨.polynomial 66, [18, 76, 2, 0, 19, 75, 31], ⟨69, true, (128119/1000000)⟩⟩, ⟨.polynomial 16, [77, 22, 74, 33, 24, 34, 52], ⟨368, true, (162549/1000000)⟩⟩, ⟨.polynomial 17, [59, 23, 28, 24, 11, 71, 45], ⟨178, true, (12873/100000)⟩⟩, ⟨.polynomial 19, [28, 70, 65, 81, 9, 74, 48], ⟨256, true, (124429/1000000)⟩⟩, ⟨.polynomial 20, [70, 71, 22, 75, 23, 72, 40], ⟨246, true, (153851/1000000)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (153851/1000000)⟩, ⟨256, true, (124429/1000000)⟩, ⟨178, true, (12873/100000)⟩, ⟨368, true, (162549/1000000)⟩, ⟨69, true, (128119/1000000)⟩, ⟨46, true, (95071/1000000)⟩, ⟨268, true, (15193/125000)⟩, ⟨139, true, (288743/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [29, 14, 32, 8, 28, 62, 36], ⟨78, true, (153007/1000000)⟩⟩, ⟨.polynomial 21, [38, 63, 69, 76, 75, 72, 41], ⟨237, true, (245023/1000000)⟩⟩, ⟨.polynomial 23, [76, 25, 60, 77, 11, 64, 42], ⟨279, true, (11189/62500)⟩⟩, ⟨.polynomial 24, [37, 65, 36, 74, 71, 38, 43], ⟨367, true, (191167/1000000)⟩⟩, ⟨.polynomial 26, [34, 66, 24, 17, 86, 68, 48], ⟨47, true, (126707/1000000)⟩⟩, ⟨.polynomial 27, [80, 63, 28, 79, 30, 69, 51], ⟨157, true, (63583/500000)⟩⟩, ⟨.polynomial 28, [75, 84, 26, 9, 88, 28, 58], ⟨168, true, (180747/1000000)⟩⟩, ⟨.polynomial 31, [88, 85, 10], ⟨38, true, (348549/1000000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (348549/1000000)⟩, ⟨168, true, (180747/1000000)⟩, ⟨157, true, (63583/500000)⟩, ⟨47, true, (126707/1000000)⟩, ⟨367, true, (191167/1000000)⟩, ⟨279, true, (11189/62500)⟩, ⟨237, true, (245023/1000000)⟩, ⟨78, true, (153007/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [18, 7, 67], ⟨58, true, (401841/1000000)⟩⟩, ⟨.polynomial 33, [7, 83, 77], ⟨235, true, (431023/1000000)⟩⟩, ⟨.polynomial 34, [25, 7, 71], ⟨249, true, (222011/500000)⟩⟩, ⟨.polynomial 36, [84, 17, 4], ⟨128, true, (395291/1000000)⟩⟩, ⟨.polynomial 38, [25, 77, 73], ⟨349, true, (16819/50000)⟩⟩, ⟨.polynomial 39, [77, 75, 7], ⟨145, true, (156583/500000)⟩⟩, ⟨.polynomial 41, [8, 73, 16], ⟨158, true, (10903/31250)⟩⟩, ⟨.polynomial 44, [5, 63], ⟨234, true, (7223/50000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (7223/50000)⟩, ⟨158, true, (10903/31250)⟩, ⟨145, true, (156583/500000)⟩, ⟨349, true, (16819/50000)⟩, ⟨128, true, (395291/1000000)⟩, ⟨249, true, (222011/500000)⟩, ⟨235, true, (431023/1000000)⟩, ⟨58, true, (401841/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [2], ⟨134, false, (343417/500000)⟩⟩, ⟨.polynomial 68, [29], ⟨135, false, (43247/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [75, 18, 23, 101, 97, 43, 41], ⟨169, true, (31631/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 25, 97, 102, 27, 94, 33], ⟨146, true, (210797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 92, 24, 103, 50, 10, 87], ⟨356, true, (385309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 93, 25, 104, 31, 95, 79], ⟨567, true, (10337/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [74, 1, 41, 103, 74], ⟨56, false, (389389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [75, 2, 42, 104, 15, 41], ⟨368, true, (169437/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (169437/1000000)⟩, ⟨56, false, (389389/1000000)⟩, ⟨567, true, (10337/100000)⟩, ⟨356, true, (385309/1000000)⟩, ⟨146, true, (210797/1000000)⟩, ⟨169, true, (31631/200000)⟩, ⟨135, false, (43247/50000)⟩, ⟨134, false, (343417/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 3, 43, 105, 41, 94, 87], ⟨468, true, (56393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 1, 103, 106, 55, 16], ⟨56, true, (181241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [77, 2, 104, 107, 78, 44], ⟨356, false, (563529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [78, 3, 105, 108, 47, 96, 12], ⟨156, true, (53161/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [76, 92, 102, 43, 53, 51, 88], ⟨179, true, (39593/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 7, 25, 97, 59, 3], ⟨57, true, (160829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 8, 26, 98, 22, 79, 108], ⟨78, false, (482151/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 25, 93, 95, 36, 5, 111], ⟨67, true, (109117/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (109117/1000000)⟩, ⟨78, false, (482151/1000000)⟩, ⟨57, true, (160829/1000000)⟩, ⟨179, true, (39593/250000)⟩, ⟨156, true, (53161/250000)⟩, ⟨356, false, (563529/1000000)⟩, ⟨56, true, (181241/1000000)⟩, ⟨468, true, (56393/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (109117/1000000)⟩, ⟨78, false, (482151/1000000)⟩, ⟨57, true, (160829/1000000)⟩, ⟨179, true, (39593/250000)⟩, ⟨156, true, (53161/250000)⟩, ⟨356, false, (563529/1000000)⟩, ⟨468, true, (56393/500000)⟩, ⟨368, true, (169437/1000000)⟩, ⟨56, false, (389389/1000000)⟩, ⟨567, true, (10337/100000)⟩, ⟨146, true, (210797/1000000)⟩, ⟨169, true, (31631/200000)⟩, ⟨135, false, (43247/50000)⟩, ⟨134, false, (343417/500000)⟩, ⟨234, true, (7223/50000)⟩, ⟨145, true, (156583/500000)⟩, ⟨349, true, (16819/50000)⟩, ⟨128, true, (395291/1000000)⟩, ⟨249, true, (222011/500000)⟩, ⟨235, true, (431023/1000000)⟩, ⟨58, true, (401841/1000000)⟩, ⟨168, true, (180747/1000000)⟩, ⟨157, true, (63583/500000)⟩, ⟨47, true, (126707/1000000)⟩, ⟨367, true, (191167/1000000)⟩, ⟨279, true, (11189/62500)⟩, ⟨256, true, (124429/1000000)⟩, ⟨59, true, (28543/250000)⟩, ⟨345, true, (6753/50000)⟩, ⟨148, true, (27573/200000)⟩, ⟨248, true, (93003/1000000)⟩, ⟨48, true, (68779/500000)⟩, ⟨15, true, (14647/125000)⟩, ⟨18, true, (8443/50000)⟩, ⟨568, true, (336171/1000000)⟩, ⟨258, true, (368027/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 33, 43, 44, 46, 48, 49, 52, 53, 54, 58, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 22, 56, 58, 31, 20, 33], ⟨78, true, (189869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [38, 23, 57, 59, 31, 36, 18], ⟨278, true, (195173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 24, 58, 60, 8, 36, 23], ⟨678, true, (164347/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [39, 6, 58, 59, 72, 21], ⟨247, true, (175763/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [40, 7, 59, 60, 69, 20], ⟨347, true, (75341/500000)⟩⟩, ⟨.polynomial 46, [5, 14], ⟨35, true, (719337/1000000)⟩⟩, ⟨.polynomial 48, [81, 6, 30], ⟨37, true, (98321/250000)⟩⟩, ⟨.polynomial 49, [82, 79, 14], ⟨38, true, (355437/1000000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (355437/1000000)⟩, ⟨37, true, (98321/250000)⟩, ⟨35, true, (719337/1000000)⟩, ⟨347, true, (75341/500000)⟩, ⟨247, true, (175763/1000000)⟩, ⟨678, true, (164347/1000000)⟩, ⟨278, true, (195173/1000000)⟩, ⟨78, true, (189869/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [10, 7, 61], ⟨58, true, (221849/500000)⟩⟩, ⟨.polynomial 52, [5, 34, 64], ⟨249, true, (447787/1000000)⟩⟩, ⟨.polynomial 53, [36, 77, 14], ⟨125, true, (430073/1000000)⟩⟩, ⟨.polynomial 54, [79, 9, 64], ⟨258, true, (381173/1000000)⟩⟩, ⟨.polynomial 55, [79, 78, 23], ⟨129, true, (68831/200000)⟩⟩, ⟨.polynomial 56, [8, 72, 68], ⟨349, true, (168341/500000)⟩⟩, ⟨.polynomial 69, [76, 38, 23], ⟨356, true, (387537/1000000)⟩⟩, ⟨.polynomial 58, [71, 70, 18], ⟨149, true, (86093/250000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (86093/250000)⟩, ⟨356, true, (387537/1000000)⟩, ⟨349, true, (168341/500000)⟩, ⟨129, true, (68831/200000)⟩, ⟨258, true, (381173/1000000)⟩, ⟨125, true, (430073/1000000)⟩, ⟨249, true, (447787/1000000)⟩, ⟨58, true, (221849/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [25, 69, 13], ⟨568, true, (360717/1000000)⟩⟩, ⟨.polynomial 60, [93, 8, 9, 49, 65], ⟨18, true, (38133/200000)⟩⟩, ⟨.polynomial 0, [12, 91, 94, 45, 64], ⟨15, true, (59683/500000)⟩⟩, ⟨.polynomial 1, [13, 91, 94, 10, 66], ⟨56, true, (37791/200000)⟩⟩, ⟨.polynomial 2, [14, 84, 12, 48, 69], ⟨358, true, (143107/1000000)⟩⟩, ⟨.polynomial 61, [35, 50, 90, 85, 34], ⟨248, true, (96947/1000000)⟩⟩, ⟨.polynomial 4, [91, 77, 12, 78, 58], ⟨247, true, (176463/1000000)⟩⟩, ⟨.polynomial 5, [88, 80, 87, 38, 64], ⟨148, true, (2183/15625)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (2183/15625)⟩, ⟨247, true, (176463/1000000)⟩, ⟨248, true, (96947/1000000)⟩, ⟨358, true, (143107/1000000)⟩, ⟨56, true, (37791/200000)⟩, ⟨15, true, (59683/500000)⟩, ⟨18, true, (38133/200000)⟩, ⟨568, true, (360717/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [89, 79, 10, 80, 60], ⟨347, true, (75369/500000)⟩⟩, ⟨.polynomial 8, [19, 79, 6, 86, 37], ⟨59, true, (115847/1000000)⟩⟩, ⟨.polynomial 63, [20, 35, 6, 88, 31], ⟨57, true, (163133/1000000)⟩⟩, ⟨.polynomial 9, [46, 81, 16, 88, 39], ⟨259, true, (185071/1000000)⟩⟩, ⟨.polynomial 10, [104, 12, 101, 93, 66], ⟨14, true, (127/625)⟩⟩, ⟨.polynomial 64, [100, 13, 16, 94, 72], ⟨139, true, (37423/125000)⟩⟩, ⟨.polynomial 70, [105, 13, 102, 15, 38], ⟨368, true, (178709/1000000)⟩⟩, ⟨.polynomial 71, [23, 88, 22, 95, 71], ⟨48, true, (147993/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (147993/1000000)⟩, ⟨368, true, (178709/1000000)⟩, ⟨139, true, (37423/125000)⟩, ⟨14, true, (127/625)⟩, ⟨259, true, (185071/1000000)⟩, ⟨57, true, (163133/1000000)⟩, ⟨59, true, (115847/1000000)⟩, ⟨347, true, (75369/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨48, true, (147993/1000000)⟩, ⟨368, true, (178709/1000000)⟩, ⟨139, true, (37423/125000)⟩, ⟨14, true, (127/625)⟩, ⟨259, true, (185071/1000000)⟩, ⟨57, true, (163133/1000000)⟩, ⟨59, true, (115847/1000000)⟩, ⟨347, true, (75369/500000)⟩, ⟨148, true, (2183/15625)⟩, ⟨247, true, (176463/1000000)⟩, ⟨248, true, (96947/1000000)⟩, ⟨358, true, (143107/1000000)⟩, ⟨56, true, (37791/200000)⟩, ⟨15, true, (59683/500000)⟩, ⟨18, true, (38133/200000)⟩, ⟨568, true, (360717/1000000)⟩, ⟨149, true, (86093/250000)⟩, ⟨356, true, (387537/1000000)⟩, ⟨349, true, (168341/500000)⟩, ⟨129, true, (68831/200000)⟩, ⟨258, true, (381173/1000000)⟩, ⟨38, true, (355437/1000000)⟩, ⟨37, true, (98321/250000)⟩, ⟨35, true, (719337/1000000)⟩, ⟨78, true, (189869/1000000)⟩, ⟨78, false, (482151/1000000)⟩, ⟨567, true, (10337/100000)⟩, ⟨146, true, (210797/1000000)⟩, ⟨135, false, (43247/50000)⟩, ⟨134, false, (343417/500000)⟩, ⟨235, true, (431023/1000000)⟩, ⟨47, true, (126707/1000000)⟩, ⟨256, true, (124429/1000000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 31, 33, 41, 42, 44, 45, 51, 55, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [32, 21, 15, 75, 20, 72, 45], ⟨268, true, (26097/200000)⟩⟩, ⟨.polynomial 15, [63, 70, 9, 73, 62, 72, 37], ⟨46, true, (2383/25000)⟩⟩, ⟨.polynomial 66, [18, 74, 4, 0, 20, 73, 31], ⟨69, true, (66883/500000)⟩⟩, ⟨.polynomial 72, [57, 25, 14, 34, 64, 8, 28], ⟨345, true, (36233/250000)⟩⟩, ⟨.polynomial 19, [27, 67, 62, 78, 10, 71, 47], ⟨256, true, (125249/1000000)⟩⟩, ⟨.polynomial 21, [35, 58, 64, 71, 70, 67, 39], ⟨237, true, (249069/1000000)⟩⟩, ⟨.polynomial 23, [71, 22, 55, 72, 10, 59, 40], ⟨279, true, (182511/1000000)⟩⟩, ⟨.polynomial 24, [24, 60, 33, 69, 66, 34, 41], ⟨367, true, (19923/100000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (19923/100000)⟩, ⟨279, true, (182511/1000000)⟩, ⟨237, true, (249069/1000000)⟩, ⟨256, true, (125249/1000000)⟩, ⟨345, true, (36233/250000)⟩, ⟨69, true, (66883/500000)⟩, ⟨46, true, (2383/25000)⟩, ⟨268, true, (26097/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [31, 61, 21, 15, 81, 63, 36], ⟨47, true, (25629/200000)⟩⟩, ⟨.polynomial 27, [75, 58, 25, 74, 28, 64, 48], ⟨157, true, (129831/1000000)⟩⟩, ⟨.polynomial 28, [70, 79, 23, 11, 83, 25, 55], ⟨168, true, (191273/1000000)⟩⟩, ⟨.polynomial 31, [83, 80, 12], ⟨38, true, (364709/1000000)⟩⟩, ⟨.polynomial 32, [17, 36, 62], ⟨58, true, (223001/500000)⟩⟩, ⟨.polynomial 33, [7, 78, 72], ⟨235, true, (435069/1000000)⟩⟩, ⟨.polynomial 34, [23, 7, 66], ⟨249, true, (225987/500000)⟩⟩, ⟨.polynomial 36, [79, 14, 4], ⟨128, true, (207379/500000)⟩⟩]
def state22 : List Endpoint := [⟨128, true, (207379/500000)⟩, ⟨249, true, (225987/500000)⟩, ⟨235, true, (435069/1000000)⟩, ⟨58, true, (223001/500000)⟩, ⟨38, true, (364709/1000000)⟩, ⟨168, true, (191273/1000000)⟩, ⟨157, true, (129831/1000000)⟩, ⟨47, true, (25629/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 38, [23, 72, 68], ⟨349, true, (168369/500000)⟩⟩, ⟨.polynomial 73, [76, 9, 43], ⟨356, true, (989/2500)⟩⟩, ⟨.polynomial 39, [73, 71, 8], ⟨145, true, (315831/1000000)⟩⟩, ⟨.polynomial 44, [5, 60], ⟨234, true, (18227/125000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (684169/1000000)⟩⟩, ⟨.polynomial 68, [17], ⟨135, false, (213767/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [70, 17, 34, 96, 92, 41, 73], ⟨169, true, (80889/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [70, 86, 20, 97, 28, 88, 72], ⟨567, true, (52287/500000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (52287/500000)⟩, ⟨169, true, (80889/500000)⟩, ⟨135, false, (213767/250000)⟩, ⟨134, false, (684169/1000000)⟩, ⟨234, true, (18227/125000)⟩, ⟨145, true, (315831/1000000)⟩, ⟨356, true, (989/2500)⟩, ⟨349, true, (168369/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [69, 6, 36, 96, 69], ⟨56, false, (189549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [70, 7, 37, 97, 13, 36], ⟨368, true, (36323/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 8, 38, 98, 26, 87, 80], ⟨468, true, (14759/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [71, 1, 96, 99, 50, 14], ⟨56, true, (189329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [72, 2, 97, 100, 73, 39], ⟨356, false, (562503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [73, 3, 98, 101, 32, 91, 37], ⟨146, true, (214247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [71, 85, 95, 39, 49, 46, 81], ⟨179, true, (80857/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 7, 23, 90, 54, 3], ⟨57, true, (20629/125000)⟩⟩]
def state24 : List Endpoint := [⟨57, true, (20629/125000)⟩, ⟨179, true, (80857/500000)⟩, ⟨146, true, (214247/1000000)⟩, ⟨356, false, (562503/1000000)⟩, ⟨56, true, (189329/1000000)⟩, ⟨468, true, (14759/125000)⟩, ⟨368, true, (36323/200000)⟩, ⟨56, false, (189549/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 8, 24, 91, 20, 74, 101], ⟨78, false, (59483/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 23, 86, 88, 31, 5, 104], ⟨67, true, (110621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 24, 87, 89, 34, 21, 48], ⟨78, true, (41657/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [69, 25, 88, 90, 45, 55, 19], ⟨278, true, (50873/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 26, 89, 91, 9, 51, 25], ⟨678, true, (173969/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [70, 6, 89, 90, 103, 22], ⟨247, true, (177241/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [71, 7, 90, 91, 100, 21], ⟨347, true, (37687/250000)⟩⟩, ⟨.polynomial 46, [5, 15], ⟨35, true, (144409/200000)⟩⟩]
def state25 : List Endpoint := [⟨35, true, (144409/200000)⟩, ⟨347, true, (37687/250000)⟩, ⟨247, true, (177241/1000000)⟩, ⟨678, true, (173969/1000000)⟩, ⟨278, true, (50873/250000)⟩, ⟨78, true, (41657/200000)⟩, ⟨67, true, (110621/1000000)⟩, ⟨78, false, (59483/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨35, true, (144409/200000)⟩, ⟨347, true, (37687/250000)⟩, ⟨247, true, (177241/1000000)⟩, ⟨678, true, (173969/1000000)⟩, ⟨278, true, (50873/250000)⟩, ⟨78, true, (41657/200000)⟩, ⟨67, true, (110621/1000000)⟩, ⟨78, false, (59483/125000)⟩, ⟨57, true, (20629/125000)⟩, ⟨179, true, (80857/500000)⟩, ⟨146, true, (214247/1000000)⟩, ⟨356, false, (562503/1000000)⟩, ⟨56, true, (189329/1000000)⟩, ⟨368, true, (36323/200000)⟩, ⟨56, false, (189549/500000)⟩, ⟨567, true, (52287/500000)⟩, ⟨169, true, (80889/500000)⟩, ⟨135, false, (213767/250000)⟩, ⟨134, false, (684169/1000000)⟩, ⟨234, true, (18227/125000)⟩, ⟨145, true, (315831/1000000)⟩, ⟨235, true, (435069/1000000)⟩, ⟨47, true, (25629/200000)⟩, ⟨367, true, (19923/100000)⟩, ⟨279, true, (182511/1000000)⟩, ⟨256, true, (125249/1000000)⟩, ⟨345, true, (36233/250000)⟩, ⟨59, true, (115847/1000000)⟩, ⟨148, true, (2183/15625)⟩, ⟨15, true, (59683/500000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 26, 31, 32, 33, 35, 36, 46, 48, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [71, 12, 25], ⟨25, true, (203789/500000)⟩⟩, ⟨.polynomial 48, [70, 7, 24], ⟨37, true, (402851/1000000)⟩⟩, ⟨.polynomial 49, [71, 68, 15], ⟨38, true, (73523/200000)⟩⟩, ⟨.polynomial 51, [11, 8, 50], ⟨58, true, (466317/1000000)⟩⟩, ⟨.polynomial 52, [6, 28, 53], ⟨249, true, (28297/62500)⟩⟩, ⟨.polynomial 54, [67, 9, 52], ⟨258, true, (97373/250000)⟩⟩, ⟨.polynomial 55, [67, 66, 22], ⟨129, true, (173889/500000)⟩⟩, ⟨.polynomial 56, [8, 60, 56], ⟨349, true, (84187/250000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (84187/250000)⟩, ⟨129, true, (173889/500000)⟩, ⟨258, true, (97373/250000)⟩, ⟨249, true, (28297/62500)⟩, ⟨58, true, (466317/1000000)⟩, ⟨38, true, (73523/200000)⟩, ⟨37, true, (402851/1000000)⟩, ⟨25, true, (203789/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [64, 31, 23], ⟨356, true, (99201/250000)⟩⟩, ⟨.polynomial 58, [59, 58, 18], ⟨149, true, (173857/500000)⟩⟩, ⟨.polynomial 59, [25, 57, 13], ⟨568, true, (371543/1000000)⟩⟩, ⟨.polynomial 60, [81, 7, 8, 40, 53], ⟨18, true, (200511/1000000)⟩⟩, ⟨.polynomial 0, [12, 79, 82, 39, 52], ⟨15, true, (30059/250000)⟩⟩, ⟨.polynomial 1, [13, 79, 82, 9, 54], ⟨56, true, (193069/1000000)⟩⟩, ⟨.polynomial 2, [14, 72, 11, 40, 57], ⟨358, true, (149989/1000000)⟩⟩, ⟨.polynomial 61, [34, 43, 78, 73, 33], ⟨248, true, (97991/1000000)⟩⟩]
def state27 : List Endpoint := [⟨248, true, (97991/1000000)⟩, ⟨358, true, (149989/1000000)⟩, ⟨56, true, (193069/1000000)⟩, ⟨15, true, (30059/250000)⟩, ⟨18, true, (200511/1000000)⟩, ⟨568, true, (371543/1000000)⟩, ⟨149, true, (173857/500000)⟩, ⟨356, true, (99201/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [79, 65, 11, 66, 46], ⟨247, true, (35477/200000)⟩⟩, ⟨.polynomial 5, [76, 68, 75, 37, 52], ⟨148, true, (17523/125000)⟩⟩, ⟨.polynomial 6, [77, 67, 10, 68, 48], ⟨347, true, (603/4000)⟩⟩, ⟨.polynomial 75, [18, 74, 46, 40, 61], ⟨259, true, (189139/1000000)⟩⟩, ⟨.polynomial 8, [20, 68, 7, 75, 37], ⟨59, true, (117763/1000000)⟩⟩, ⟨.polynomial 63, [21, 36, 7, 77, 32], ⟨57, true, (83077/500000)⟩⟩, ⟨.polynomial 10, [92, 12, 89, 81, 54], ⟨14, true, (25569/125000)⟩⟩, ⟨.polynomial 64, [88, 13, 16, 82, 60], ⟨139, true, (60489/200000)⟩⟩]
def state28 : List Endpoint := [⟨139, true, (60489/200000)⟩, ⟨14, true, (25569/125000)⟩, ⟨57, true, (83077/500000)⟩, ⟨59, true, (117763/1000000)⟩, ⟨259, true, (189139/1000000)⟩, ⟨347, true, (603/4000)⟩, ⟨148, true, (17523/125000)⟩, ⟨247, true, (35477/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 70, [93, 13, 90, 15, 38], ⟨368, true, (18849/100000)⟩⟩, ⟨.polynomial 71, [22, 76, 21, 83, 59], ⟨48, true, (154437/1000000)⟩⟩, ⟨.polynomial 65, [51, 23, 15, 98, 20, 95, 68], ⟨268, true, (134631/1000000)⟩⟩, ⟨.polynomial 15, [86, 93, 9, 96, 85, 95, 60], ⟨46, true, (11923/125000)⟩⟩, ⟨.polynomial 66, [18, 97, 4, 0, 20, 96, 46], ⟨69, true, (27041/200000)⟩⟩, ⟨.polynomial 72, [80, 27, 14, 51, 87, 7, 36], ⟨345, true, (151593/1000000)⟩⟩, ⟨.polynomial 19, [30, 90, 85, 101, 9, 94, 70], ⟨256, true, (125769/1000000)⟩⟩, ⟨.polynomial 21, [52, 81, 87, 94, 93, 90, 62], ⟨237, true, (49957/200000)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (49957/200000)⟩, ⟨256, true, (125769/1000000)⟩, ⟨345, true, (151593/1000000)⟩, ⟨69, true, (27041/200000)⟩, ⟨46, true, (11923/125000)⟩, ⟨268, true, (134631/1000000)⟩, ⟨48, true, (154437/1000000)⟩, ⟨368, true, (18849/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨237, true, (49957/200000)⟩, ⟨256, true, (125769/1000000)⟩, ⟨345, true, (151593/1000000)⟩, ⟨69, true, (27041/200000)⟩, ⟨46, true, (11923/125000)⟩, ⟨268, true, (134631/1000000)⟩, ⟨48, true, (154437/1000000)⟩, ⟨368, true, (18849/100000)⟩, ⟨14, true, (25569/125000)⟩, ⟨57, true, (83077/500000)⟩, ⟨59, true, (117763/1000000)⟩, ⟨259, true, (189139/1000000)⟩, ⟨347, true, (603/4000)⟩, ⟨148, true, (17523/125000)⟩, ⟨247, true, (35477/200000)⟩, ⟨248, true, (97991/1000000)⟩, ⟨358, true, (149989/1000000)⟩, ⟨56, true, (193069/1000000)⟩, ⟨15, true, (30059/250000)⟩, ⟨18, true, (200511/1000000)⟩, ⟨568, true, (371543/1000000)⟩, ⟨149, true, (173857/500000)⟩, ⟨356, true, (99201/250000)⟩, ⟨129, true, (173889/500000)⟩, ⟨258, true, (97373/250000)⟩, ⟨35, true, (144409/200000)⟩, ⟨78, true, (41657/200000)⟩, ⟨146, true, (214247/1000000)⟩, ⟨567, true, (52287/500000)⟩, ⟨135, false, (213767/250000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 32, 37, 42, 47, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [62, 21, 46, 63, 11, 50, 31], ⟨279, true, (91911/500000)⟩⟩, ⟨.polynomial 24, [23, 51, 29, 60, 57, 28, 32], ⟨367, true, (202567/1000000)⟩⟩, ⟨.polynomial 26, [27, 52, 20, 14, 72, 54, 31], ⟨47, true, (65037/500000)⟩⟩, ⟨.polynomial 27, [66, 49, 24, 65, 26, 55, 39], ⟨157, true, (130591/1000000)⟩⟩, ⟨.polynomial 28, [61, 70, 22, 11, 74, 24, 46], ⟨168, true, (196289/1000000)⟩⟩, ⟨.polynomial 31, [74, 71, 12], ⟨38, true, (37449/100000)⟩⟩, ⟨.polynomial 32, [15, 32, 53], ⟨58, true, (467439/1000000)⟩⟩, ⟨.polynomial 33, [7, 69, 63], ⟨235, true, (87157/200000)⟩⟩]
def state30 : List Endpoint := [⟨235, true, (87157/200000)⟩, ⟨58, true, (467439/1000000)⟩, ⟨38, true, (37449/100000)⟩, ⟨168, true, (196289/1000000)⟩, ⟨157, true, (130591/1000000)⟩, ⟨47, true, (65037/500000)⟩, ⟨367, true, (202567/1000000)⟩, ⟨279, true, (91911/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 34, [22, 7, 57], ⟨249, true, (454207/1000000)⟩⟩, ⟨.polynomial 36, [70, 14, 4], ⟨128, true, (5299/12500)⟩⟩, ⟨.polynomial 38, [22, 63, 59], ⟨349, true, (1347/4000)⟩⟩, ⟨.polynomial 73, [67, 9, 39], ⟨356, true, (400141/1000000)⟩⟩, ⟨.polynomial 39, [64, 62, 8], ⟨145, true, (316591/1000000)⟩⟩, ⟨.polynomial 44, [5, 51], ⟨234, true, (18257/125000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (683409/1000000)⟩⟩, ⟨.polynomial 68, [17], ⟨135, false, (848407/1000000)⟩⟩]
def state31 : List Endpoint := [⟨135, false, (848407/1000000)⟩, ⟨134, false, (683409/1000000)⟩, ⟨234, true, (18257/125000)⟩, ⟨145, true, (316591/1000000)⟩, ⟨356, true, (400141/1000000)⟩, ⟨349, true, (1347/4000)⟩, ⟨128, true, (5299/12500)⟩, ⟨249, true, (454207/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [61, 17, 33, 87, 83, 39, 64], ⟨169, true, (164289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 77, 20, 88, 26, 79, 63], ⟨567, true, (105073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [60, 6, 35, 87, 60], ⟨56, false, (374557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [61, 7, 36, 88, 13, 35], ⟨368, true, (47193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 8, 37, 89, 26, 78, 71], ⟨468, true, (121331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [62, 1, 87, 90, 46, 14], ⟨56, true, (48313/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [63, 2, 88, 91, 64, 38], ⟨356, false, (112277/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 3, 89, 92, 31, 82, 36], ⟨146, true, (215727/1000000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (215727/1000000)⟩, ⟨356, false, (112277/200000)⟩, ⟨56, true, (48313/250000)⟩, ⟨468, true, (121331/1000000)⟩, ⟨368, true, (47193/250000)⟩, ⟨56, false, (374557/1000000)⟩, ⟨567, true, (105073/1000000)⟩, ⟨169, true, (164289/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [62, 76, 86, 38, 47, 45, 72], ⟨179, true, (81333/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 7, 23, 81, 50, 3], ⟨57, true, (167157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 8, 24, 82, 20, 65, 92], ⟨78, false, (18887/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 23, 77, 79, 31, 5, 95], ⟨67, true, (55667/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 24, 78, 80, 34, 21, 47], ⟨78, true, (3406/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [60, 25, 79, 81, 44, 53, 19], ⟨278, true, (207261/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 26, 80, 82, 9, 50, 25], ⟨678, true, (89439/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [61, 6, 80, 81, 94, 22], ⟨247, true, (22207/125000)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (22207/125000)⟩, ⟨678, true, (89439/500000)⟩, ⟨278, true, (207261/1000000)⟩, ⟨78, true, (3406/15625)⟩, ⟨67, true, (55667/500000)⟩, ⟨78, false, (18887/40000)⟩, ⟨57, true, (167157/1000000)⟩, ⟨179, true, (81333/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨247, true, (22207/125000)⟩, ⟨678, true, (89439/500000)⟩, ⟨278, true, (207261/1000000)⟩, ⟨78, true, (3406/15625)⟩, ⟨67, true, (55667/500000)⟩, ⟨78, false, (18887/40000)⟩, ⟨57, true, (167157/1000000)⟩, ⟨179, true, (81333/500000)⟩, ⟨146, true, (215727/1000000)⟩, ⟨356, false, (112277/200000)⟩, ⟨56, true, (48313/250000)⟩, ⟨368, true, (47193/250000)⟩, ⟨56, false, (374557/1000000)⟩, ⟨567, true, (105073/1000000)⟩, ⟨169, true, (164289/1000000)⟩, ⟨135, false, (848407/1000000)⟩, ⟨134, false, (683409/1000000)⟩, ⟨234, true, (18257/125000)⟩, ⟨145, true, (316591/1000000)⟩, ⟨349, true, (1347/4000)⟩, ⟨235, true, (87157/200000)⟩, ⟨47, true, (65037/500000)⟩, ⟨367, true, (202567/1000000)⟩, ⟨279, true, (91911/500000)⟩, ⟨256, true, (125769/1000000)⟩, ⟨345, true, (151593/1000000)⟩, ⟨59, true, (117763/1000000)⟩, ⟨347, true, (603/4000)⟩, ⟨148, true, (17523/125000)⟩, ⟨15, true, (30059/250000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 29, 30, 31, 33, 34, 42, 44, 45, 50, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [4, 13], ⟨35, true, (723257/1000000)⟩⟩, ⟨.polynomial 74, [71, 11, 25], ⟨25, true, (412021/1000000)⟩⟩, ⟨.polynomial 48, [70, 6, 24], ⟨37, true, (406901/1000000)⟩⟩, ⟨.polynomial 49, [71, 68, 14], ⟨38, true, (93693/250000)⟩⟩, ⟨.polynomial 51, [10, 7, 51], ⟨58, true, (478141/1000000)⟩⟩, ⟨.polynomial 52, [5, 28, 54], ⟨249, true, (227239/500000)⟩⟩, ⟨.polynomial 54, [67, 8, 53], ⟨258, true, (393261/1000000)⟩⟩, ⟨.polynomial 55, [67, 66, 21], ⟨129, true, (350289/1000000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (350289/1000000)⟩, ⟨258, true, (393261/1000000)⟩, ⟨249, true, (227239/500000)⟩, ⟨58, true, (478141/1000000)⟩, ⟨38, true, (93693/250000)⟩, ⟨37, true, (406901/1000000)⟩, ⟨25, true, (412021/1000000)⟩, ⟨35, true, (723257/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 69, [63, 30, 21], ⟨356, true, (1252/3125)⟩⟩, ⟨.polynomial 58, [59, 58, 16], ⟨149, true, (174333/500000)⟩⟩, ⟨.polynomial 59, [23, 57, 11], ⟨568, true, (376951/1000000)⟩⟩, ⟨.polynomial 60, [80, 6, 7, 40, 53], ⟨18, true, (205673/1000000)⟩⟩, ⟨.polynomial 0, [11, 78, 81, 38, 52], ⟨15, true, (60509/500000)⟩⟩, ⟨.polynomial 1, [12, 78, 81, 8, 54], ⟨56, true, (195187/1000000)⟩⟩, ⟨.polynomial 2, [13, 71, 10, 39, 57], ⟨358, true, (15453/100000)⟩⟩, ⟨.polynomial 61, [32, 43, 77, 72, 31], ⟨248, true, (393/4000)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (393/4000)⟩, ⟨358, true, (15453/100000)⟩, ⟨56, true, (195187/1000000)⟩, ⟨15, true, (60509/500000)⟩, ⟨18, true, (205673/1000000)⟩, ⟨568, true, (376951/1000000)⟩, ⟨149, true, (174333/500000)⟩, ⟨356, true, (1252/3125)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [78, 65, 10, 66, 46], ⟨247, true, (88853/500000)⟩⟩, ⟨.polynomial 5, [75, 68, 74, 35, 52], ⟨148, true, (140319/1000000)⟩⟩, ⟨.polynomial 75, [16, 72, 44, 38, 60], ⟨259, true, (1533/8000)⟩⟩, ⟨.polynomial 8, [18, 67, 6, 73, 34], ⟨59, true, (59539/500000)⟩⟩, ⟨.polynomial 63, [19, 33, 6, 75, 29], ⟨57, true, (33541/200000)⟩⟩, ⟨.polynomial 10, [90, 11, 87, 79, 53], ⟨14, true, (204937/1000000)⟩⟩, ⟨.polynomial 64, [86, 12, 14, 80, 59], ⟨139, true, (152063/500000)⟩⟩, ⟨.polynomial 70, [91, 12, 88, 14, 35], ⟨368, true, (19307/100000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (19307/100000)⟩, ⟨139, true, (152063/500000)⟩, ⟨14, true, (204937/1000000)⟩, ⟨57, true, (33541/200000)⟩, ⟨59, true, (59539/500000)⟩, ⟨259, true, (1533/8000)⟩, ⟨148, true, (140319/1000000)⟩, ⟨247, true, (88853/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 71, [20, 75, 19, 81, 58], ⟨48, true, (2468/15625)⟩⟩, ⟨.polynomial 65, [49, 21, 14, 96, 18, 93, 67], ⟨268, true, (17109/125000)⟩⟩, ⟨.polynomial 15, [84, 91, 8, 94, 83, 93, 59], ⟨46, true, (47701/500000)⟩⟩, ⟨.polynomial 66, [17, 95, 4, 0, 46, 94, 43], ⟨69, true, (8483/62500)⟩⟩, ⟨.polynomial 72, [79, 25, 13, 49, 85, 7, 33], ⟨345, true, (4867/31250)⟩⟩, ⟨.polynomial 19, [28, 88, 83, 99, 9, 92, 69], ⟨256, true, (126053/1000000)⟩⟩, ⟨.polynomial 21, [50, 80, 85, 92, 91, 88, 61], ⟨237, true, (249911/1000000)⟩⟩, ⟨.polynomial 23, [92, 21, 77, 93, 12, 81, 62], ⟨279, true, (184431/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (184431/1000000)⟩, ⟨237, true, (249911/1000000)⟩, ⟨256, true, (126053/1000000)⟩, ⟨345, true, (4867/31250)⟩, ⟨69, true, (8483/62500)⟩, ⟨46, true, (47701/500000)⟩, ⟨268, true, (17109/125000)⟩, ⟨48, true, (2468/15625)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [23, 82, 45, 90, 87, 40, 63], ⟨367, true, (203959/1000000)⟩⟩, ⟨.polynomial 26, [32, 83, 20, 60, 102, 85, 48], ⟨47, true, (131367/1000000)⟩⟩, ⟨.polynomial 27, [96, 80, 24, 95, 26, 86, 70], ⟨157, true, (16371/125000)⟩⟩, ⟨.polynomial 28, [91, 100, 22, 11, 104, 24, 77], ⟨168, true, (49709/250000)⟩⟩, ⟨.polynomial 31, [104, 101, 12], ⟨38, true, (37907/100000)⟩⟩, ⟨.polynomial 32, [16, 40, 84], ⟨58, true, (478689/1000000)⟩⟩, ⟨.polynomial 33, [7, 99, 93], ⟨235, true, (435911/1000000)⟩⟩, ⟨.polynomial 34, [22, 7, 88], ⟨249, true, (455137/1000000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (455137/1000000)⟩, ⟨235, true, (435911/1000000)⟩, ⟨58, true, (478689/1000000)⟩, ⟨38, true, (37907/100000)⟩, ⟨168, true, (49709/250000)⟩, ⟨157, true, (16371/125000)⟩, ⟨47, true, (131367/1000000)⟩, ⟨367, true, (203959/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨249, true, (455137/1000000)⟩, ⟨235, true, (435911/1000000)⟩, ⟨58, true, (478689/1000000)⟩, ⟨38, true, (37907/100000)⟩, ⟨168, true, (49709/250000)⟩, ⟨157, true, (16371/125000)⟩, ⟨47, true, (131367/1000000)⟩, ⟨367, true, (203959/1000000)⟩, ⟨279, true, (184431/1000000)⟩, ⟨256, true, (126053/1000000)⟩, ⟨345, true, (4867/31250)⟩, ⟨69, true, (8483/62500)⟩, ⟨46, true, (47701/500000)⟩, ⟨268, true, (17109/125000)⟩, ⟨48, true, (2468/15625)⟩, ⟨368, true, (19307/100000)⟩, ⟨14, true, (204937/1000000)⟩, ⟨57, true, (33541/200000)⟩, ⟨59, true, (59539/500000)⟩, ⟨148, true, (140319/1000000)⟩, ⟨247, true, (88853/500000)⟩, ⟨248, true, (393/4000)⟩, ⟨358, true, (15453/100000)⟩, ⟨56, true, (195187/1000000)⟩, ⟨15, true, (60509/500000)⟩, ⟨18, true, (205673/1000000)⟩, ⟨568, true, (376951/1000000)⟩, ⟨149, true, (174333/500000)⟩, ⟨129, true, (350289/1000000)⟩, ⟨258, true, (393261/1000000)⟩, ⟨35, true, (723257/1000000)⟩, ⟨567, true, (105073/1000000)⟩, ⟨349, true, (1347/4000)⟩, ⟨347, true, (603/4000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 39, 53, 59, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [64, 13, 4], ⟨128, true, (107177/250000)⟩⟩, ⟨.polynomial 73, [60, 8, 32], ⟨356, true, (25127/62500)⟩⟩, ⟨.polynomial 39, [58, 56, 7], ⟨145, true, (39621/125000)⟩⟩, ⟨.polynomial 44, [4, 45], ⟨234, true, (73049/500000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (85379/125000)⟩⟩, ⟨.polynomial 68, [15], ⟨135, false, (26383/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 15, 29, 80, 76, 34, 58], ⟨169, true, (165781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 70, 18, 81, 24, 72, 57], ⟨567, true, (105329/1000000)⟩⟩]
def state39 : List Endpoint := [⟨567, true, (105329/1000000)⟩, ⟨169, true, (165781/1000000)⟩, ⟨135, false, (26383/31250)⟩, ⟨134, false, (85379/125000)⟩, ⟨234, true, (73049/500000)⟩, ⟨145, true, (39621/125000)⟩, ⟨356, true, (25127/62500)⟩, ⟨128, true, (107177/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [54, 6, 31, 80, 54], ⟨56, false, (186333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 7, 32, 81, 23, 70, 64], ⟨468, true, (61547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [55, 25, 79, 82, 40, 12], ⟨56, true, (48819/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [56, 26, 80, 83, 57, 33], ⟨356, false, (560647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 27, 81, 84, 28, 74, 31], ⟨146, true, (216407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [55, 69, 78, 33, 41, 40, 65], ⟨179, true, (8157/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 6, 21, 73, 44, 3], ⟨57, true, (16827/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 7, 22, 74, 18, 58, 84], ⟨78, false, (470237/1000000)⟩⟩]
def state40 : List Endpoint := [⟨78, false, (470237/1000000)⟩, ⟨57, true, (16827/100000)⟩, ⟨179, true, (8157/50000)⟩, ⟨146, true, (216407/1000000)⟩, ⟨356, false, (560647/1000000)⟩, ⟨56, true, (48819/250000)⟩, ⟨468, true, (61547/500000)⟩, ⟨56, false, (186333/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 21, 70, 72, 28, 5, 87], ⟨67, true, (111699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 22, 71, 73, 31, 19, 42], ⟨78, true, (5579/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [53, 23, 72, 74, 39, 47, 17], ⟨278, true, (104471/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 24, 73, 75, 9, 45, 23], ⟨678, true, (7257/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [54, 6, 73, 74, 86, 20], ⟨247, true, (44457/250000)⟩⟩, ⟨.polynomial 46, [4, 13], ⟨35, true, (361939/500000)⟩⟩, ⟨.polynomial 74, [96, 11, 31], ⟨25, true, (414329/1000000)⟩⟩, ⟨.polynomial 48, [95, 6, 30], ⟨37, true, (204329/500000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (204329/500000)⟩, ⟨25, true, (414329/1000000)⟩, ⟨35, true, (361939/500000)⟩, ⟨247, true, (44457/250000)⟩, ⟨678, true, (7257/40000)⟩, ⟨278, true, (104471/500000)⟩, ⟨78, true, (5579/25000)⟩, ⟨67, true, (111699/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [9, 6, 75], ⟨58, true, (48443/100000)⟩⟩, ⟨.polynomial 52, [4, 33, 78], ⟨249, true, (455259/1000000)⟩⟩, ⟨.polynomial 54, [91, 7, 77], ⟨258, true, (197471/500000)⟩⟩, ⟨.polynomial 55, [91, 90, 20], ⟨129, true, (351781/1000000)⟩⟩, ⟨.polynomial 69, [87, 35, 20], ⟨356, true, (25143/62500)⟩⟩, ⟨.polynomial 58, [83, 82, 15], ⟨149, true, (17457/50000)⟩⟩, ⟨.polynomial 59, [22, 81, 10], ⟨568, true, (189877/500000)⟩⟩, ⟨.polynomial 60, [104, 6, 34, 55, 77], ⟨18, true, (26079/125000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (26079/125000)⟩, ⟨568, true, (189877/500000)⟩, ⟨149, true, (17457/50000)⟩, ⟨356, true, (25143/62500)⟩, ⟨129, true, (351781/1000000)⟩, ⟨258, true, (197471/500000)⟩, ⟨249, true, (455259/1000000)⟩, ⟨58, true, (48443/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨18, true, (26079/125000)⟩, ⟨568, true, (189877/500000)⟩, ⟨149, true, (17457/50000)⟩, ⟨356, true, (25143/62500)⟩, ⟨129, true, (351781/1000000)⟩, ⟨258, true, (197471/500000)⟩, ⟨249, true, (455259/1000000)⟩, ⟨58, true, (48443/100000)⟩, ⟨37, true, (204329/500000)⟩, ⟨25, true, (414329/1000000)⟩, ⟨35, true, (361939/500000)⟩, ⟨78, true, (5579/25000)⟩, ⟨78, false, (470237/1000000)⟩, ⟨146, true, (216407/1000000)⟩, ⟨356, false, (560647/1000000)⟩, ⟨56, false, (186333/500000)⟩, ⟨567, true, (105329/1000000)⟩, ⟨135, false, (26383/31250)⟩, ⟨134, false, (85379/125000)⟩, ⟨234, true, (73049/500000)⟩, ⟨145, true, (39621/125000)⟩, ⟨235, true, (435911/1000000)⟩, ⟨38, true, (37907/100000)⟩, ⟨47, true, (131367/1000000)⟩, ⟨256, true, (126053/1000000)⟩, ⟨345, true, (4867/31250)⟩, ⟨59, true, (59539/500000)⟩, ⟨148, true, (140319/1000000)⟩, ⟨349, true, (1347/4000)⟩, ⟨347, true, (603/4000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 19, 20, 23, 24, 26, 27, 28, 29, 33, 35, 38, 41, 42, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [10, 66, 69, 26, 40], ⟨15, true, (121531/1000000)⟩⟩, ⟨.polynomial 1, [11, 66, 69, 8, 42], ⟨56, true, (19631/100000)⟩⟩, ⟨.polynomial 2, [12, 59, 24, 27, 45], ⟨358, true, (157373/1000000)⟩⟩, ⟨.polynomial 61, [22, 30, 65, 60, 21], ⟨248, true, (49171/500000)⟩⟩, ⟨.polynomial 4, [66, 53, 10, 54, 34], ⟨247, true, (177851/1000000)⟩⟩, ⟨.polynomial 5, [63, 56, 62, 25, 40], ⟨148, true, (70193/500000)⟩⟩, ⟨.polynomial 75, [15, 60, 32, 27, 48], ⟨259, true, (38609/200000)⟩⟩, ⟨.polynomial 8, [17, 55, 6, 61, 24], ⟨59, true, (119901/1000000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (119901/1000000)⟩, ⟨259, true, (38609/200000)⟩, ⟨148, true, (70193/500000)⟩, ⟨247, true, (177851/1000000)⟩, ⟨248, true, (49171/500000)⟩, ⟨358, true, (157373/1000000)⟩, ⟨56, true, (19631/100000)⟩, ⟨15, true, (121531/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 63, [18, 24, 6, 63, 22], ⟨57, true, (168559/1000000)⟩⟩, ⟨.polynomial 10, [78, 11, 75, 67, 41], ⟨14, true, (25641/125000)⟩⟩, ⟨.polynomial 64, [74, 12, 14, 68, 47], ⟨139, true, (38137/125000)⟩⟩, ⟨.polynomial 70, [79, 12, 76, 14, 26], ⟨368, true, (195161/1000000)⟩⟩, ⟨.polynomial 71, [34, 63, 19, 69, 46], ⟨48, true, (159913/1000000)⟩⟩, ⟨.polynomial 65, [37, 35, 14, 84, 18, 81, 55], ⟨268, true, (1381/10000)⟩⟩, ⟨.polynomial 15, [72, 79, 8, 82, 71, 81, 47], ⟨46, true, (95411/1000000)⟩⟩, ⟨.polynomial 66, [17, 83, 4, 0, 43, 82, 33], ⟨69, true, (136007/1000000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (136007/1000000)⟩, ⟨46, true, (95411/1000000)⟩, ⟨268, true, (1381/10000)⟩, ⟨48, true, (159913/1000000)⟩, ⟨368, true, (195161/1000000)⟩, ⟨139, true, (38137/125000)⟩, ⟨14, true, (25641/125000)⟩, ⟨57, true, (168559/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [67, 24, 13, 39, 73, 7, 28], ⟨345, true, (158121/1000000)⟩⟩, ⟨.polynomial 19, [27, 76, 71, 87, 9, 80, 57], ⟨256, true, (25243/200000)⟩⟩, ⟨.polynomial 21, [39, 68, 73, 80, 79, 76, 49], ⟨237, true, (124967/500000)⟩⟩, ⟨.polynomial 23, [80, 21, 65, 81, 12, 69, 50], ⟨279, true, (92383/500000)⟩⟩, ⟨.polynomial 24, [23, 70, 36, 78, 75, 33, 51], ⟨367, true, (102301/500000)⟩⟩, ⟨.polynomial 26, [31, 71, 20, 50, 90, 73, 38], ⟨47, true, (132173/1000000)⟩⟩, ⟨.polynomial 27, [84, 68, 24, 83, 26, 74, 58], ⟨157, true, (131183/1000000)⟩⟩, ⟨.polynomial 28, [79, 88, 22, 11, 92, 24, 65], ⟨168, true, (12509/62500)⟩⟩]
def state45 : List Endpoint := [⟨168, true, (12509/62500)⟩, ⟨157, true, (131183/1000000)⟩, ⟨47, true, (132173/1000000)⟩, ⟨367, true, (102301/500000)⟩, ⟨279, true, (92383/500000)⟩, ⟨237, true, (124967/500000)⟩, ⟨256, true, (25243/200000)⟩, ⟨345, true, (158121/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 31, [92, 89, 12], ⟨38, true, (381161/1000000)⟩⟩, ⟨.polynomial 32, [16, 36, 72], ⟨58, true, (484719/1000000)⟩⟩, ⟨.polynomial 33, [7, 87, 81], ⟨235, true, (217967/500000)⟩⟩, ⟨.polynomial 34, [22, 7, 76], ⟨249, true, (455617/1000000)⟩⟩, ⟨.polynomial 36, [88, 14, 4], ⟨128, true, (107811/250000)⟩⟩, ⟨.polynomial 73, [84, 8, 45], ⟨356, true, (402931/1000000)⟩⟩, ⟨.polynomial 39, [82, 80, 7], ⟨145, true, (317183/1000000)⟩⟩, ⟨.polynomial 44, [4, 69], ⟨234, true, (73053/500000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (73053/500000)⟩, ⟨145, true, (317183/1000000)⟩, ⟨356, true, (402931/1000000)⟩, ⟨128, true, (107811/250000)⟩, ⟨249, true, (455617/1000000)⟩, ⟨235, true, (217967/500000)⟩, ⟨58, true, (484719/1000000)⟩, ⟨38, true, (381161/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [1], ⟨134, false, (682817/1000000)⟩⟩, ⟨.polynomial 68, [16], ⟨135, false, (841879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [79, 16, 32, 104, 100, 38, 82], ⟨169, true, (1333/8000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 94, 19, 105, 26, 96, 81], ⟨567, true, (10547/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [78, 6, 34, 104, 78], ⟨56, false, (371767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 7, 35, 105, 24, 94, 88], ⟨468, true, (15509/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 26, 103, 106, 48, 12], ⟨56, true, (196357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [80, 27, 104, 107, 81, 36], ⟨356, false, (280093/500000)⟩⟩]
def state47 : List Endpoint := [⟨356, false, (280093/500000)⟩, ⟨56, true, (196357/1000000)⟩, ⟨468, true, (15509/125000)⟩, ⟨56, false, (371767/1000000)⟩, ⟨567, true, (10547/100000)⟩, ⟨169, true, (1333/8000)⟩, ⟨135, false, (841879/1000000)⟩, ⟨134, false, (682817/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [81, 28, 105, 108, 30, 98, 34], ⟨146, true, (108371/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [79, 93, 102, 36, 45, 43, 89], ⟨179, true, (163409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 6, 21, 97, 52, 3], ⟨57, true, (168887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 7, 22, 98, 18, 82, 108], ⟨78, false, (469209/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [75, 21, 94, 96, 29, 5, 111], ⟨67, true, (111893/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [76, 22, 95, 97, 32, 19, 45], ⟨78, true, (226017/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [77, 23, 96, 98, 42, 51, 17], ⟨278, true, (52437/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [78, 24, 97, 99, 9, 48, 23], ⟨678, true, (2856/15625)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (2856/15625)⟩, ⟨278, true, (52437/250000)⟩, ⟨78, true, (226017/1000000)⟩, ⟨67, true, (111893/1000000)⟩, ⟨78, false, (469209/1000000)⟩, ⟨57, true, (168887/1000000)⟩, ⟨179, true, (163409/1000000)⟩, ⟨146, true, (108371/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨678, true, (2856/15625)⟩, ⟨278, true, (52437/250000)⟩, ⟨78, true, (226017/1000000)⟩, ⟨67, true, (111893/1000000)⟩, ⟨78, false, (469209/1000000)⟩, ⟨57, true, (168887/1000000)⟩, ⟨179, true, (163409/1000000)⟩, ⟨146, true, (108371/500000)⟩, ⟨356, false, (280093/500000)⟩, ⟨56, true, (196357/1000000)⟩, ⟨56, false, (371767/1000000)⟩, ⟨567, true, (10547/100000)⟩, ⟨169, true, (1333/8000)⟩, ⟨135, false, (841879/1000000)⟩, ⟨134, false, (682817/1000000)⟩, ⟨234, true, (73053/500000)⟩, ⟨145, true, (317183/1000000)⟩, ⟨249, true, (455617/1000000)⟩, ⟨235, true, (217967/500000)⟩, ⟨38, true, (381161/1000000)⟩, ⟨47, true, (132173/1000000)⟩, ⟨367, true, (102301/500000)⟩, ⟨279, true, (92383/500000)⟩, ⟨256, true, (25243/200000)⟩, ⟨345, true, (158121/1000000)⟩, ⟨59, true, (119901/1000000)⟩, ⟨148, true, (70193/500000)⟩, ⟨15, true, (121531/1000000)⟩, ⟨349, true, (1347/4000)⟩, ⟨347, true, (603/4000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 26, 27, 28, 30, 31, 40, 42, 47, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [30, 6, 49, 50, 62, 17], ⟨247, true, (88959/500000)⟩⟩, ⟨.polynomial 46, [4, 12], ⟨35, true, (724213/1000000)⟩⟩, ⟨.polynomial 74, [72, 11, 25], ⟨25, true, (103893/250000)⟩⟩, ⟨.polynomial 48, [71, 6, 24], ⟨37, true, (81899/200000)⟩⟩, ⟨.polynomial 51, [9, 6, 51], ⟨58, true, (15247/31250)⟩⟩, ⟨.polynomial 52, [4, 27, 54], ⟨249, true, (113921/250000)⟩⟩, ⟨.polynomial 54, [67, 7, 53], ⟨258, true, (98937/250000)⟩⟩, ⟨.polynomial 55, [67, 66, 19], ⟨129, true, (2821/8000)⟩⟩]
def state49 : List Endpoint := [⟨129, true, (2821/8000)⟩, ⟨258, true, (98937/250000)⟩, ⟨249, true, (113921/250000)⟩, ⟨58, true, (15247/31250)⟩, ⟨37, true, (81899/200000)⟩, ⟨25, true, (103893/250000)⟩, ⟨35, true, (724213/1000000)⟩, ⟨247, true, (88959/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [63, 29, 19], ⟨356, true, (6298/15625)⟩⟩, ⟨.polynomial 58, [59, 58, 15], ⟨149, true, (349409/1000000)⟩⟩, ⟨.polynomial 59, [21, 57, 10], ⟨568, true, (190627/500000)⟩⟩, ⟨.polynomial 60, [80, 6, 30, 38, 53], ⟨18, true, (105133/500000)⟩⟩, ⟨.polynomial 0, [10, 78, 81, 37, 52], ⟨15, true, (121847/1000000)⟩⟩, ⟨.polynomial 1, [11, 78, 81, 8, 54], ⟨56, true, (196929/1000000)⟩⟩, ⟨.polynomial 2, [12, 71, 33, 38, 57], ⟨358, true, (79473/500000)⟩⟩, ⟨.polynomial 61, [30, 41, 77, 72, 29], ⟨248, true, (98389/1000000)⟩⟩]
def state50 : List Endpoint := [⟨248, true, (98389/1000000)⟩, ⟨358, true, (79473/500000)⟩, ⟨56, true, (196929/1000000)⟩, ⟨15, true, (121847/1000000)⟩, ⟨18, true, (105133/500000)⟩, ⟨568, true, (190627/500000)⟩, ⟨149, true, (349409/1000000)⟩, ⟨356, true, (6298/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 4, [78, 65, 10, 66, 46], ⟨247, true, (17793/100000)⟩⟩, ⟨.polynomial 5, [75, 68, 74, 33, 52], ⟨148, true, (17553/125000)⟩⟩, ⟨.polynomial 75, [15, 72, 43, 36, 60], ⟨259, true, (193861/1000000)⟩⟩, ⟨.polynomial 8, [17, 67, 6, 73, 32], ⟨59, true, (60191/500000)⟩⟩, ⟨.polynomial 63, [18, 31, 6, 75, 28], ⟨57, true, (33809/200000)⟩⟩, ⟨.polynomial 76, [76, 10, 6, 32, 29], ⟨578, true, (4661/50000)⟩⟩, ⟨.polynomial 10, [91, 12, 88, 80, 54], ⟨14, true, (205237/1000000)⟩⟩, ⟨.polynomial 64, [87, 13, 15, 81, 60], ⟨139, true, (61129/200000)⟩⟩]
def state51 : List Endpoint := [⟨139, true, (61129/200000)⟩, ⟨14, true, (205237/1000000)⟩, ⟨578, true, (4661/50000)⟩, ⟨57, true, (33809/200000)⟩, ⟨59, true, (60191/500000)⟩, ⟨259, true, (193861/1000000)⟩, ⟨148, true, (17553/125000)⟩, ⟨247, true, (17793/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 70, [92, 13, 89, 15, 34], ⟨368, true, (49051/250000)⟩⟩, ⟨.polynomial 71, [44, 76, 20, 82, 59], ⟨48, true, (160943/1000000)⟩⟩, ⟨.polynomial 65, [49, 45, 15, 97, 19, 94, 68], ⟨268, true, (69361/500000)⟩⟩, ⟨.polynomial 15, [85, 92, 9, 95, 84, 94, 60], ⟨46, true, (11927/125000)⟩⟩, ⟨.polynomial 66, [18, 96, 4, 0, 56, 95, 42], ⟨69, true, (27233/200000)⟩⟩, ⟨.polynomial 72, [80, 25, 14, 49, 86, 8, 33], ⟨345, true, (39861/250000)⟩⟩, ⟨.polynomial 19, [28, 89, 84, 100, 10, 93, 70], ⟨256, true, (126307/1000000)⟩⟩, ⟨.polynomial 21, [49, 81, 86, 93, 92, 89, 62], ⟨237, true, (124969/500000)⟩⟩]
def state52 : List Endpoint := [⟨237, true, (124969/500000)⟩, ⟨256, true, (126307/1000000)⟩, ⟨345, true, (39861/250000)⟩, ⟨69, true, (27233/200000)⟩, ⟨46, true, (11927/125000)⟩, ⟨268, true, (69361/500000)⟩, ⟨48, true, (160943/1000000)⟩, ⟨368, true, (49051/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 23, [93, 22, 78, 94, 13, 82, 63], ⟨279, true, (92479/500000)⟩⟩, ⟨.polynomial 24, [24, 83, 44, 91, 88, 40, 64], ⟨367, true, (204927/1000000)⟩⟩, ⟨.polynomial 26, [32, 84, 21, 63, 103, 86, 47], ⟨47, true, (829/6250)⟩⟩, ⟨.polynomial 27, [97, 81, 25, 96, 27, 87, 71], ⟨157, true, (16413/125000)⟩⟩, ⟨.polynomial 28, [92, 101, 23, 11, 105, 25, 78], ⟨168, true, (50211/250000)⟩⟩, ⟨.polynomial 31, [105, 102, 12], ⟨38, true, (95551/250000)⟩⟩, ⟨.polynomial 32, [17, 40, 16], ⟨58, true, (244141/500000)⟩⟩, ⟨.polynomial 33, [7, 100, 94], ⟨235, true, (217969/500000)⟩⟩]
def state53 : List Endpoint := [⟨235, true, (217969/500000)⟩, ⟨58, true, (244141/500000)⟩, ⟨38, true, (95551/250000)⟩, ⟨168, true, (50211/250000)⟩, ⟨157, true, (16413/125000)⟩, ⟨47, true, (829/6250)⟩, ⟨367, true, (204927/1000000)⟩, ⟨279, true, (92479/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨235, true, (217969/500000)⟩, ⟨58, true, (244141/500000)⟩, ⟨38, true, (95551/250000)⟩, ⟨168, true, (50211/250000)⟩, ⟨157, true, (16413/125000)⟩, ⟨47, true, (829/6250)⟩, ⟨367, true, (204927/1000000)⟩, ⟨279, true, (92479/500000)⟩, ⟨256, true, (126307/1000000)⟩, ⟨345, true, (39861/250000)⟩, ⟨69, true, (27233/200000)⟩, ⟨46, true, (11927/125000)⟩, ⟨268, true, (69361/500000)⟩, ⟨48, true, (160943/1000000)⟩, ⟨368, true, (49051/250000)⟩, ⟨14, true, (205237/1000000)⟩, ⟨578, true, (4661/50000)⟩, ⟨57, true, (33809/200000)⟩, ⟨59, true, (60191/500000)⟩, ⟨148, true, (17553/125000)⟩, ⟨247, true, (17793/100000)⟩, ⟨248, true, (98389/1000000)⟩, ⟨358, true, (79473/500000)⟩, ⟨56, true, (196929/1000000)⟩, ⟨15, true, (121847/1000000)⟩, ⟨18, true, (105133/500000)⟩, ⟨149, true, (349409/1000000)⟩, ⟨129, true, (2821/8000)⟩, ⟨35, true, (724213/1000000)⟩, ⟨678, true, (2856/15625)⟩, ⟨278, true, (52437/250000)⟩, ⟨567, true, (10547/100000)⟩, ⟨349, true, (1347/4000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 38, 40, 41, 51, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 34, [20, 7, 51], ⟨249, true, (28493/62500)⟩⟩, ⟨.polynomial 35, [64, 31, 17], ⟨258, true, (6187/15625)⟩⟩, ⟨.polynomial 36, [64, 14, 5], ⟨128, true, (216283/500000)⟩⟩, ⟨.polynomial 73, [60, 9, 34], ⟨356, true, (403397/1000000)⟩⟩, ⟨.polynomial 39, [58, 56, 8], ⟨145, true, (39663/125000)⟩⟩, ⟨.polynomial 42, [36, 21, 34], ⟨568, true, (190737/500000)⟩⟩, ⟨.polynomial 44, [6, 47], ⟨234, true, (146107/1000000)⟩⟩, ⟨.polynomial 45, [2], ⟨134, false, (85337/125000)⟩⟩]
def state54 : List Endpoint := [⟨134, false, (85337/125000)⟩, ⟨234, true, (146107/1000000)⟩, ⟨568, true, (190737/500000)⟩, ⟨145, true, (39663/125000)⟩, ⟨356, true, (403397/1000000)⟩, ⟨128, true, (216283/500000)⟩, ⟨258, true, (6187/15625)⟩, ⟨249, true, (28493/62500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 68, [17], ⟨135, false, (210139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [57, 17, 32, 81, 77, 36, 59], ⟨169, true, (83549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [57, 71, 20, 82, 27, 73, 59], ⟨567, true, (2111/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [56, 7, 34, 81, 56], ⟨56, false, (371301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 8, 35, 82, 25, 71, 65], ⟨468, true, (124587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [57, 27, 80, 83, 41, 14], ⟨56, true, (19699/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [58, 28, 81, 84, 59, 36], ⟨356, false, (55993/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 29, 82, 85, 30, 75, 34], ⟨146, true, (54229/250000)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (54229/250000)⟩, ⟨356, false, (55993/100000)⟩, ⟨56, true, (19699/100000)⟩, ⟨468, true, (124587/1000000)⟩, ⟨56, false, (371301/1000000)⟩, ⟨567, true, (2111/20000)⟩, ⟨169, true, (83549/500000)⟩, ⟨135, false, (210139/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [57, 70, 79, 36, 43, 42, 66], ⟨179, true, (163561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 6, 23, 74, 45, 3], ⟨57, true, (42309/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 7, 24, 75, 20, 60, 85], ⟨78, false, (93731/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [4, 8, 25, 76, 41, 13], ⟨578, true, (46661/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 24, 72, 74, 31, 6, 89], ⟨67, true, (112007/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 25, 73, 75, 34, 22, 46], ⟨78, true, (227603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [56, 26, 74, 76, 43, 20, 19], ⟨278, true, (105097/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [57, 27, 75, 77, 10, 17, 26], ⟨678, true, (36709/200000)⟩⟩]
def state56 : List Endpoint := [⟨678, true, (36709/200000)⟩, ⟨278, true, (105097/500000)⟩, ⟨78, true, (227603/1000000)⟩, ⟨67, true, (112007/1000000)⟩, ⟨578, true, (46661/500000)⟩, ⟨78, false, (93731/200000)⟩, ⟨57, true, (42309/250000)⟩, ⟨179, true, (163561/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [57, 7, 75, 76, 88, 23], ⟨247, true, (11123/62500)⟩⟩, ⟨.polynomial 46, [4, 14], ⟨35, true, (724407/1000000)⟩⟩, ⟨.polynomial 74, [98, 12, 34], ⟨25, true, (416297/1000000)⟩⟩, ⟨.polynomial 48, [97, 6, 33], ⟨37, true, (204967/500000)⟩⟩, ⟨.polynomial 51, [10, 6, 8], ⟨58, true, (490161/1000000)⟩⟩, ⟨.polynomial 52, [4, 36, 80], ⟨249, true, (227963/500000)⟩⟩, ⟨.polynomial 54, [93, 7, 10], ⟨258, true, (99129/250000)⟩⟩, ⟨.polynomial 55, [93, 92, 21], ⟨129, true, (176549/500000)⟩⟩]
def state57 : List Endpoint := [⟨129, true, (176549/500000)⟩, ⟨258, true, (99129/250000)⟩, ⟨249, true, (227963/500000)⟩, ⟨58, true, (490161/1000000)⟩, ⟨37, true, (204967/500000)⟩, ⟨25, true, (416297/1000000)⟩, ⟨35, true, (724407/1000000)⟩, ⟨247, true, (11123/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨129, true, (176549/500000)⟩, ⟨258, true, (99129/250000)⟩, ⟨249, true, (227963/500000)⟩, ⟨58, true, (490161/1000000)⟩, ⟨37, true, (204967/500000)⟩, ⟨25, true, (416297/1000000)⟩, ⟨35, true, (724407/1000000)⟩, ⟨678, true, (36709/200000)⟩, ⟨278, true, (105097/500000)⟩, ⟨78, true, (227603/1000000)⟩, ⟨578, true, (46661/500000)⟩, ⟨78, false, (93731/200000)⟩, ⟨179, true, (163561/1000000)⟩, ⟨146, true, (54229/250000)⟩, ⟨356, false, (55993/100000)⟩, ⟨56, false, (371301/1000000)⟩, ⟨567, true, (2111/20000)⟩, ⟨135, false, (210139/250000)⟩, ⟨134, false, (85337/125000)⟩, ⟨234, true, (146107/1000000)⟩, ⟨145, true, (39663/125000)⟩, ⟨235, true, (217969/500000)⟩, ⟨38, true, (95551/250000)⟩, ⟨47, true, (829/6250)⟩, ⟨367, true, (204927/1000000)⟩, ⟨256, true, (126307/1000000)⟩, ⟨345, true, (39861/250000)⟩, ⟨59, true, (60191/500000)⟩, ⟨148, true, (17553/125000)⟩, ⟨15, true, (121847/1000000)⟩, ⟨349, true, (1347/4000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 20, 21, 23, 24, 25, 27, 32, 34, 37, 38, 40, 41, 50, 51, 56, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [54, 24, 16], ⟨356, true, (403477/1000000)⟩⟩, ⟨.polynomial 58, [50, 49, 13], ⟨149, true, (349561/1000000)⟩⟩, ⟨.polynomial 59, [18, 12, 9], ⟨568, true, (382417/1000000)⟩⟩, ⟨.polynomial 60, [71, 6, 25, 32, 45], ⟨18, true, (211277/1000000)⟩⟩, ⟨.polynomial 0, [10, 69, 72, 31, 44], ⟨15, true, (122031/1000000)⟩⟩, ⟨.polynomial 1, [11, 69, 72, 8, 46], ⟨56, true, (197327/1000000)⟩⟩, ⟨.polynomial 2, [12, 62, 28, 32, 49], ⟨358, true, (159803/1000000)⟩⟩, ⟨.polynomial 61, [26, 35, 68, 63, 25], ⟨248, true, (19683/200000)⟩⟩]
def state58 : List Endpoint := [⟨248, true, (19683/200000)⟩, ⟨358, true, (159803/1000000)⟩, ⟨56, true, (197327/1000000)⟩, ⟨15, true, (122031/1000000)⟩, ⟨18, true, (211277/1000000)⟩, ⟨568, true, (382417/1000000)⟩, ⟨149, true, (349561/1000000)⟩, ⟨356, true, (403477/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 4, [69, 56, 10, 57, 39], ⟨247, true, (7119/40000)⟩⟩, ⟨.polynomial 5, [66, 59, 65, 29, 45], ⟨148, true, (70223/500000)⟩⟩, ⟨.polynomial 75, [15, 63, 37, 31, 52], ⟨259, true, (194337/1000000)⟩⟩, ⟨.polynomial 8, [17, 58, 6, 64, 28], ⟨59, true, (60327/500000)⟩⟩, ⟨.polynomial 63, [18, 28, 6, 66, 26], ⟨57, true, (169329/1000000)⟩⟩, ⟨.polynomial 76, [67, 10, 6, 29, 27], ⟨578, true, (2341/25000)⟩⟩, ⟨.polynomial 10, [82, 12, 79, 71, 47], ⟨14, true, (205299/1000000)⟩⟩, ⟨.polynomial 64, [78, 13, 15, 72, 53], ⟨139, true, (305953/1000000)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (305953/1000000)⟩, ⟨14, true, (205299/1000000)⟩, ⟨578, true, (2341/25000)⟩, ⟨57, true, (169329/1000000)⟩, ⟨59, true, (60327/500000)⟩, ⟨259, true, (194337/1000000)⟩, ⟨148, true, (70223/500000)⟩, ⟨247, true, (7119/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 70, [83, 13, 80, 15, 31], ⟨368, true, (196843/1000000)⟩⟩, ⟨.polynomial 71, [39, 67, 20, 73, 52], ⟨48, true, (32311/200000)⟩⟩, ⟨.polynomial 65, [43, 40, 15, 88, 19, 85, 60], ⟨268, true, (139121/1000000)⟩⟩, ⟨.polynomial 15, [76, 83, 9, 86, 75, 85, 53], ⟨46, true, (95419/1000000)⟩⟩, ⟨.polynomial 66, [18, 87, 4, 0, 50, 86, 38], ⟨69, true, (68127/500000)⟩⟩, ⟨.polynomial 72, [71, 25, 14, 44, 77, 8, 32], ⟨345, true, (10011/62500)⟩⟩, ⟨.polynomial 19, [28, 80, 75, 91, 10, 84, 62], ⟨256, true, (126359/1000000)⟩⟩, ⟨.polynomial 23, [83, 21, 69, 84, 12, 72, 55], ⟨279, true, (185069/1000000)⟩⟩]
def state60 : List Endpoint := [⟨279, true, (185069/1000000)⟩, ⟨256, true, (126359/1000000)⟩, ⟨345, true, (10011/62500)⟩, ⟨69, true, (68127/500000)⟩, ⟨46, true, (95419/1000000)⟩, ⟨268, true, (139121/1000000)⟩, ⟨48, true, (32311/200000)⟩, ⟨368, true, (196843/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 24, [23, 73, 40, 81, 78, 37, 56], ⟨367, true, (102551/500000)⟩⟩, ⟨.polynomial 27, [86, 71, 23, 85, 25, 76, 62], ⟨157, true, (32843/250000)⟩⟩, ⟨.polynomial 28, [81, 90, 21, 9, 94, 23, 68], ⟨168, true, (4027/20000)⟩⟩, ⟨.polynomial 31, [94, 91, 10], ⟨38, true, (382843/1000000)⟩⟩, ⟨.polynomial 32, [15, 37, 14], ⟨58, true, (122643/250000)⟩⟩, ⟨.polynomial 34, [20, 5, 77], ⟨249, true, (114011/250000)⟩⟩, ⟨.polynomial 35, [90, 38, 16], ⟨258, true, (198417/500000)⟩⟩, ⟨.polynomial 36, [90, 12, 4], ⟨128, true, (433471/1000000)⟩⟩]
def state61 : List Endpoint := [⟨128, true, (433471/1000000)⟩, ⟨258, true, (198417/500000)⟩, ⟨249, true, (114011/250000)⟩, ⟨58, true, (122643/250000)⟩, ⟨38, true, (382843/1000000)⟩, ⟨168, true, (4027/20000)⟩, ⟨157, true, (32843/250000)⟩, ⟨367, true, (102551/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 73, [86, 7, 48], ⟨356, true, (100913/250000)⟩⟩, ⟨.polynomial 39, [84, 82, 7], ⟨145, true, (79343/250000)⟩⟩, ⟨.polynomial 42, [50, 20, 41], ⟨568, true, (76547/200000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (170657/250000)⟩⟩, ⟨.polynomial 68, [14], ⟨135, false, (52489/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [82, 14, 31, 106, 102, 37, 84], ⟨169, true, (167383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 96, 17, 107, 25, 98, 84], ⟨567, true, (105597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [81, 6, 33, 106, 81], ⟨56, false, (185523/500000)⟩⟩]
def state62 : List Endpoint := [⟨56, false, (185523/500000)⟩, ⟨567, true, (105597/1000000)⟩, ⟨169, true, (167383/1000000)⟩, ⟨135, false, (52489/62500)⟩, ⟨134, false, (170657/250000)⟩, ⟨568, true, (76547/200000)⟩, ⟨145, true, (79343/250000)⟩, ⟨356, true, (100913/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨56, false, (185523/500000)⟩, ⟨567, true, (105597/1000000)⟩, ⟨169, true, (167383/1000000)⟩, ⟨135, false, (52489/62500)⟩, ⟨134, false, (170657/250000)⟩, ⟨568, true, (76547/200000)⟩, ⟨145, true, (79343/250000)⟩, ⟨356, true, (100913/250000)⟩, ⟨128, true, (433471/1000000)⟩, ⟨258, true, (198417/500000)⟩, ⟨249, true, (114011/250000)⟩, ⟨58, true, (122643/250000)⟩, ⟨38, true, (382843/1000000)⟩, ⟨168, true, (4027/20000)⟩, ⟨157, true, (32843/250000)⟩, ⟨367, true, (102551/500000)⟩, ⟨279, true, (185069/1000000)⟩, ⟨256, true, (126359/1000000)⟩, ⟨345, true, (10011/62500)⟩, ⟨46, true, (95419/1000000)⟩, ⟨48, true, (32311/200000)⟩, ⟨368, true, (196843/1000000)⟩, ⟨14, true, (205299/1000000)⟩, ⟨59, true, (60327/500000)⟩, ⟨148, true, (70223/500000)⟩, ⟨247, true, (7119/40000)⟩, ⟨248, true, (19683/200000)⟩, ⟨358, true, (159803/1000000)⟩, ⟨56, true, (197327/1000000)⟩, ⟨15, true, (122031/1000000)⟩, ⟨18, true, (211277/1000000)⟩, ⟨149, true, (349561/1000000)⟩, ⟨129, true, (176549/500000)⟩, ⟨35, true, (724407/1000000)⟩, ⟨234, true, (146107/1000000)⟩, ⟨235, true, (217969/500000)⟩, ⟨349, true, (1347/4000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 28, 30, 31, 32, 33, 34, 35, 36, 38, 40, 46, 59, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 7, 28, 73, 20, 62, 56], ⟨468, true, (124891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [48, 22, 71, 74, 34, 12], ⟨56, true, (98697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [49, 23, 72, 75, 50, 29], ⟨356, false, (559791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 24, 73, 76, 25, 66, 27], ⟨146, true, (10851/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [49, 61, 70, 29, 36, 35, 57], ⟨179, true, (81823/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 6, 20, 65, 38, 3], ⟨57, true, (169443/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [3, 7, 21, 66, 33, 11], ⟨578, true, (93729/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 21, 62, 64, 26, 5, 79], ⟨67, true, (112079/1000000)⟩⟩]
def state63 : List Endpoint := [⟨67, true, (112079/1000000)⟩, ⟨578, true, (93729/1000000)⟩, ⟨57, true, (169443/1000000)⟩, ⟨179, true, (81823/500000)⟩, ⟨146, true, (10851/50000)⟩, ⟨356, false, (559791/1000000)⟩, ⟨56, true, (98697/500000)⟩, ⟨468, true, (124891/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 22, 63, 65, 28, 19, 38], ⟨78, true, (114291/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [47, 23, 64, 66, 35, 18, 17], ⟨278, true, (52631/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [48, 24, 65, 67, 9, 15, 23], ⟨678, true, (92027/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [48, 6, 65, 66, 78, 21], ⟨247, true, (177997/1000000)⟩⟩, ⟨.polynomial 46, [4, 13], ⟨35, true, (362263/500000)⟩⟩, ⟨.polynomial 51, [7, 4, 6], ⟨58, true, (245877/500000)⟩⟩, ⟨.polynomial 52, [2, 30, 68], ⟨249, true, (228033/500000)⟩⟩, ⟨.polynomial 54, [81, 5, 8], ⟨258, true, (397253/1000000)⟩⟩]
def state64 : List Endpoint := [⟨258, true, (397253/1000000)⟩, ⟨249, true, (228033/500000)⟩, ⟨58, true, (245877/500000)⟩, ⟨35, true, (362263/500000)⟩, ⟨247, true, (177997/1000000)⟩, ⟨678, true, (92027/500000)⟩, ⟨278, true, (52631/250000)⟩, ⟨78, true, (114291/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 55, [81, 80, 18], ⟨129, true, (353383/1000000)⟩⟩, ⟨.polynomial 69, [77, 32, 18], ⟨356, true, (403699/1000000)⟩⟩, ⟨.polynomial 58, [73, 72, 13], ⟨149, true, (174823/500000)⟩⟩, ⟨.polynomial 59, [20, 12, 8], ⟨568, true, (19169/50000)⟩⟩, ⟨.polynomial 60, [94, 6, 32, 49, 68], ⟨18, true, (5299/25000)⟩⟩, ⟨.polynomial 0, [8, 92, 95, 44, 67], ⟨15, true, (15267/125000)⟩⟩, ⟨.polynomial 1, [9, 92, 95, 8, 69], ⟨56, true, (39521/200000)⟩⟩, ⟨.polynomial 2, [10, 85, 35, 41, 72], ⟨358, true, (160293/1000000)⟩⟩]
def state65 : List Endpoint := [⟨358, true, (160293/1000000)⟩, ⟨56, true, (39521/200000)⟩, ⟨15, true, (15267/125000)⟩, ⟨18, true, (5299/25000)⟩, ⟨568, true, (19169/50000)⟩, ⟨149, true, (174823/500000)⟩, ⟨356, true, (403699/1000000)⟩, ⟨129, true, (353383/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨358, true, (160293/1000000)⟩, ⟨56, true, (39521/200000)⟩, ⟨15, true, (15267/125000)⟩, ⟨18, true, (5299/25000)⟩, ⟨568, true, (19169/50000)⟩, ⟨149, true, (174823/500000)⟩, ⟨356, true, (403699/1000000)⟩, ⟨129, true, (353383/1000000)⟩, ⟨258, true, (397253/1000000)⟩, ⟨249, true, (228033/500000)⟩, ⟨58, true, (245877/500000)⟩, ⟨35, true, (362263/500000)⟩, ⟨678, true, (92027/500000)⟩, ⟨278, true, (52631/250000)⟩, ⟨78, true, (114291/500000)⟩, ⟨146, true, (10851/50000)⟩, ⟨356, false, (559791/1000000)⟩, ⟨56, false, (185523/500000)⟩, ⟨567, true, (105597/1000000)⟩, ⟨135, false, (52489/62500)⟩, ⟨134, false, (170657/250000)⟩, ⟨145, true, (79343/250000)⟩, ⟨38, true, (382843/1000000)⟩, ⟨256, true, (126359/1000000)⟩, ⟨148, true, (70223/500000)⟩, ⟨234, true, (146107/1000000)⟩, ⟨235, true, (217969/500000)⟩, ⟨349, true, (1347/4000)⟩, ⟨149, false, (13762993467/27500000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 20, 21, 24, 25, 27, 28, 30, 36, 41, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 61, [25, 24, 57, 52, 20], ⟨248, true, (98429/1000000)⟩⟩, ⟨.polynomial 4, [58, 45, 10, 46, 29], ⟨247, true, (178001/1000000)⟩⟩, ⟨.polynomial 5, [55, 48, 54, 23, 35], ⟨148, true, (70229/500000)⟩⟩, ⟨.polynomial 8, [14, 46, 5, 52, 22], ⟨59, true, (120807/1000000)⟩⟩, ⟨.polynomial 63, [15, 22, 5, 54, 20], ⟨57, true, (339/2000)⟩⟩, ⟨.polynomial 76, [55, 9, 5, 23, 21], ⟨578, true, (93929/1000000)⟩⟩, ⟨.polynomial 10, [70, 11, 67, 59, 36], ⟨14, true, (205333/1000000)⟩⟩, ⟨.polynomial 64, [66, 12, 14, 60, 42], ⟨139, true, (306137/1000000)⟩⟩]
def state66 : List Endpoint := [⟨139, true, (306137/1000000)⟩, ⟨14, true, (205333/1000000)⟩, ⟨578, true, (93929/1000000)⟩, ⟨57, true, (339/2000)⟩, ⟨59, true, (120807/1000000)⟩, ⟨148, true, (70229/500000)⟩, ⟨247, true, (178001/1000000)⟩, ⟨248, true, (98429/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 70, [71, 12, 68, 14, 25], ⟨368, true, (7891/40000)⟩⟩, ⟨.polynomial 71, [31, 55, 19, 61, 41], ⟨48, true, (10123/62500)⟩⟩, ⟨.polynomial 65, [33, 32, 14, 76, 18, 73, 49], ⟨268, true, (6971/50000)⟩⟩, ⟨.polynomial 15, [64, 71, 8, 74, 63, 73, 42], ⟨46, true, (4771/50000)⟩⟩, ⟨.polynomial 66, [17, 75, 4, 0, 39, 74, 32], ⟨69, true, (68153/500000)⟩⟩, ⟨.polynomial 19, [24, 67, 62, 78, 9, 71, 50], ⟨256, true, (12639/100000)⟩⟩, ⟨.polynomial 24, [20, 59, 32, 67, 64, 29, 43], ⟨367, true, (102601/500000)⟩⟩, ⟨.polynomial 27, [72, 57, 20, 71, 22, 62, 49], ⟨157, true, (131413/1000000)⟩⟩]
def state67 : List Endpoint := [⟨157, true, (131413/1000000)⟩, ⟨367, true, (102601/500000)⟩, ⟨256, true, (12639/100000)⟩, ⟨69, true, (68153/500000)⟩, ⟨46, true, (4771/50000)⟩, ⟨268, true, (6971/50000)⟩, ⟨48, true, (10123/62500)⟩, ⟨368, true, (7891/40000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 28, [67, 76, 18, 7, 80, 20, 55], ⟨168, true, (12609/62500)⟩⟩, ⟨.polynomial 31, [80, 77, 8], ⟨38, true, (15331/40000)⟩⟩, ⟨.polynomial 32, [13, 32, 12], ⟨58, true, (492011/1000000)⟩⟩, ⟨.polynomial 35, [75, 32, 13], ⟨258, true, (397453/1000000)⟩⟩, ⟨.polynomial 36, [75, 9, 3], ⟨128, true, (108541/250000)⟩⟩, ⟨.polynomial 73, [71, 6, 39], ⟨356, true, (403799/1000000)⟩⟩, ⟨.polynomial 39, [69, 67, 6], ⟨145, true, (317413/1000000)⟩⟩, ⟨.polynomial 42, [41, 17, 35], ⟨568, true, (19179/50000)⟩⟩]
def state68 : List Endpoint := [⟨568, true, (19179/50000)⟩, ⟨145, true, (317413/1000000)⟩, ⟨356, true, (403799/1000000)⟩, ⟨128, true, (108541/250000)⟩, ⟨258, true, (397453/1000000)⟩, ⟨58, true, (492011/1000000)⟩, ⟨38, true, (15331/40000)⟩, ⟨168, true, (12609/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 45, [1], ⟨134, false, (682587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 11, 26, 90, 86, 32, 68], ⟨169, true, (167569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 80, 13, 91, 21, 82, 68], ⟨567, true, (169/1600)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [66, 5, 28, 90, 66], ⟨56, false, (370899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 6, 29, 91, 18, 80, 74], ⟨468, true, (25019/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [67, 20, 89, 92, 40, 10], ⟨56, true, (197647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 21, 90, 93, 69, 30], ⟨356, false, (559711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 22, 91, 94, 24, 84, 28], ⟨146, true, (217087/1000000)⟩⟩]
def state69 : List Endpoint := [⟨146, true, (217087/1000000)⟩, ⟨356, false, (559711/1000000)⟩, ⟨56, true, (197647/1000000)⟩, ⟨468, true, (25019/200000)⟩, ⟨56, false, (370899/1000000)⟩, ⟨567, true, (169/1600)⟩, ⟨169, true, (167569/1000000)⟩, ⟨134, false, (682587/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨146, true, (217087/1000000)⟩, ⟨356, false, (559711/1000000)⟩, ⟨56, true, (197647/1000000)⟩, ⟨468, true, (25019/200000)⟩, ⟨56, false, (370899/1000000)⟩, ⟨567, true, (169/1600)⟩, ⟨169, true, (167569/1000000)⟩, ⟨134, false, (682587/1000000)⟩, ⟨568, true, (19179/50000)⟩, ⟨145, true, (317413/1000000)⟩, ⟨128, true, (108541/250000)⟩, ⟨258, true, (397453/1000000)⟩, ⟨58, true, (492011/1000000)⟩, ⟨38, true, (15331/40000)⟩, ⟨168, true, (12609/62500)⟩, ⟨157, true, (131413/1000000)⟩, ⟨367, true, (102601/500000)⟩, ⟨256, true, (12639/100000)⟩, ⟨46, true, (4771/50000)⟩, ⟨48, true, (10123/62500)⟩, ⟨247, true, (178001/1000000)⟩, ⟨248, true, (98429/1000000)⟩, ⟨358, true, (160293/1000000)⟩, ⟨18, true, (5299/25000)⟩, ⟨149, true, (174823/500000)⟩, ⟨129, true, (353383/1000000)⟩, ⟨35, true, (362263/500000)⟩, ⟨235, true, (217969/500000)⟩, ⟨349, true, (1347/4000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨124, false, (6768643233/7812500000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 30, 31, 32, 35, 37, 39, 43, 58, 59, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [35, 44, 52, 20, 25, 24, 40], ⟨179, true, (163697/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 6, 17, 48, 27, 3], ⟨57, true, (5299/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [3, 7, 18, 49, 24, 10], ⟨578, true, (2937/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 18, 45, 47, 21, 5, 59], ⟨67, true, (897/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [33, 19, 46, 48, 23, 16, 27], ⟨78, true, (28653/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [34, 20, 47, 49, 26, 16, 15], ⟨278, true, (42153/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [35, 21, 48, 50, 9, 14, 20], ⟨678, true, (36881/200000)⟩⟩, ⟨.polynomial 46, [3, 12], ⟨35, true, (3623/5000)⟩⟩]
def state70 : List Endpoint := [⟨35, true, (3623/5000)⟩, ⟨678, true, (36881/200000)⟩, ⟨278, true, (42153/200000)⟩, ⟨78, true, (28653/125000)⟩, ⟨67, true, (897/8000)⟩, ⟨578, true, (2937/31250)⟩, ⟨57, true, (5299/31250)⟩, ⟨179, true, (163697/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 51, [6, 3, 5], ⟨58, true, (61597/125000)⟩⟩, ⟨.polynomial 54, [61, 3, 6], ⟨258, true, (397749/1000000)⟩⟩, ⟨.polynomial 55, [61, 60, 16], ⟨129, true, (353569/1000000)⟩⟩, ⟨.polynomial 69, [58, 27, 16], ⟨356, true, (403827/1000000)⟩⟩, ⟨.polynomial 58, [54, 53, 11], ⟨149, true, (349697/1000000)⟩⟩, ⟨.polynomial 59, [18, 10, 6], ⟨568, true, (192007/500000)⟩⟩, ⟨.polynomial 1, [6, 69, 71, 5, 50], ⟨56, true, (197783/1000000)⟩⟩, ⟨.polynomial 5, [64, 58, 63, 24, 47], ⟨148, true, (28093/200000)⟩⟩]
def state71 : List Endpoint := [⟨148, true, (28093/200000)⟩, ⟨56, true, (197783/1000000)⟩, ⟨568, true, (192007/500000)⟩, ⟨149, true, (349697/1000000)⟩, ⟨356, true, (403827/1000000)⟩, ⟨129, true, (353569/1000000)⟩, ⟨258, true, (397749/1000000)⟩, ⟨58, true, (61597/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 63, [8, 21, 1, 63, 17], ⟨57, true, (42401/250000)⟩⟩, ⟨.polynomial 64, [71, 4, 6, 66, 51], ⟨139, true, (61251/200000)⟩⟩, ⟨.polynomial 70, [75, 4, 73, 6, 22], ⟨368, true, (24693/125000)⟩⟩, ⟨.polynomial 71, [32, 62, 10, 67, 50], ⟨48, true, (162237/1000000)⟩⟩, ⟨.polynomial 65, [37, 33, 6, 80, 10, 77, 57], ⟨268, true, (139617/1000000)⟩⟩, ⟨.polynomial 15, [70, 76, 5, 78, 69, 77, 51], ⟨46, true, (95421/1000000)⟩⟩, ⟨.polynomial 66, [9, 79, 4, 0, 50, 78, 29], ⟨69, true, (68169/500000)⟩⟩, ⟨.polynomial 24, [11, 65, 28, 72, 70, 23, 52], ⟨367, true, (102631/500000)⟩⟩]
def state72 : List Endpoint := [⟨367, true, (102631/500000)⟩, ⟨69, true, (68169/500000)⟩, ⟨46, true, (95421/1000000)⟩, ⟨268, true, (139617/1000000)⟩, ⟨48, true, (162237/1000000)⟩, ⟨368, true, (24693/125000)⟩, ⟨139, true, (61251/200000)⟩, ⟨57, true, (42401/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨367, true, (102631/500000)⟩, ⟨69, true, (68169/500000)⟩, ⟨268, true, (139617/1000000)⟩, ⟨48, true, (162237/1000000)⟩, ⟨368, true, (24693/125000)⟩, ⟨57, true, (42401/250000)⟩, ⟨149, true, (349697/1000000)⟩, ⟨129, true, (353569/1000000)⟩, ⟨35, true, (3623/5000)⟩, ⟨67, true, (897/8000)⟩, ⟨235, true, (217969/500000)⟩, ⟨249, false, (34106866491/40000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 3, 4, 5, 7, 11, 13, 16, 20, 51, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 81, 82, 83, 84] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 27, [27, 14, 6, 26, 7, 19, 11], ⟨157, true, (131439/1000000)⟩⟩, ⟨.polynomial 77, [32, 29, 3], ⟨28, true, (325617/1000000)⟩⟩, ⟨.polynomial 30, [31, 11, 2], ⟨37, true, (410387/1000000)⟩⟩, ⟨.polynomial 31, [32, 31, 7], ⟨38, true, (47943/125000)⟩⟩, ⟨.polynomial 39, [23, 21, 3], ⟨145, true, (317439/1000000)⟩⟩, ⟨.polynomial 45, [0], ⟨134, false, (682561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [19, 30, 7, 37, 11, 32, 20], ⟨567, true, (52821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [19, 29, 12, 4, 10, 30, 25], ⟨478, true, (5021/50000)⟩⟩]
def state73 : List Endpoint := [⟨478, true, (5021/50000)⟩, ⟨567, true, (52821/500000)⟩, ⟨134, false, (682561/1000000)⟩, ⟨145, true, (317439/1000000)⟩, ⟨38, true, (47943/125000)⟩, ⟨37, true, (410387/1000000)⟩, ⟨28, true, (325617/1000000)⟩, ⟨157, true, (131439/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-47943/125000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-3623/5000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-217969/500000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-353569/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((682561/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-279/1000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-349697/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-5021/50000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-52821/500000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6]), (1,[1])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
def factor28 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor30 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-325617/1000000),[])]
def factor31 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
  · have he := hb (⟨38, true, (47943/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((47943/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (3623/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((3623/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (217969/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((217969/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (353569/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((353569/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (682561/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((682561/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (349697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((349697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨478, true, (5021/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((5021/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (52821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((52821/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.simple_cap_costs.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨28, true, (325617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((325617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((262759/1000000),(87381/250000)), ((24113/100000),(320753/1000000)), ((726001/1000000),(755647/1000000)), ((598119/1000000),(682439/1000000)), ((615359/1000000),(755647/1000000)), ((16951/25000),(705727/1000000)), ((24113/100000),(319649/1000000)), ((121133/500000),(347499/1000000)), ((18549/31250),(348651/500000)), ((43511/62500),(392093/500000)), ((934443/1000000),1), ((325131/1000000),(432739/1000000)), ((350741/1000000),(256597/500000)), ((239173/250000),1)]

def box0 : Box := [((34657/250000),(551013/1000000)), ((98421/500000),(5397/12500)), ((31639/50000),(844387/1000000)), ((463171/1000000),(33649/40000)), ((231227/500000),(433849/500000)), ((548833/1000000),(872553/1000000)), ((98421/500000),(4683/10000)), ((42667/250000),(469909/1000000)), ((438931/1000000),(220/251)), ((14151/25000),(220/251)), ((729987/1000000),1), ((243591/1000000),(31657/55000)), ((72323/250000),(31657/55000)), ((90887/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(34657/250000)⟩, ⟨1,11,true,(243591/1000000)⟩, ⟨2,2,true,(548491/1000000)⟩, ⟨3,0,false,(551013/1000000)⟩, ⟨4,1,false,(5397/12500)⟩, ⟨4,2,true,(31639/50000)⟩, ⟨5,12,true,(72323/250000)⟩, ⟨6,2,false,(844387/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((34657/250000),(551013/1000000)), ((98421/500000),(5397/12500)), ((31639/50000),(844387/1000000)), ((99369/200000),(95021/125000)), ((7741/15625),(433849/500000)), ((548833/1000000),(419607/500000)), ((98421/500000),(4683/10000)), ((42667/250000),(469909/1000000)), ((438931/1000000),(220/251)), ((14151/25000),(220/251)), ((849667/1000000),1), ((243591/1000000),(31657/55000)), ((72323/250000),(31657/55000)), ((434303/500000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(99369/200000)⟩, ⟨6,10,true,(849667/1000000)⟩, ⟨7,3,false,(95021/125000)⟩, ⟨8,4,true,(58083/125000)⟩, ⟨9,5,false,(429209/500000)⟩, ⟨9,13,true,(434303/500000)⟩, ⟨10,4,true,(7741/15625)⟩, ⟨10,5,false,(419607/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((34657/250000),(551013/1000000)), ((98421/500000),(5397/12500)), ((31639/50000),(844387/1000000)), ((99369/200000),(95021/125000)), ((7741/15625),(433849/500000)), ((548833/1000000),(419607/500000)), ((197531/1000000),(25393/62500)), ((171883/1000000),(469519/1000000)), ((450279/1000000),(419729/500000)), ((598191/1000000),(419607/500000)), ((849667/1000000),1), ((243591/1000000),(31657/55000)), ((72323/250000),(31657/55000)), ((434303/500000),1)]
def cutGroup2 : List Cut := [⟨11,8,false,(419729/500000)⟩, ⟨12,9,false,(419607/500000)⟩, ⟨13,8,true,(450279/1000000)⟩, ⟨14,9,true,(598191/1000000)⟩, ⟨15,7,true,(171883/1000000)⟩, ⟨16,7,false,(469519/1000000)⟩, ⟨17,6,true,(197531/1000000)⟩, ⟨18,6,false,(25393/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((143619/1000000),(551013/1000000)), ((98421/500000),(5397/12500)), ((31639/50000),(819969/1000000)), ((99369/200000),(95021/125000)), ((7741/15625),(819969/1000000)), ((548833/1000000),(824753/1000000)), ((197531/1000000),(25393/62500)), ((171883/1000000),(469519/1000000)), ((468451/1000000),(15419/20000)), ((598191/1000000),(419607/500000)), ((849667/1000000),1), ((243591/1000000),(253457/500000)), ((72323/250000),(31657/55000)), ((434303/500000),1)]
def cutGroup3 : List Cut := [⟨19,8,false,(15419/20000)⟩, ⟨20,8,true,(468451/1000000)⟩, ⟨21,4,false,(844387/1000000)⟩, ⟨22,0,true,(143619/1000000)⟩, ⟨23,2,false,(819969/1000000)⟩, ⟨23,11,false,(253457/500000)⟩, ⟨24,4,false,(819969/1000000)⟩, ⟨25,5,false,(824753/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((187863/1000000),(484497/1000000)), ((197531/1000000),(5397/12500)), ((31639/50000),(819969/1000000)), ((99369/200000),(95021/125000)), ((99369/200000),(819969/1000000)), ((582179/1000000),(824753/1000000)), ((197531/1000000),(25393/62500)), ((171883/1000000),(469519/1000000)), ((468451/1000000),(15419/20000)), ((598191/1000000),(419607/500000)), ((849667/1000000),1), ((289077/1000000),(253457/500000)), ((72323/250000),(31657/55000)), ((434303/500000),1)]
def cutGroup4 : List Cut := [⟨26,1,true,(197531/1000000)⟩, ⟨27,4,true,(99369/200000)⟩, ⟨28,0,false,(21853/40000)⟩, ⟨29,5,true,(582179/1000000)⟩, ⟨0,0,true,(37353/250000)⟩, ⟨30,0,true,(187863/1000000)⟩, ⟨1,11,true,(289077/1000000)⟩, ⟨3,0,false,(484497/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((187863/1000000),(484497/1000000)), ((197531/1000000),(384031/1000000)), ((633469/1000000),(401293/500000)), ((542807/1000000),(740643/1000000)), ((99369/200000),(819969/1000000)), ((582179/1000000),(824753/1000000)), ((197531/1000000),(25393/62500)), ((171883/1000000),(469519/1000000)), ((468451/1000000),(15419/20000)), ((598191/1000000),(419607/500000)), ((447597/500000),1), ((289077/1000000),(253219/500000)), ((165853/500000),(31657/55000)), ((434303/500000),1)]
def cutGroup5 : List Cut := [⟨4,1,false,(384031/1000000)⟩, ⟨4,2,true,(633469/1000000)⟩, ⟨5,12,true,(165853/500000)⟩, ⟨6,2,false,(401293/500000)⟩, ⟨6,3,true,(542807/1000000)⟩, ⟨6,10,true,(447597/500000)⟩, ⟨6,11,false,(253219/500000)⟩, ⟨7,3,false,(740643/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((187863/1000000),(484497/1000000)), ((197531/1000000),(384031/1000000)), ((633469/1000000),(401293/500000)), ((542807/1000000),(740643/1000000)), ((7271/12500),(819969/1000000)), ((582179/1000000),(194247/250000)), ((197531/1000000),(25393/62500)), ((208637/1000000),(469519/1000000)), ((122463/250000),(15419/20000)), ((25793/40000),(809529/1000000)), ((447597/500000),1), ((289077/1000000),(253219/500000)), ((165853/500000),(540969/1000000)), ((56911/62500),1)]
def cutGroup6 : List Cut := [⟨8,4,true,(7271/12500)⟩, ⟨8,12,false,(540969/1000000)⟩, ⟨9,5,false,(194247/250000)⟩, ⟨9,13,true,(56911/62500)⟩, ⟨12,9,false,(809529/1000000)⟩, ⟨13,8,true,(122463/250000)⟩, ⟨14,9,true,(25793/40000)⟩, ⟨15,7,true,(208637/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((187863/1000000),(484497/1000000)), ((197531/1000000),(384031/1000000)), ((633469/1000000),(794051/1000000)), ((542807/1000000),(740643/1000000)), ((7271/12500),(401293/500000)), ((582179/1000000),(194247/250000)), ((53857/250000),(353871/1000000)), ((208637/1000000),(100103/250000)), ((538239/1000000),(723659/1000000)), ((25793/40000),(809529/1000000)), ((447597/500000),1), ((289077/1000000),(486913/1000000)), ((165853/500000),(540969/1000000)), ((56911/62500),1)]
def cutGroup7 : List Cut := [⟨16,7,false,(100103/250000)⟩, ⟨17,6,true,(53857/250000)⟩, ⟨18,6,false,(353871/1000000)⟩, ⟨19,8,false,(723659/1000000)⟩, ⟨20,8,true,(538239/1000000)⟩, ⟨21,4,false,(401293/500000)⟩, ⟨23,2,false,(794051/1000000)⟩, ⟨23,11,false,(486913/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((45011/200000),(212813/500000)), ((53857/250000),(358113/1000000)), ((329663/500000),(794051/1000000)), ((542807/1000000),(740643/1000000)), ((7271/12500),(794051/1000000)), ((308211/500000),(194247/250000)), ((53857/250000),(353871/1000000)), ((208637/1000000),(100103/250000)), ((538239/1000000),(723659/1000000)), ((25793/40000),(809529/1000000)), ((447597/500000),1), ((325131/1000000),(486913/1000000)), ((165853/500000),(540969/1000000)), ((56911/62500),1)]
def cutGroup8 : List Cut := [⟨24,4,false,(794051/1000000)⟩, ⟨26,1,true,(53857/250000)⟩, ⟨29,5,true,(308211/500000)⟩, ⟨30,0,true,(45011/200000)⟩, ⟨1,11,true,(325131/1000000)⟩, ⟨2,2,true,(329663/500000)⟩, ⟨3,0,false,(212813/500000)⟩, ⟨4,1,false,(358113/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((45011/200000),(212813/500000)), ((53857/250000),(358113/1000000)), ((329663/500000),(38809/50000)), ((598119/1000000),(11199/15625)), ((615359/1000000),(794051/1000000)), ((308211/500000),(194247/250000)), ((53857/250000),(353871/1000000)), ((208637/1000000),(100103/250000)), ((538239/1000000),(723659/1000000)), ((25793/40000),(809529/1000000)), ((934443/1000000),1), ((325131/1000000),(93531/200000)), ((350741/1000000),(515051/1000000)), ((56911/62500),1)]
def cutGroup9 : List Cut := [⟨5,12,true,(350741/1000000)⟩, ⟨6,2,false,(38809/50000)⟩, ⟨6,3,true,(598119/1000000)⟩, ⟨6,10,true,(934443/1000000)⟩, ⟨6,11,false,(93531/200000)⟩, ⟨7,3,false,(11199/15625)⟩, ⟨8,4,true,(615359/1000000)⟩, ⟨8,12,false,(515051/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((45011/200000),(212813/500000)), ((53857/250000),(358113/1000000)), ((329663/500000),(38809/50000)), ((598119/1000000),(713021/1000000)), ((615359/1000000),(794051/1000000)), ((308211/500000),(705727/1000000)), ((53857/250000),(353871/1000000)), ((121133/500000),(97509/250000)), ((555677/1000000),(723659/1000000)), ((43511/62500),(158043/200000)), ((934443/1000000),1), ((325131/1000000),(93531/200000)), ((350741/1000000),(515051/1000000)), ((239173/250000),1)]
def cutGroup10 : List Cut := [⟨9,3,false,(713021/1000000)⟩, ⟨9,5,false,(705727/1000000)⟩, ⟨9,13,true,(239173/250000)⟩, ⟨31,7,false,(97509/250000)⟩, ⟨12,9,false,(158043/200000)⟩, ⟨13,8,true,(555677/1000000)⟩, ⟨14,9,true,(43511/62500)⟩, ⟨15,7,true,(121133/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((262759/1000000),(212813/500000)), ((237539/1000000),(358113/1000000)), ((329663/500000),(38809/50000)), ((598119/1000000),(713021/1000000)), ((615359/1000000),(152873/200000)), ((308211/500000),(705727/1000000)), ((24113/100000),(319649/1000000)), ((121133/500000),(347499/1000000)), ((555677/1000000),(348651/500000)), ((43511/62500),(392093/500000)), ((934443/1000000),1), ((325131/1000000),(93531/200000)), ((350741/1000000),(515051/1000000)), ((239173/250000),1)]
def cutGroup11 : List Cut := [⟨16,0,true,(262759/1000000)⟩, ⟨16,7,false,(347499/1000000)⟩, ⟨17,6,true,(24113/100000)⟩, ⟨18,1,true,(237539/1000000)⟩, ⟨18,6,false,(319649/1000000)⟩, ⟨19,8,false,(348651/500000)⟩, ⟨32,9,false,(392093/500000)⟩, ⟨20,4,false,(152873/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((262759/1000000),(87381/250000)), ((24113/100000),(358113/1000000)), ((329663/500000),(755647/1000000)), ((598119/1000000),(705727/1000000)), ((615359/1000000),(755647/1000000)), ((308211/500000),(705727/1000000)), ((24113/100000),(319649/1000000)), ((121133/500000),(347499/1000000)), ((18549/31250),(348651/500000)), ((43511/62500),(392093/500000)), ((934443/1000000),1), ((325131/1000000),(432739/1000000)), ((350741/1000000),(256597/500000)), ((239173/250000),1)]
def cutGroup12 : List Cut := [⟨20,8,true,(18549/31250)⟩, ⟨33,3,false,(705727/1000000)⟩, ⟨23,2,false,(755647/1000000)⟩, ⟨23,11,false,(432739/1000000)⟩, ⟨24,4,false,(755647/1000000)⟩, ⟨25,12,false,(256597/500000)⟩, ⟨26,1,true,(24113/100000)⟩, ⟨29,0,false,(87381/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨29,1,false,(320753/1000000)⟩, ⟨29,2,true,(726001/1000000)⟩, ⟨29,5,true,(16951/25000)⟩, ⟨34,3,false,(682439/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  exact coordinate_bounds p hbox hs hstate73


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-114783990071/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((605413/156250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-11450970467/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-12384000473/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-132950274453/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-34332391249/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-6071981457/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((17055696571/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1017089951/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-133987933717/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-264288811729/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-55045194977/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-183952007821/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-64587808211/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-304994332271/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-349639104443/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-181994615137/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-13562003909/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-98032357361/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-2382592831/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-179015212721/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (8,9,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (8,9,7) false) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,7) false hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (4,8,9)) (sg := false) (ps := [7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
          [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((252803781249/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (8,9,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨38, false, (82481033021/200000000000)⟩, ⟨29, false, (97003937021/250000000000)⟩, ⟨28, false, (75243092179/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (133987933717/1000000000000)⟩, ⟨89, true, (262329224357/500000000000)⟩, ⟨69, true, (12384000473/100000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (415947497/3906250000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (0,3,8) true (82481033021/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((82481033021/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (97003937021/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((97003937021/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (75243092179/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((75243092179/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (133987933717/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-133987933717/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (262329224357/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-262329224357/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (12384000473/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-12384000473/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,3) true (415947497/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 false
              [(1,[0, 1]), (-1,[0, 2])] ((-415947497/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,6,8⟩
def clause : Clause := [[(-1,[23, 68]), (1,[26, 38]), (-1,[28, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,6,8,9⟩
def clause : Clause := [[(-1,[26, 89]), (1,[28, 69]), (-1,[29, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause]
theorem clauses_hold (_p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 7, 4], ⟨28, true, (319987/1000000)⟩⟩, ⟨.polynomial 1, [10, 7, 4], ⟨29, true, (3873/12500)⟩⟩, ⟨.polynomial 1, [3, 11, 5], ⟨69, false, (6313/31250)⟩⟩, ⟨.polynomial 2, [13, 10, 2, 11, 3], ⟨26, true, (96171/1000000)⟩⟩, ⟨.polynomial 3, [0, 9, 2, 11, 1], ⟨28, true, (98101/250000)⟩⟩]
def state0 : List Endpoint := [⟨28, true, (98101/250000)⟩, ⟨26, true, (96171/1000000)⟩, ⟨69, false, (6313/31250)⟩, ⟨29, true, (3873/12500)⟩, ⟨28, true, (319987/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (0,2,8))
    (l := 0) (u := 7) (low := (98101/250000)) (high := (75243092179/200000000000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmppm
