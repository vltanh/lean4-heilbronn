module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmmm

/-! The scalar contradiction of the CR/SH route Rpmmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmmm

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (3,5,7) true, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23221749806783/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((37542149706123/552200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11058200993/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((42139779/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((8921862503/110440000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((18039368579/552200000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6719298502417/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht15 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (3,9,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb22 := (Bracket.fact (3,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (8,1,6) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (3,5,7) true) :=
    Plucker.infer_sound (p := ⟨3,0,5,7,9⟩) ht23
      (by decide : Plucker.infer ⟨3,0,5,7,9⟩ tb23 = some (Bracket.fact (3,5,7) true))
  let tb24 := (Bracket.fact (3,5,7) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52603973147/63001000000)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104610177/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨39, true, (279/1000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (52603973147/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52603973147/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (339164243651/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((339164243651/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (143376897/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((143376897/251000000))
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
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (104610177/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((104610177/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (107623103/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-107623103/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3614690555309/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3614690555309/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (265835756349/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-265835756349/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(-1,[25, 578]), (1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 5 1 7
def clause : Clause := [[(-1,[125, 78]), (-1,[157, 28]), (1,[127, 58]), (-1,[257, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 7 8
def clause : Clause := [[(1,[37, 258]), (-1,[378, 25]), (-1,[78, 235]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 7 8 9
def clause : Clause := [[(-1,[78, 259]), (-1,[789, 25]), (-1,[89, 257]), (1,[79, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(-1,[347, 259]), (1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(-1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (1,[179, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 5 7 8
def clause : Clause := [[(-1,[257, 389]), (1,[578, 239]), (-1,[278, 359]), (-1,[258, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 5 1 7 8 9
def clause : Clause := [[(-1,[178, 459]), (-1,[789, 145]), (1,[189, 457]), (-1,[179, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 5 8 9
def clause : Clause := [[(-1,[258, 679]), (-1,[589, 267]), (1,[289, 567]), (-1,[259, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (-1,[127, 489]), (1,[247, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 2 5 1 7
def clause : Clause := [[(-1,[125, 789]), (1,[157, 289]), (-1,[127, 589]), (-1,[257, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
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
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,2,1,7,8⟩
def clause : Clause := [[(-1,[125, 578]), (-1,[257, 158]), (1,[258, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (-1,[268, 578]), (1,[278, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 5 4 1 6 8
def clause : Clause := [[(1,[146, 258]), (-1,[168, 245]), (-1,[468, 125]), (-1,[148, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(1,[67, 689]), (-1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,2,3,8⟩
def clause : Clause := [[(-1,[27, 378]), (1,[37, 278]), (-1,[78, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 7 8 0 2 4 6
def clause : Clause := [[(-1,[24, 678]), (-1,[246, 78]), (1,[46, 278]), (-1,[26, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(-1,[27, 578]), (1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,5,6,7,8⟩
def clause : Clause := [[(1,[569, 789]), (-1,[579, 689]), (-1,[589, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 6 9 0 2 5 7
def clause : Clause := [[(-1,[25, 679]), (-1,[257, 69]), (1,[57, 269]), (-1,[27, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by simpa [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 55, 36], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 1, [82, 55, 80, 63, 14], ⟨28, true, (52779/500000)⟩⟩, ⟨.polynomial 2, [62, 50, 61, 51, 16], ⟨146, true, (24467/200000)⟩⟩, ⟨.polynomial 3, [63, 38, 61, 40, 13], ⟨148, true, (43009/250000)⟩⟩, ⟨.polynomial 4, [83, 30, 77, 59, 13], ⟨57, true, (94699/1000000)⟩⟩, ⟨.polynomial 5, [78, 39, 77, 40, 23], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [63, 41, 60, 43, 16], ⟨158, true, (78977/250000)⟩⟩, ⟨.polynomial 7, [64, 1, 61, 34, 8], ⟨259, true, (55281/500000)⟩⟩]
def state0 : List Endpoint := [⟨259, true, (55281/500000)⟩, ⟨158, true, (78977/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨57, true, (94699/1000000)⟩, ⟨148, true, (43009/250000)⟩, ⟨146, true, (24467/200000)⟩, ⟨28, true, (52779/500000)⟩, ⟨247, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 40, 78, 4, 8], ⟨14, true, (17/125)⟩⟩, ⟨.polynomial 9, [7, 47, 75, 71, 16], ⟨38, true, (107237/1000000)⟩⟩, ⟨.polynomial 10, [83, 34, 79, 3, 26], ⟨568, true, (124731/1000000)⟩⟩, ⟨.polynomial 11, [69, 5, 61, 46, 20], ⟨489, true, (28039/250000)⟩⟩, ⟨.polynomial 12, [82, 6, 78, 39, 12], ⟨59, true, (21567/200000)⟩⟩, ⟨.polynomial 13, [53, 0, 51, 8, 52, 86, 33], ⟨789, true, (27621/200000)⟩⟩, ⟨.polynomial 14, [71, 83, 43, 12, 70, 85, 31], ⟨126, true, (9387/62500)⟩⟩, ⟨.polynomial 15, [72, 82, 43, 13, 70, 86, 32], ⟨127, true, (2483/20000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (2483/20000)⟩, ⟨126, true, (9387/62500)⟩, ⟨789, true, (27621/200000)⟩, ⟨59, true, (21567/200000)⟩, ⟨489, true, (28039/250000)⟩, ⟨568, true, (124731/1000000)⟩, ⟨38, true, (107237/1000000)⟩, ⟨14, true, (17/125)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 95, 83, 80, 6, 71, 25], ⟨37, true, (9877/62500)⟩⟩, ⟨.polynomial 17, [41, 96, 86, 74, 88, 73, 26], ⟨16, true, (139557/1000000)⟩⟩, ⟨.polynomial 18, [85, 10, 4, 97, 84, 73, 27], ⟨79, true, (28017/200000)⟩⟩, ⟨.polynomial 19, [68, 74, 52, 83, 66, 76, 29], ⟨137, true, (20127/100000)⟩⟩, ⟨.polynomial 20, [67, 12, 59, 81, 65, 75, 33], ⟨479, true, (109883/1000000)⟩⟩, ⟨.polynomial 21, [61, 13, 59, 76, 60, 75, 34], ⟨789, true, (161139/1000000)⟩⟩, ⟨.polynomial 22, [55, 76, 52, 79, 18, 77, 32], ⟨178, true, (152017/1000000)⟩⟩, ⟨.polynomial 23, [0, 15, 1, 80, 46, 78, 32], ⟨179, true, (101207/1000000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (101207/1000000)⟩, ⟨178, true, (152017/1000000)⟩, ⟨789, true, (161139/1000000)⟩, ⟨479, true, (109883/1000000)⟩, ⟨137, true, (20127/100000)⟩, ⟨79, true, (28017/200000)⟩, ⟨16, true, (139557/1000000)⟩, ⟨37, true, (9877/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 67, 57, 87, 8, 72, 23], ⟨136, true, (30287/250000)⟩⟩, ⟨.polynomial 25, [98, 64, 19, 8, 12, 65, 40], ⟨357, true, (63543/500000)⟩⟩, ⟨.polynomial 26, [81, 64, 77, 70, 80, 65, 37], ⟨578, true, (154631/1000000)⟩⟩, ⟨.polynomial 27, [4, 61, 5, 64, 3, 62, 27], ⟨457, true, (49643/500000)⟩⟩, ⟨.polynomial 28, [67, 19, 9, 77, 102, 61, 30], ⟨37, true, (175989/1000000)⟩⟩, ⟨.polynomial 29, [93, 62, 3, 89, 84, 78, 32], ⟨237, true, (212989/1000000)⟩⟩, ⟨.polynomial 30, [85, 62, 55, 90, 22, 63, 33], ⟨279, true, (134961/1000000)⟩⟩, ⟨.polynomial 31, [52, 91, 0, 28, 83, 64, 33], ⟨267, true, (37157/250000)⟩⟩]
def state3 : List Endpoint := [⟨267, true, (37157/250000)⟩, ⟨279, true, (134961/1000000)⟩, ⟨237, true, (212989/1000000)⟩, ⟨37, true, (175989/1000000)⟩, ⟨457, true, (49643/500000)⟩, ⟨578, true, (154631/1000000)⟩, ⟨357, true, (63543/500000)⟩, ⟨136, true, (30287/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [57, 81, 71, 69, 76, 65, 34], ⟨357, true, (132843/1000000)⟩⟩, ⟨.polynomial 33, [104, 12, 99, 66, 103, 63, 33], ⟨47, true, (18813/125000)⟩⟩, ⟨.polynomial 34, [114, 23, 93, 107, 111, 69, 43], ⟨46, true, (55539/500000)⟩⟩, ⟨.polynomial 35, [56, 106, 16, 59, 103, 12, 35], ⟨67, true, (117953/1000000)⟩⟩, ⟨.polynomial 36, [90, 57, 30, 4, 28, 58, 43], ⟨567, true, (51677/500000)⟩⟩, ⟨.polynomial 37, [116, 15, 92, 103, 113, 31, 44], ⟨57, true, (114429/1000000)⟩⟩, ⟨.polynomial 38, [98, 16, 71, 88, 22, 26, 38], ⟨247, true, (216333/1000000)⟩⟩, ⟨.polynomial 38, [99, 17, 72, 89, 23, 27, 38], ⟨189, true, (296171/1000000)⟩⟩]
def state4 : List Endpoint := [⟨189, true, (296171/1000000)⟩, ⟨247, true, (216333/1000000)⟩, ⟨57, true, (114429/1000000)⟩, ⟨567, true, (51677/500000)⟩, ⟨67, true, (117953/1000000)⟩, ⟨46, true, (55539/500000)⟩, ⟨47, true, (18813/125000)⟩, ⟨357, true, (132843/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨189, true, (296171/1000000)⟩, ⟨247, true, (216333/1000000)⟩, ⟨57, true, (114429/1000000)⟩, ⟨567, true, (51677/500000)⟩, ⟨67, true, (117953/1000000)⟩, ⟨46, true, (55539/500000)⟩, ⟨47, true, (18813/125000)⟩, ⟨357, true, (132843/1000000)⟩, ⟨267, true, (37157/250000)⟩, ⟨279, true, (134961/1000000)⟩, ⟨237, true, (212989/1000000)⟩, ⟨37, true, (175989/1000000)⟩, ⟨457, true, (49643/500000)⟩, ⟨578, true, (154631/1000000)⟩, ⟨136, true, (30287/250000)⟩, ⟨179, true, (101207/1000000)⟩, ⟨178, true, (152017/1000000)⟩, ⟨789, true, (161139/1000000)⟩, ⟨479, true, (109883/1000000)⟩, ⟨137, true, (20127/100000)⟩, ⟨79, true, (28017/200000)⟩, ⟨16, true, (139557/1000000)⟩, ⟨127, true, (2483/20000)⟩, ⟨126, true, (9387/62500)⟩, ⟨59, true, (21567/200000)⟩, ⟨489, true, (28039/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨28, true, (52779/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104610177/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 34, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 71, 73, 74, 75, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 93, 94, 95, 97, 98, 99, 100, 102, 105, 106, 109, 110, 113, 115, 116, 118, 119, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [70, 17, 22, 26, 69, 0, 34], ⟨157, true, (94587/1000000)⟩⟩, ⟨.polynomial 40, [7, 3, 13], ⟨45, true, (364219/1000000)⟩⟩, ⟨.polynomial 41, [7, 79, 55], ⟨48, true, (148539/500000)⟩⟩, ⟨.polynomial 42, [5, 7, 6], ⟨56, true, (41967/125000)⟩⟩, ⟨.polynomial 43, [25, 81, 54], ⟨18, true, (325557/1000000)⟩⟩, ⟨.polynomial 44, [9, 82, 54], ⟨78, true, (303953/1000000)⟩⟩, ⟨.polynomial 45, [10, 26, 54], ⟨69, true, (175519/500000)⟩⟩, ⟨.polynomial 46, [27, 49, 24], ⟨78, false, (575271/1000000)⟩⟩]
def state5 : List Endpoint := [⟨78, false, (575271/1000000)⟩, ⟨69, true, (175519/500000)⟩, ⟨78, true, (303953/1000000)⟩, ⟨18, true, (325557/1000000)⟩, ⟨56, true, (41967/125000)⟩, ⟨48, true, (148539/500000)⟩, ⟨45, true, (364219/1000000)⟩, ⟨157, true, (94587/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [48, 18, 77], ⟨357, false, (447/1000)⟩⟩, ⟨.polynomial 48, [19, 18, 66], ⟨239, true, (8819/20000)⟩⟩, ⟨.polynomial 49, [11, 79, 22], ⟨245, true, (408619/1000000)⟩⟩, ⟨.polynomial 50, [12, 20, 29], ⟨249, true, (461177/1000000)⟩⟩, ⟨.polynomial 51, [81, 20, 15], ⟨256, true, (172491/500000)⟩⟩, ⟨.polynomial 52, [36, 80, 63], ⟨128, true, (5253/15625)⟩⟩, ⟨.polynomial 53, [22, 81, 63], ⟨278, true, (83657/250000)⟩⟩, ⟨.polynomial 54, [23, 24, 63], ⟨269, true, (376589/1000000)⟩⟩]
def state6 : List Endpoint := [⟨269, true, (376589/1000000)⟩, ⟨278, true, (83657/250000)⟩, ⟨128, true, (5253/15625)⟩, ⟨256, true, (172491/500000)⟩, ⟨249, true, (461177/1000000)⟩, ⟨245, true, (408619/1000000)⟩, ⟨239, true, (8819/20000)⟩, ⟨357, false, (447/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [23, 35, 15], ⟨135, true, (4287/10000)⟩⟩, ⟨.polynomial 56, [29, 71, 16], ⟨145, true, (286873/1000000)⟩⟩, ⟨.polynomial 57, [72, 36, 33], ⟨149, true, (30409/100000)⟩⟩, ⟨.polynomial 58, [18, 32, 35], ⟨158, true, (80247/200000)⟩⟩, ⟨.polynomial 59, [36, 35, 37], ⟨189, true, (414363/1000000)⟩⟩, ⟨.polynomial 60, [79, 12], ⟨358, true, (15709/100000)⟩⟩, ⟨.polynomial 61, [97], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 62, [5], ⟨134, false, (713127/1000000)⟩⟩]
def state7 : List Endpoint := [⟨134, false, (713127/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (15709/100000)⟩, ⟨189, true, (414363/1000000)⟩, ⟨158, true, (80247/200000)⟩, ⟨149, true, (30409/100000)⟩, ⟨145, true, (286873/1000000)⟩, ⟨135, true, (4287/10000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [7], ⟨345, false, (5713/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [71, 82, 45, 36, 104, 3, 51], ⟨578, true, (179731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 0, 20, 28, 104, 78, 5], ⟨179, true, (67477/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [70, 77, 104, 48, 105, 69], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,5, false⟩, [71, 78, 105, 49, 111, 98, 64], ⟨256, false, (579819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [72, 79, 106, 50, 27, 11, 85], ⟨456, true, (75221/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [73, 80, 107, 51, 109, 10], ⟨568, true, (13527/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 79, 51, 35, 110, 0, 57], ⟨578, true, (196693/1000000)⟩⟩]
def state8 : List Endpoint := [⟨578, true, (196693/1000000)⟩, ⟨568, true, (13527/100000)⟩, ⟨456, true, (75221/500000)⟩, ⟨256, false, (579819/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨179, true, (67477/500000)⟩, ⟨578, true, (179731/1000000)⟩, ⟨345, false, (5713/10000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [24, 81, 109, 36, 111, 0], ⟨568, true, (17999/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [25, 82, 110, 37, 109, 50], ⟨689, true, (34561/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 0, 27, 111, 119, 108, 24], ⟨236, true, (129919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [77, 1, 28, 112, 115, 69], ⟨269, false, (314663/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [77, 100, 108, 1, 58, 55, 90], ⟨167, true, (22529/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [8, 40, 45, 106, 108, 93, 90], ⟨478, true, (63077/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [74, 5, 105, 25, 108, 24], ⟨126, true, (83597/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [75, 7, 24, 108, 119, 63, 115], ⟨79, true, (84707/500000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (84707/500000)⟩, ⟨126, true, (83597/500000)⟩, ⟨478, true, (63077/500000)⟩, ⟨167, true, (22529/200000)⟩, ⟨269, false, (314663/500000)⟩, ⟨236, true, (129919/1000000)⟩, ⟨689, true, (34561/250000)⟩, ⟨568, true, (17999/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [76, 8, 25, 109, 77, 111], ⟨247, false, (210467/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,1, true⟩, [77, 9, 26, 110, 111, 27], ⟨127, true, (70821/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [78, 10, 27, 111, 78], ⟨278, false, (549637/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [79, 11, 28, 112, 84, 18, 105], ⟨347, false, (270599/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,1, false⟩, [80, 12, 29, 113, 114, 24], ⟨157, true, (52909/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [80, 95, 112, 6, 46, 99, 7], ⟨467, true, (22667/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [81, 96, 113, 7, 34, 27, 71], ⟨469, true, (17229/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [11, 95, 56, 55, 36, 17, 102], ⟨457, true, (151959/1000000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (151959/1000000)⟩, ⟨469, true, (17229/100000)⟩, ⟨467, true, (22667/200000)⟩, ⟨157, true, (52909/500000)⟩, ⟨347, false, (270599/500000)⟩, ⟨278, false, (549637/1000000)⟩, ⟨127, true, (70821/500000)⟩, ⟨247, false, (210467/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨457, true, (151959/1000000)⟩, ⟨469, true, (17229/100000)⟩, ⟨467, true, (22667/200000)⟩, ⟨157, true, (52909/500000)⟩, ⟨347, false, (270599/500000)⟩, ⟨278, false, (549637/1000000)⟩, ⟨127, true, (70821/500000)⟩, ⟨247, false, (210467/500000)⟩, ⟨79, true, (84707/500000)⟩, ⟨478, true, (63077/500000)⟩, ⟨167, true, (22529/200000)⟩, ⟨269, false, (314663/500000)⟩, ⟨236, true, (129919/1000000)⟩, ⟨568, true, (17999/125000)⟩, ⟨179, true, (67477/500000)⟩, ⟨134, false, (713127/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨269, true, (376589/1000000)⟩, ⟨256, true, (172491/500000)⟩, ⟨239, true, (8819/20000)⟩, ⟨18, true, (325557/1000000)⟩, ⟨56, true, (41967/125000)⟩, ⟨48, true, (148539/500000)⟩, ⟨247, true, (216333/1000000)⟩, ⟨567, true, (51677/500000)⟩, ⟨46, true, (55539/500000)⟩, ⟨47, true, (18813/125000)⟩, ⟨357, true, (132843/1000000)⟩, ⟨267, true, (37157/250000)⟩, ⟨279, true, (134961/1000000)⟩, ⟨136, true, (30287/250000)⟩, ⟨178, true, (152017/1000000)⟩, ⟨789, true, (161139/1000000)⟩, ⟨479, true, (109883/1000000)⟩, ⟨137, true, (20127/100000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨28, true, (52779/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104610177/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 21, 24, 25, 32, 35, 38, 43, 44, 45, 49, 51, 53, 54, 55, 56, 57, 62, 64, 65, 66, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [11, 55, 29, 28, 74, 13, 35], ⟨578, true, (201087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [6, 57, 74, 29, 75, 0], ⟨568, true, (151451/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 8,9, false⟩, [7, 58, 75, 30, 74, 34], ⟨689, true, (144691/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 0, 20, 76, 90, 23, 86], ⟨16, true, (192919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [8, 6, 71, 74, 94, 93, 90], ⟨26, true, (26157/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 7, 72, 75, 21, 84, 11], ⟨126, true, (221573/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [47, 63, 72, 36, 75, 67, 15], ⟨467, true, (12389/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [46, 10, 68, 7, 96, 95, 94], ⟨27, true, (116553/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (116553/1000000)⟩, ⟨467, true, (12389/100000)⟩, ⟨126, true, (221573/1000000)⟩, ⟨26, true, (26157/250000)⟩, ⟨16, true, (192919/1000000)⟩, ⟨689, true, (144691/1000000)⟩, ⟨568, true, (151451/1000000)⟩, ⟨578, true, (201087/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 11, 69, 8, 33, 29, 4], ⟨67, true, (6777/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 12, 70, 9, 31, 93, 29], ⟨78, true, (92319/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [49, 13, 71, 10, 88, 28, 4], ⟨267, true, (42057/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 14, 72, 11, 71, 9, 68], ⟨678, true, (25629/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [50, 26, 45, 73, 93, 28, 31], ⟨237, true, (152933/500000)⟩⟩, ⟨.polynomial 64, [39, 21, 46], ⟨49, true, (429801/1000000)⟩⟩, ⟨.polynomial 65, [10, 96, 71], ⟨18, true, (378919/1000000)⟩⟩, ⟨.polynomial 66, [6, 23, 70], ⟨69, true, (431839/1000000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (431839/1000000)⟩, ⟨18, true, (378919/1000000)⟩, ⟨49, true, (429801/1000000)⟩, ⟨237, true, (152933/500000)⟩, ⟨678, true, (25629/250000)⟩, ⟨267, true, (42057/250000)⟩, ⟨78, true, (92319/250000)⟩, ⟨67, true, (6777/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [6, 24, 48], ⟨89, true, (699829/1000000)⟩⟩, ⟨.polynomial 67, [67, 25, 49], ⟨78, false, (272971/500000)⟩⟩, ⟨.polynomial 68, [30, 96, 88], ⟨234, true, (315919/1000000)⟩⟩, ⟨.polynomial 69, [6, 94, 46], ⟨235, true, (531709/1000000)⟩⟩, ⟨.polynomial 0, [43, 95, 20], ⟨245, true, (115323/250000)⟩⟩, ⟨.polynomial 70, [96, 10, 45], ⟨256, true, (182291/500000)⟩⟩, ⟨.polynomial 71, [66, 97, 21], ⟨278, false, (545243/1000000)⟩⟩, ⟨.polynomial 72, [12, 52, 78], ⟨269, true, (396189/1000000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (396189/1000000)⟩, ⟨278, false, (545243/1000000)⟩, ⟨256, true, (182291/500000)⟩, ⟨245, true, (115323/250000)⟩, ⟨235, true, (531709/1000000)⟩, ⟨234, true, (315919/1000000)⟩, ⟨78, false, (272971/500000)⟩, ⟨89, true, (699829/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [94, 91, 17], ⟨347, true, (30989/100000)⟩⟩, ⟨.polynomial 74, [95, 90, 26], ⟨349, true, (35829/100000)⟩⟩, ⟨.polynomial 75, [60, 90, 40], ⟨139, true, (53653/125000)⟩⟩, ⟨.polynomial 76, [94, 93, 15], ⟨378, true, (72129/250000)⟩⟩, ⟨.polynomial 77, [94, 93, 25], ⟨389, true, (330691/1000000)⟩⟩, ⟨.polynomial 78, [29, 90, 32], ⟨145, true, (350777/1000000)⟩⟩, ⟨.polynomial 79, [91, 63, 44], ⟨149, true, (337837/1000000)⟩⟩, ⟨.polynomial 80, [34, 30, 62], ⟨158, true, (229461/500000)⟩⟩]
def state14 : List Endpoint := [⟨158, true, (229461/500000)⟩, ⟨149, true, (337837/1000000)⟩, ⟨145, true, (350777/1000000)⟩, ⟨389, true, (330691/1000000)⟩, ⟨378, true, (72129/250000)⟩, ⟨139, true, (53653/125000)⟩, ⟨349, true, (35829/100000)⟩, ⟨347, true, (30989/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨158, true, (229461/500000)⟩, ⟨149, true, (337837/1000000)⟩, ⟨145, true, (350777/1000000)⟩, ⟨389, true, (330691/1000000)⟩, ⟨378, true, (72129/250000)⟩, ⟨139, true, (53653/125000)⟩, ⟨349, true, (35829/100000)⟩, ⟨347, true, (30989/100000)⟩, ⟨269, true, (396189/1000000)⟩, ⟨278, false, (545243/1000000)⟩, ⟨256, true, (182291/500000)⟩, ⟨245, true, (115323/250000)⟩, ⟨235, true, (531709/1000000)⟩, ⟨234, true, (315919/1000000)⟩, ⟨78, false, (272971/500000)⟩, ⟨89, true, (699829/1000000)⟩, ⟨69, true, (431839/1000000)⟩, ⟨18, true, (378919/1000000)⟩, ⟨49, true, (429801/1000000)⟩, ⟨237, true, (152933/500000)⟩, ⟨678, true, (25629/250000)⟩, ⟨78, true, (92319/250000)⟩, ⟨27, true, (116553/1000000)⟩, ⟨467, true, (12389/100000)⟩, ⟨26, true, (26157/250000)⟩, ⟨578, true, (201087/1000000)⟩, ⟨457, true, (151959/1000000)⟩, ⟨247, false, (210467/500000)⟩, ⟨79, true, (84707/500000)⟩, ⟨478, true, (63077/500000)⟩, ⟨167, true, (22529/200000)⟩, ⟨236, true, (129919/1000000)⟩, ⟨179, true, (67477/500000)⟩, ⟨134, false, (713127/1000000)⟩, ⟨48, true, (148539/500000)⟩, ⟨178, true, (152017/1000000)⟩, ⟨789, true, (161139/1000000)⟩, ⟨28, true, (52779/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104610177/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 31, 32, 39, 40, 41, 42, 44, 46, 47, 54, 63, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 120, 121, 122] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [30, 32, 56], ⟨169, true, (340599/1000000)⟩⟩, ⟨.polynomial 82, [36, 33, 37], ⟨189, true, (44811/100000)⟩⟩, ⟨.polynomial 83, [15, 63, 80, 9, 35], ⟨247, true, (11607/50000)⟩⟩, ⟨.polynomial 3, [81, 66, 79, 5, 49], ⟨148, true, (201059/1000000)⟩⟩, ⟨.polynomial 4, [89, 29, 86, 78, 49], ⟨57, true, (11539/100000)⟩⟩, ⟨.polynomial 84, [16, 64, 80, 67, 45], ⟨259, true, (29433/250000)⟩⟩, ⟨.polynomial 85, [79, 68, 0, 69, 52], ⟨589, true, (109407/1000000)⟩⟩, ⟨.polynomial 86, [82, 32, 81, 7, 52], ⟨157, true, (113581/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (113581/1000000)⟩, ⟨589, true, (109407/1000000)⟩, ⟨259, true, (29433/250000)⟩, ⟨57, true, (11539/100000)⟩, ⟨148, true, (201059/1000000)⟩, ⟨247, true, (11607/50000)⟩, ⟨189, true, (44811/100000)⟩, ⟨169, true, (340599/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 87, [88, 44, 23, 28, 22], ⟨689, true, (79431/500000)⟩⟩, ⟨.polynomial 11, [85, 2, 80, 72, 54], ⟨489, true, (7079/62500)⟩⟩, ⟨.polynomial 88, [83, 30, 82, 35, 19], ⟨568, true, (164783/1000000)⟩⟩, ⟨.polynomial 12, [92, 4, 26, 70, 49], ⟨59, true, (10907/100000)⟩⟩, ⟨.polynomial 89, [18, 71, 17, 74, 51], ⟨359, true, (130643/1000000)⟩⟩, ⟨.polynomial 15, [88, 34, 5, 50, 87, 30, 66], ⟨127, true, (164199/1000000)⟩⟩, ⟨.polynomial 90, [71, 32, 74, 95, 10, 30, 65], ⟨146, true, (154531/1000000)⟩⟩, ⟨.polynomial 17, [72, 100, 95, 90, 32, 25, 60], ⟨16, true, (211407/1000000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (211407/1000000)⟩, ⟨146, true, (154531/1000000)⟩, ⟨127, true, (164199/1000000)⟩, ⟨359, true, (130643/1000000)⟩, ⟨59, true, (10907/100000)⟩, ⟨568, true, (164783/1000000)⟩, ⟨489, true, (7079/62500)⟩, ⟨689, true, (79431/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [86, 90, 77, 28, 23, 91, 62], ⟨137, true, (247053/1000000)⟩⟩, ⟨.polynomial 20, [24, 11, 81, 28, 23, 91, 66], ⟨479, true, (149677/1000000)⟩⟩, ⟨.polynomial 21, [22, 12, 21, 92, 82, 91, 67], ⟨789, true, (171667/1000000)⟩⟩, ⟨.polynomial 91, [4, 93, 42, 94, 80, 29, 65], ⟨167, true, (5849/50000)⟩⟩, ⟨.polynomial 92, [77, 31, 80, 95, 16, 30, 65], ⟨146, true, (167459/1000000)⟩⟩, ⟨.polynomial 22, [82, 94, 50, 96, 17, 95, 67], ⟨178, true, (16851/100000)⟩⟩, ⟨.polynomial 93, [39, 30, 20, 46, 103, 94, 73], ⟨126, true, (58659/250000)⟩⟩, ⟨.polynomial 24, [101, 90, 84, 54, 9, 92, 50], ⟨136, true, (8103/50000)⟩⟩]
def state17 : List Endpoint := [⟨136, true, (8103/50000)⟩, ⟨126, true, (58659/250000)⟩, ⟨178, true, (16851/100000)⟩, ⟨146, true, (167459/1000000)⟩, ⟨167, true, (5849/50000)⟩, ⟨789, true, (171667/1000000)⟩, ⟨479, true, (149677/1000000)⟩, ⟨137, true, (247053/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [98, 25, 82, 102, 18, 85, 64], ⟨279, true, (36427/250000)⟩⟩, ⟨.polynomial 31, [81, 103, 0, 4, 33, 86, 64], ⟨267, true, (91071/500000)⟩⟩, ⟨.polynomial 32, [84, 96, 90, 28, 13, 87, 65], ⟨357, true, (30199/200000)⟩⟩, ⟨.polynomial 33, [44, 9, 42, 88, 108, 56, 65], ⟨47, true, (48381/250000)⟩⟩, ⟨.polynomial 94, [45, 86, 26, 23, 109, 53, 79], ⟨157, true, (60267/500000)⟩⟩, ⟨.polynomial 34, [115, 18, 106, 111, 53, 92, 74], ⟨46, true, (60017/500000)⟩⟩, ⟨.polynomial 95, [64, 29, 20, 14, 48, 87, 81], ⟨146, true, (47091/250000)⟩⟩, ⟨.polynomial 35, [87, 48, 59, 88, 47, 9, 69], ⟨67, true, (22421/125000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (22421/125000)⟩, ⟨146, true, (47091/250000)⟩, ⟨46, true, (60017/500000)⟩, ⟨157, true, (60267/500000)⟩, ⟨47, true, (48381/250000)⟩, ⟨357, true, (30199/200000)⟩, ⟨267, true, (91071/500000)⟩, ⟨279, true, (36427/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨67, true, (22421/125000)⟩, ⟨146, true, (47091/250000)⟩, ⟨46, true, (60017/500000)⟩, ⟨157, true, (60267/500000)⟩, ⟨47, true, (48381/250000)⟩, ⟨357, true, (30199/200000)⟩, ⟨267, true, (91071/500000)⟩, ⟨279, true, (36427/250000)⟩, ⟨136, true, (8103/50000)⟩, ⟨126, true, (58659/250000)⟩, ⟨178, true, (16851/100000)⟩, ⟨167, true, (5849/50000)⟩, ⟨789, true, (171667/1000000)⟩, ⟨479, true, (149677/1000000)⟩, ⟨137, true, (247053/1000000)⟩, ⟨16, true, (211407/1000000)⟩, ⟨127, true, (164199/1000000)⟩, ⟨359, true, (130643/1000000)⟩, ⟨59, true, (10907/100000)⟩, ⟨568, true, (164783/1000000)⟩, ⟨489, true, (7079/62500)⟩, ⟨689, true, (79431/500000)⟩, ⟨589, true, (109407/1000000)⟩, ⟨259, true, (29433/250000)⟩, ⟨247, true, (11607/50000)⟩, ⟨347, true, (30989/100000)⟩, ⟨234, true, (315919/1000000)⟩, ⟨89, true, (699829/1000000)⟩, ⟨237, true, (152933/500000)⟩, ⟨678, true, (25629/250000)⟩, ⟨27, true, (116553/1000000)⟩, ⟨467, true, (12389/100000)⟩, ⟨457, true, (151959/1000000)⟩, ⟨79, true, (84707/500000)⟩, ⟨179, true, (67477/500000)⟩, ⟨28, true, (52779/500000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (104610177/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 29, 39, 45, 47, 51, 52, 54, 55, 58, 60, 64, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [67, 52, 22, 6, 23, 29, 40], ⟨567, true, (55071/500000)⟩⟩, ⟨.polynomial 37, [80, 13, 69, 28, 31, 23, 41], ⟨57, true, (120271/1000000)⟩⟩, ⟨.polynomial 40, [6, 0, 34], ⟨45, true, (232877/500000)⟩⟩, ⟨.polynomial 41, [5, 77, 59], ⟨48, true, (153017/500000)⟩⟩, ⟨.polynomial 42, [2, 4, 3], ⟨56, true, (409781/1000000)⟩⟩, ⟨.polynomial 96, [54, 79, 24], ⟨56, false, (77339/125000)⟩⟩, ⟨.polynomial 43, [21, 80, 59], ⟨18, true, (397407/1000000)⟩⟩, ⟨.polynomial 44, [7, 81, 36], ⟨78, true, (93721/250000)⟩⟩]
def state19 : List Endpoint := [⟨78, true, (93721/250000)⟩, ⟨18, true, (397407/1000000)⟩, ⟨56, false, (77339/125000)⟩, ⟨56, true, (409781/1000000)⟩, ⟨48, true, (153017/500000)⟩, ⟨45, true, (232877/500000)⟩, ⟨57, true, (120271/1000000)⟩, ⟨567, true, (55071/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [8, 41, 60], ⟨69, true, (220891/500000)⟩⟩, ⟨.polynomial 97, [83, 56, 30], ⟨69, false, (624633/1000000)⟩⟩, ⟨.polynomial 46, [43, 57, 22], ⟨78, false, (267707/500000)⟩⟩, ⟨.polynomial 46, [3, 44, 23], ⟨89, true, (143193/200000)⟩⟩, ⟨.polynomial 46, [4, 59, 24], ⟨79, false, (41243/125000)⟩⟩, ⟨.polynomial 47, [41, 81, 18], ⟨235, true, (549861/1000000)⟩⟩, ⟨.polynomial 49, [38, 82, 46], ⟨245, true, (477099/1000000)⟩⟩, ⟨.polynomial 50, [39, 22, 28], ⟨249, true, (21101/40000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (21101/40000)⟩, ⟨245, true, (477099/1000000)⟩, ⟨235, true, (549861/1000000)⟩, ⟨79, false, (41243/125000)⟩, ⟨89, true, (143193/200000)⟩, ⟨78, false, (267707/500000)⟩, ⟨69, false, (624633/1000000)⟩, ⟨69, true, (220891/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [84, 22, 15], ⟨256, true, (96321/250000)⟩⟩, ⟨.polynomial 52, [26, 83, 70], ⟨128, true, (105159/250000)⟩⟩, ⟨.polynomial 53, [24, 84, 47], ⟨278, true, (188829/500000)⟩⟩, ⟨.polynomial 54, [25, 26, 71], ⟨269, true, (8417/20000)⟩⟩, ⟨.polynomial 98, [86, 60, 41], ⟨269, false, (624633/1000000)⟩⟩, ⟨.polynomial 99, [2, 28, 33], ⟨289, true, (695033/1000000)⟩⟩, ⟨.polynomial 99, [3, 62, 34], ⟨279, false, (32717/100000)⟩⟩, ⟨.polynomial 100, [88, 31, 24], ⟨134, true, (13857/31250)⟩⟩]
def state21 : List Endpoint := [⟨134, true, (13857/31250)⟩, ⟨279, false, (32717/100000)⟩, ⟨289, true, (695033/1000000)⟩, ⟨269, false, (624633/1000000)⟩, ⟨269, true, (8417/20000)⟩, ⟨278, true, (188829/500000)⟩, ⟨128, true, (105159/250000)⟩, ⟨256, true, (96321/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [29, 38, 27], ⟨135, true, (259291/500000)⟩⟩, ⟨.polynomial 101, [39, 85, 59], ⟨139, true, (475007/1000000)⟩⟩, ⟨.polynomial 56, [58, 83, 29], ⟨145, true, (365493/1000000)⟩⟩, ⟨.polynomial 102, [38, 61, 79], ⟨169, true, (172467/500000)⟩⟩, ⟨.polynomial 103, [0, 7], ⟨129, true, (1679/12500)⟩⟩, ⟨.polynomial 61, [55], ⟨123, true, (315919/1000000)⟩⟩, ⟨.polynomial 62, [3], ⟨134, false, (634507/1000000)⟩⟩, ⟨.polynomial 62, [7], ⟨145, false, (17393/31250)⟩⟩]
def state22 : List Endpoint := [⟨145, false, (17393/31250)⟩, ⟨134, false, (634507/1000000)⟩, ⟨123, true, (315919/1000000)⟩, ⟨129, true, (1679/12500)⟩, ⟨169, true, (172467/500000)⟩, ⟨145, true, (365493/1000000)⟩, ⟨139, true, (475007/1000000)⟩, ⟨135, true, (259291/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [7], ⟨345, false, (240709/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [27, 32, 33, 31, 29, 92, 89], ⟨478, true, (130923/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [83, 53, 108, 29, 115, 20, 107], ⟨236, true, (5659/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [83, 88, 109, 50, 32, 8, 94], ⟨456, true, (172693/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [26, 88, 69, 36, 33, 0, 94], ⟨457, true, (2658/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [27, 89, 70, 37, 113, 56, 59], ⟨578, true, (26433/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [27, 67, 112, 38, 25, 85], ⟨69, false, (613737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [28, 68, 113, 39, 116, 16, 79], ⟨269, false, (593923/1000000)⟩⟩]
def state23 : List Endpoint := [⟨269, false, (593923/1000000)⟩, ⟨69, false, (613737/1000000)⟩, ⟨578, true, (26433/125000)⟩, ⟨457, true, (2658/15625)⟩, ⟨456, true, (172693/1000000)⟩, ⟨236, true, (5659/40000)⟩, ⟨478, true, (130923/1000000)⟩, ⟨345, false, (240709/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [29, 69, 114, 40, 37, 3, 99], ⟨456, true, (35553/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [30, 70, 115, 41, 117, 3], ⟨568, true, (169611/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [31, 71, 116, 42, 30, 54], ⟨689, true, (20863/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [90, 0, 34, 117, 78, 21], ⟨268, true, (46923/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [90, 109, 115, 9, 60, 58, 101], ⟨167, true, (6237/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [90, 50, 113, 73, 16, 19, 100], ⟨179, true, (74233/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 3,1, false⟩, [89, 106, 53, 74, 16, 83], ⟨137, false, (216121/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,4, true⟩, [88, 9, 28, 115, 127, 97, 43], ⟨47, false, (91329/250000)⟩⟩]
def state24 : List Endpoint := [⟨47, false, (91329/250000)⟩, ⟨137, false, (216121/500000)⟩, ⟨179, true, (74233/500000)⟩, ⟨167, true, (6237/50000)⟩, ⟨268, true, (46923/500000)⟩, ⟨689, true, (20863/125000)⟩, ⟨568, true, (169611/1000000)⟩, ⟨456, true, (35553/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨47, false, (91329/250000)⟩, ⟨137, false, (216121/500000)⟩, ⟨179, true, (74233/500000)⟩, ⟨167, true, (6237/50000)⟩, ⟨268, true, (46923/500000)⟩, ⟨689, true, (20863/125000)⟩, ⟨568, true, (169611/1000000)⟩, ⟨456, true, (35553/200000)⟩, ⟨269, false, (593923/1000000)⟩, ⟨69, false, (613737/1000000)⟩, ⟨578, true, (26433/125000)⟩, ⟨236, true, (5659/40000)⟩, ⟨478, true, (130923/1000000)⟩, ⟨345, false, (240709/500000)⟩, ⟨145, false, (17393/31250)⟩, ⟨134, false, (634507/1000000)⟩, ⟨123, true, (315919/1000000)⟩, ⟨134, true, (13857/31250)⟩, ⟨269, true, (8417/20000)⟩, ⟨278, true, (188829/500000)⟩, ⟨128, true, (105159/250000)⟩, ⟨256, true, (96321/250000)⟩, ⟨249, true, (21101/40000)⟩, ⟨245, true, (477099/1000000)⟩, ⟨235, true, (549861/1000000)⟩, ⟨89, true, (143193/200000)⟩, ⟨18, true, (397407/1000000)⟩, ⟨56, true, (409781/1000000)⟩, ⟨48, true, (153017/500000)⟩, ⟨57, true, (120271/1000000)⟩, ⟨146, true, (47091/250000)⟩, ⟨46, true, (60017/500000)⟩, ⟨157, true, (60267/500000)⟩, ⟨47, true, (48381/250000)⟩, ⟨357, true, (30199/200000)⟩, ⟨267, true, (91071/500000)⟩, ⟨279, true, (36427/250000)⟩, ⟨136, true, (8103/50000)⟩, ⟨178, true, (16851/100000)⟩, ⟨789, true, (171667/1000000)⟩, ⟨479, true, (149677/1000000)⟩, ⟨137, true, (247053/1000000)⟩, ⟨359, true, (130643/1000000)⟩, ⟨59, true, (10907/100000)⟩, ⟨489, true, (7079/62500)⟩, ⟨589, true, (109407/1000000)⟩, ⟨247, true, (11607/50000)⟩, ⟨347, true, (30989/100000)⟩, ⟨234, true, (315919/1000000)⟩, ⟨678, true, (25629/250000)⟩, ⟨467, true, (12389/100000)⟩, ⟨28, true, (52779/500000)⟩, ⟨189, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (104610177/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 24, 28, 29, 30, 31, 32, 33, 34, 36, 41, 43, 44, 46, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 65, 66, 68, 70, 72, 73, 74, 77, 79, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,8, true⟩, [56, 10, 19, 81, 51, 63], ⟨78, false, (106391/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [57, 11, 20, 82, 91, 44, 26], ⟨79, true, (43189/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [58, 12, 21, 83, 59, 85], ⟨247, false, (408791/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,1, true⟩, [59, 13, 22, 84, 85, 23], ⟨127, true, (82211/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [60, 14, 23, 85, 60], ⟨278, false, (267433/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [61, 15, 24, 86, 65, 18, 83], ⟨347, false, (31013/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [62, 16, 25, 87, 64, 60], ⟨378, false, (117949/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 73, 43, 42, 30, 14, 79], ⟨457, true, (8697/50000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (8697/50000)⟩, ⟨378, false, (117949/250000)⟩, ⟨347, false, (31013/62500)⟩, ⟨278, false, (267433/500000)⟩, ⟨127, true, (82211/500000)⟩, ⟨247, false, (408791/1000000)⟩, ⟨79, true, (43189/250000)⟩, ⟨78, false, (106391/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [16, 74, 44, 43, 88, 14, 53], ⟨578, true, (43143/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [4, 58, 13, 44, 31, 49, 53], ⟨469, true, (49763/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [5, 59, 14, 45, 90, 1], ⟨568, true, (34173/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [66, 16, 29, 15, 102, 37, 99], ⟨16, true, (239161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [67, 51, 48, 31, 103, 38, 100], ⟨17, true, (35901/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [28, 43, 50, 92, 107, 106, 104], ⟨26, true, (110283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [8, 64, 91, 93, 30, 99, 10], ⟨126, true, (253783/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [68, 82, 91, 52, 62, 86, 27], ⟨467, true, (131139/1000000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (131139/1000000)⟩, ⟨126, true, (253783/1000000)⟩, ⟨26, true, (110283/1000000)⟩, ⟨17, true, (35901/250000)⟩, ⟨16, true, (239161/1000000)⟩, ⟨568, true, (34173/200000)⟩, ⟨469, true, (49763/250000)⟩, ⟨578, true, (43143/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,9, false⟩, [9, 65, 92, 93, 58, 84, 61], ⟨569, true, (104413/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [31, 49, 88, 9, 110, 109, 108], ⟨27, true, (59481/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 50, 89, 10, 49, 45, 6], ⟨67, true, (102839/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [33, 51, 90, 11, 47, 108, 45], ⟨78, true, (49927/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [34, 52, 91, 12, 68, 44, 36], ⟨237, true, (355009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [35, 53, 92, 13, 105, 42, 6], ⟨267, true, (96043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [36, 54, 93, 14, 105, 102, 42], ⟨278, true, (392607/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 55, 94, 15, 93, 12, 90], ⟨678, true, (10601/100000)⟩⟩]
def state27 : List Endpoint := [⟨678, true, (10601/100000)⟩, ⟨278, true, (392607/1000000)⟩, ⟨267, true, (96043/500000)⟩, ⟨237, true, (355009/1000000)⟩, ⟨78, true, (49927/125000)⟩, ⟨67, true, (102839/500000)⟩, ⟨27, true, (59481/500000)⟩, ⟨569, true, (104413/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨678, true, (10601/100000)⟩, ⟨278, true, (392607/1000000)⟩, ⟨267, true, (96043/500000)⟩, ⟨237, true, (355009/1000000)⟩, ⟨78, true, (49927/125000)⟩, ⟨67, true, (102839/500000)⟩, ⟨27, true, (59481/500000)⟩, ⟨569, true, (104413/1000000)⟩, ⟨467, true, (131139/1000000)⟩, ⟨26, true, (110283/1000000)⟩, ⟨17, true, (35901/250000)⟩, ⟨16, true, (239161/1000000)⟩, ⟨469, true, (49763/250000)⟩, ⟨578, true, (43143/200000)⟩, ⟨457, true, (8697/50000)⟩, ⟨247, false, (408791/1000000)⟩, ⟨79, true, (43189/250000)⟩, ⟨78, false, (106391/200000)⟩, ⟨47, false, (91329/250000)⟩, ⟨137, false, (216121/500000)⟩, ⟨179, true, (74233/500000)⟩, ⟨167, true, (6237/50000)⟩, ⟨689, true, (20863/125000)⟩, ⟨69, false, (613737/1000000)⟩, ⟨236, true, (5659/40000)⟩, ⟨478, true, (130923/1000000)⟩, ⟨145, false, (17393/31250)⟩, ⟨134, false, (634507/1000000)⟩, ⟨134, true, (13857/31250)⟩, ⟨48, true, (153017/500000)⟩, ⟨57, true, (120271/1000000)⟩, ⟨157, true, (60267/500000)⟩, ⟨47, true, (48381/250000)⟩, ⟨357, true, (30199/200000)⟩, ⟨279, true, (36427/250000)⟩, ⟨178, true, (16851/100000)⟩, ⟨789, true, (171667/1000000)⟩, ⟨479, true, (149677/1000000)⟩, ⟨137, true, (247053/1000000)⟩, ⟨59, true, (10907/100000)⟩, ⟨247, true, (11607/50000)⟩, ⟨28, true, (52779/500000)⟩, ⟨189, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27, 29, 33, 35, 36, 38, 39, 41, 52, 53, 56, 57, 58, 60, 62, 63, 64, 65, 67, 70, 75, 76, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 108, 109, 110, 111, 112, 115, 116, 117, 118] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 64, [32, 16, 37], ⟨49, true, (515957/1000000)⟩⟩, ⟨.polynomial 104, [31, 5, 14], ⟨58, true, (367701/500000)⟩⟩, ⟨.polynomial 65, [13, 72, 55], ⟨18, true, (425161/1000000)⟩⟩, ⟨.polynomial 66, [8, 19, 55], ⟨69, true, (235717/500000)⟩⟩, ⟨.polynomial 105, [9, 74, 4], ⟨78, true, (25293/62500)⟩⟩, ⟨.polynomial 105, [22, 75, 5], ⟨67, false, (66589/200000)⟩⟩, ⟨.polynomial 106, [53, 76, 2], ⟨689, false, (312061/1000000)⟩⟩, ⟨.polynomial 67, [2, 23, 43], ⟨89, true, (749111/1000000)⟩⟩]
def state28 : List Endpoint := [⟨89, true, (749111/1000000)⟩, ⟨689, false, (312061/1000000)⟩, ⟨67, false, (66589/200000)⟩, ⟨78, true, (25293/62500)⟩, ⟨69, true, (235717/500000)⟩, ⟨18, true, (425161/1000000)⟩, ⟨58, true, (367701/500000)⟩, ⟨49, true, (515957/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 68, [32, 75, 72], ⟨234, true, (13099/40000)⟩⟩, ⟨.polynomial 69, [12, 74, 42], ⟨235, true, (149751/250000)⟩⟩, ⟨.polynomial 0, [50, 75, 24], ⟨245, true, (12477/25000)⟩⟩, ⟨.polynomial 71, [76, 12, 24], ⟨258, true, (350661/500000)⟩⟩, ⟨.polynomial 71, [56, 77, 25], ⟨278, false, (106123/200000)⟩⟩, ⟨.polynomial 72, [15, 47, 65], ⟨269, true, (215397/500000)⟩⟩, ⟨.polynomial 107, [15, 48, 50], ⟨289, true, (354991/500000)⟩⟩, ⟨.polynomial 73, [79, 78, 23], ⟨347, true, (317139/1000000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (317139/1000000)⟩, ⟨289, true, (354991/500000)⟩, ⟨269, true, (215397/500000)⟩, ⟨278, false, (106123/200000)⟩, ⟨258, true, (350661/500000)⟩, ⟨245, true, (12477/25000)⟩, ⟨235, true, (149751/250000)⟩, ⟨234, true, (13099/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 74, [80, 77, 28], ⟨349, true, (96263/250000)⟩⟩, ⟨.polynomial 75, [55, 77, 37], ⟨139, true, (488519/1000000)⟩⟩, ⟨.polynomial 76, [81, 80, 18], ⟨378, true, (29201/100000)⟩⟩, ⟨.polynomial 77, [81, 80, 41], ⟨389, true, (44113/125000)⟩⟩, ⟨.polynomial 79, [77, 57, 40], ⟨149, true, (391143/1000000)⟩⟩, ⟨.polynomial 80, [52, 34, 56], ⟨158, true, (504759/1000000)⟩⟩, ⟨.polynomial 81, [43, 42, 74], ⟨169, true, (183103/500000)⟩⟩, ⟨.polynomial 82, [58, 43, 59], ⟨189, true, (488643/1000000)⟩⟩]
def state30 : List Endpoint := [⟨189, true, (488643/1000000)⟩, ⟨169, true, (183103/500000)⟩, ⟨158, true, (504759/1000000)⟩, ⟨149, true, (391143/1000000)⟩, ⟨389, true, (44113/125000)⟩, ⟨378, true, (29201/100000)⟩, ⟨139, true, (488519/1000000)⟩, ⟨349, true, (96263/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 108, [96, 16, 65, 95, 72], ⟨29, true, (52779/500000)⟩⟩, ⟨.polynomial 1, [100, 13, 98, 94, 71], ⟨28, true, (53231/500000)⟩⟩, ⟨.polynomial 83, [17, 83, 94, 10, 53], ⟨247, true, (267617/1000000)⟩⟩, ⟨.polynomial 4, [100, 40, 25, 92, 71], ⟨57, true, (61389/500000)⟩⟩, ⟨.polynomial 5, [26, 86, 67, 87, 78], ⟨589, true, (5691/50000)⟩⟩, ⟨.polynomial 84, [18, 84, 95, 87, 55], ⟨259, true, (15893/125000)⟩⟩, ⟨.polynomial 86, [96, 43, 95, 8, 74], ⟨157, true, (123223/1000000)⟩⟩, ⟨.polynomial 109, [101, 8, 27, 84, 24], ⟨16, true, (7801/31250)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (7801/31250)⟩, ⟨157, true, (123223/1000000)⟩, ⟨259, true, (15893/125000)⟩, ⟨589, true, (5691/50000)⟩, ⟨57, true, (61389/500000)⟩, ⟨247, true, (267617/1000000)⟩, ⟨28, true, (53231/500000)⟩, ⟨29, true, (52779/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 110, [102, 84, 28, 32, 26], ⟨689, true, (88041/500000)⟩⟩, ⟨.polynomial 111, [39, 14, 28, 36, 20], ⟨37, true, (10507/31250)⟩⟩, ⟨.polynomial 112, [52, 53, 0, 91, 18], ⟨17, false, (99827/250000)⟩⟩, ⟨.polynomial 113, [9, 2, 105, 20, 82], ⟨268, true, (96719/1000000)⟩⟩, ⟨.polynomial 114, [65, 7, 28, 95, 85], ⟨489, true, (4769/40000)⟩⟩, ⟨.polynomial 115, [35, 37, 107, 50, 54], ⟨568, true, (92133/500000)⟩⟩, ⟨.polynomial 12, [109, 9, 30, 93, 80], ⟨59, true, (29077/250000)⟩⟩, ⟨.polynomial 15, [105, 34, 8, 13, 104, 36, 88], ⟨127, true, (45243/250000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (45243/250000)⟩, ⟨59, true, (29077/250000)⟩, ⟨568, true, (92133/500000)⟩, ⟨489, true, (4769/40000)⟩, ⟨268, true, (96719/1000000)⟩, ⟨17, false, (99827/250000)⟩, ⟨37, true, (10507/31250)⟩, ⟨689, true, (88041/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (45243/250000)⟩, ⟨59, true, (29077/250000)⟩, ⟨568, true, (92133/500000)⟩, ⟨489, true, (4769/40000)⟩, ⟨268, true, (96719/1000000)⟩, ⟨17, false, (99827/250000)⟩, ⟨16, true, (7801/31250)⟩, ⟨259, true, (15893/125000)⟩, ⟨589, true, (5691/50000)⟩, ⟨57, true, (61389/500000)⟩, ⟨247, true, (267617/1000000)⟩, ⟨28, true, (53231/500000)⟩, ⟨29, true, (52779/500000)⟩, ⟨189, true, (488643/1000000)⟩, ⟨169, true, (183103/500000)⟩, ⟨149, true, (391143/1000000)⟩, ⟨389, true, (44113/125000)⟩, ⟨378, true, (29201/100000)⟩, ⟨139, true, (488519/1000000)⟩, ⟨349, true, (96263/250000)⟩, ⟨347, true, (317139/1000000)⟩, ⟨269, true, (215397/500000)⟩, ⟨278, false, (106123/200000)⟩, ⟨258, true, (350661/500000)⟩, ⟨245, true, (12477/25000)⟩, ⟨235, true, (149751/250000)⟩, ⟨89, true, (749111/1000000)⟩, ⟨78, true, (25293/62500)⟩, ⟨18, true, (425161/1000000)⟩, ⟨58, true, (367701/500000)⟩, ⟨49, true, (515957/1000000)⟩, ⟨678, true, (10601/100000)⟩, ⟨67, true, (102839/500000)⟩, ⟨27, true, (59481/500000)⟩, ⟨569, true, (104413/1000000)⟩, ⟨26, true, (110283/1000000)⟩, ⟨17, true, (35901/250000)⟩, ⟨578, true, (43143/200000)⟩, ⟨457, true, (8697/50000)⟩, ⟨247, false, (408791/1000000)⟩, ⟨69, false, (613737/1000000)⟩, ⟨236, true, (5659/40000)⟩, ⟨478, true, (130923/1000000)⟩, ⟨145, false, (17393/31250)⟩, ⟨134, false, (634507/1000000)⟩, ⟨134, true, (13857/31250)⟩, ⟨48, true, (153017/500000)⟩, ⟨789, true, (171667/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3614690555309/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 35, 37, 38, 39, 40, 45, 46, 47, 49, 50, 53, 54, 55, 63, 64, 65, 66, 67, 68, 69, 76, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 18, [27, 7, 47, 76, 26, 69, 50], ⟨79, true, (11073/62500)⟩⟩, ⟨.polynomial 19, [46, 70, 63, 26, 21, 71, 52], ⟨137, true, (16303/62500)⟩⟩, ⟨.polynomial 20, [22, 9, 67, 26, 21, 71, 54], ⟨479, true, (162747/1000000)⟩⟩, ⟨.polynomial 21, [20, 10, 19, 72, 68, 26, 55], ⟨789, true, (179511/1000000)⟩⟩, ⟨.polynomial 93, [32, 25, 17, 39, 78, 8, 57], ⟨126, true, (28071/100000)⟩⟩, ⟨.polynomial 116, [67, 46, 3, 76, 25, 0, 49], ⟨267, true, (199273/1000000)⟩⟩, ⟨.polynomial 24, [78, 73, 68, 47, 6, 74, 45], ⟨136, true, (173319/1000000)⟩⟩, ⟨.polynomial 30, [76, 22, 66, 79, 14, 69, 50], ⟨279, true, (80011/500000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (80011/500000)⟩, ⟨136, true, (173319/1000000)⟩, ⟨267, true, (199273/1000000)⟩, ⟨126, true, (28071/100000)⟩, ⟨789, true, (179511/1000000)⟩, ⟨479, true, (162747/1000000)⟩, ⟨137, true, (16303/62500)⟩, ⟨79, true, (11073/62500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [36, 5, 34, 70, 82, 50, 56], ⟨47, true, (218893/1000000)⟩⟩, ⟨.polynomial 94, [37, 68, 22, 18, 83, 46, 62], ⟨157, true, (2132/15625)⟩⟩, ⟨.polynomial 95, [56, 24, 13, 16, 40, 68, 63], ⟨146, true, (54141/250000)⟩⟩, ⟨.polynomial 117, [75, 47, 40, 73, 57, 1, 66], ⟨178, true, (178993/1000000)⟩⟩, ⟨.polynomial 118, [41, 69, 20, 44, 13, 43, 65], ⟨567, true, (23761/200000)⟩⟩, ⟨.polynomial 119, [91, 15, 38, 86, 89, 79, 69], ⟨268, true, (25039/250000)⟩⟩, ⟨.polynomial 120, [29, 80, 32, 75, 33, 72, 58], ⟨689, true, (185369/1000000)⟩⟩, ⟨.polynomial 121, [24, 0, 42, 49, 44, 72, 55], ⟨578, true, (217367/1000000)⟩⟩]
def state34 : List Endpoint := [⟨578, true, (217367/1000000)⟩, ⟨689, true, (185369/1000000)⟩, ⟨268, true, (25039/250000)⟩, ⟨567, true, (23761/200000)⟩, ⟨178, true, (178993/1000000)⟩, ⟨146, true, (54141/250000)⟩, ⟨157, true, (2132/15625)⟩, ⟨47, true, (218893/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨578, true, (217367/1000000)⟩, ⟨689, true, (185369/1000000)⟩, ⟨268, true, (25039/250000)⟩, ⟨567, true, (23761/200000)⟩, ⟨178, true, (178993/1000000)⟩, ⟨146, true, (54141/250000)⟩, ⟨157, true, (2132/15625)⟩, ⟨47, true, (218893/1000000)⟩, ⟨279, true, (80011/500000)⟩, ⟨136, true, (173319/1000000)⟩, ⟨267, true, (199273/1000000)⟩, ⟨789, true, (179511/1000000)⟩, ⟨79, true, (11073/62500)⟩, ⟨59, true, (29077/250000)⟩, ⟨568, true, (92133/500000)⟩, ⟨17, false, (99827/250000)⟩, ⟨16, true, (7801/31250)⟩, ⟨589, true, (5691/50000)⟩, ⟨247, true, (267617/1000000)⟩, ⟨28, true, (53231/500000)⟩, ⟨29, true, (52779/500000)⟩, ⟨278, false, (106123/200000)⟩, ⟨89, true, (749111/1000000)⟩, ⟨78, true, (25293/62500)⟩, ⟨678, true, (10601/100000)⟩, ⟨67, true, (102839/500000)⟩, ⟨27, true, (59481/500000)⟩, ⟨26, true, (110283/1000000)⟩, ⟨457, true, (8697/50000)⟩, ⟨478, true, (130923/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 21, 22, 24, 26, 27, 28, 38, 42, 43, 47, 48, 49, 51, 54, 58, 65, 66, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 84, 85, 87, 89, 90, 91, 92, 93] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 122, [50, 24, 45, 23, 27, 29, 21], ⟨46, true, (130239/1000000)⟩⟩, ⟨.polynomial 37, [50, 12, 45, 23, 27, 18, 31], ⟨57, true, (63919/500000)⟩⟩, ⟨.polynomial 40, [9, 0, 30], ⟨45, true, (520671/1000000)⟩⟩, ⟨.polynomial 41, [2, 49, 42], ⟨48, true, (316239/1000000)⟩⟩, ⟨.polynomial 42, [2, 29, 7], ⟨56, true, (452321/1000000)⟩⟩, ⟨.polynomial 123, [3, 38, 5], ⟨78, false, (53129/100000)⟩⟩, ⟨.polynomial 123, [4, 29, 6], ⟨58, true, (749893/1000000)⟩⟩, ⟨.polynomial 43, [23, 53, 43], ⟨18, true, (27227/62500)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (27227/62500)⟩, ⟨58, true, (749893/1000000)⟩, ⟨78, false, (53129/100000)⟩, ⟨56, true, (452321/1000000)⟩, ⟨48, true, (316239/1000000)⟩, ⟨45, true, (520671/1000000)⟩, ⟨57, true, (63919/500000)⟩, ⟨46, true, (130239/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 124, [23, 2, 12], ⟨18, false, (150321/200000)⟩⟩, ⟨.polynomial 45, [34, 21, 44], ⟨69, true, (237923/500000)⟩⟩, ⟨.polynomial 97, [56, 42, 11], ⟨69, false, (299063/500000)⟩⟩, ⟨.polynomial 46, [23, 43, 22], ⟨78, false, (64977/125000)⟩⟩, ⟨.polynomial 46, [35, 24, 23], ⟨89, true, (761367/1000000)⟩⟩, ⟨.polynomial 46, [36, 45, 24], ⟨79, false, (36537/125000)⟩⟩, ⟨.polynomial 49, [32, 58, 42], ⟨245, true, (534557/1000000)⟩⟩, ⟨.polynomial 53, [25, 17, 39], ⟨278, true, (405439/1000000)⟩⟩]
def state36 : List Endpoint := [⟨278, true, (405439/1000000)⟩, ⟨245, true, (534557/1000000)⟩, ⟨79, false, (36537/125000)⟩, ⟨89, true, (761367/1000000)⟩, ⟨78, false, (64977/125000)⟩, ⟨69, false, (299063/500000)⟩, ⟨69, true, (237923/500000)⟩, ⟨18, false, (150321/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [26, 24, 51], ⟨269, true, (90459/200000)⟩⟩, ⟨.polynomial 98, [19, 47, 18], ⟨269, false, (59097/100000)⟩⟩, ⟨.polynomial 99, [2, 26, 29], ⟨289, true, (186243/250000)⟩⟩, ⟨.polynomial 100, [62, 28, 24], ⟨134, true, (482883/1000000)⟩⟩, ⟨.polynomial 56, [48, 60, 26], ⟨145, true, (100847/250000)⟩⟩, ⟨.polynomial 62, [1], ⟨145, false, (517117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [13, 58, 68, 38, 19, 1, 64], ⟨456, true, (184323/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,9, false⟩, [12, 58, 35, 48, 43, 5], ⟨279, false, (279453/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, false, (279453/1000000)⟩, ⟨456, true, (184323/1000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨145, true, (100847/250000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨289, true, (186243/250000)⟩, ⟨269, false, (59097/100000)⟩, ⟨269, true, (90459/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [13, 59, 36, 49, 21, 1, 65], ⟨457, true, (186547/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [14, 60, 37, 50, 18, 39, 42], ⟨578, true, (116793/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [14, 50, 72, 51, 12, 58], ⟨69, false, (296613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [15, 51, 73, 52, 47, 3, 57], ⟨269, false, (569401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [16, 52, 74, 53, 25, 3, 70], ⟨456, true, (98477/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [17, 53, 75, 54, 22, 3], ⟨568, true, (97361/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [18, 54, 76, 55, 17, 41], ⟨689, true, (187387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [63, 0, 21, 77, 50, 12], ⟨268, true, (20361/200000)⟩⟩]
def state38 : List Endpoint := [⟨268, true, (20361/200000)⟩, ⟨689, true, (187387/1000000)⟩, ⟨568, true, (97361/500000)⟩, ⟨456, true, (98477/500000)⟩, ⟨269, false, (569401/1000000)⟩, ⟨69, false, (296613/500000)⟩, ⟨578, true, (116793/500000)⟩, ⟨457, true, (186547/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨268, true, (20361/200000)⟩, ⟨568, true, (97361/500000)⟩, ⟨456, true, (98477/500000)⟩, ⟨269, false, (569401/1000000)⟩, ⟨69, false, (296613/500000)⟩, ⟨578, true, (116793/500000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨289, true, (186243/250000)⟩, ⟨269, true, (90459/200000)⟩, ⟨278, true, (405439/1000000)⟩, ⟨245, true, (534557/1000000)⟩, ⟨89, true, (761367/1000000)⟩, ⟨18, true, (27227/62500)⟩, ⟨58, true, (749893/1000000)⟩, ⟨56, true, (452321/1000000)⟩, ⟨48, true, (316239/1000000)⟩, ⟨57, true, (63919/500000)⟩, ⟨46, true, (130239/1000000)⟩, ⟨157, true, (2132/15625)⟩, ⟨47, true, (218893/1000000)⟩, ⟨279, true, (80011/500000)⟩, ⟨267, true, (199273/1000000)⟩, ⟨789, true, (179511/1000000)⟩, ⟨59, true, (29077/250000)⟩, ⟨28, true, (53231/500000)⟩, ⟨29, true, (52779/500000)⟩, ⟨678, true, (10601/100000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked39 : references state38 [0, 2, 3, 4, 5, 6, 10, 13, 15, 16, 17, 19, 24, 25, 27, 28, 30, 31, 38, 39, 40, 42, 43, 45, 51, 52, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,8, true⟩, [28, 5, 9, 40, 24, 30], ⟨78, false, (505819/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [29, 6, 10, 41, 26, 24, 12], ⟨79, true, (22927/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [30, 7, 11, 42, 30], ⟨278, false, (64093/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 35, 23, 24, 13, 5, 41], ⟨457, true, (97167/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 8,9, false⟩, [1, 30, 4, 25, 11, 26], ⟨689, true, (37933/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [32, 0, 13, 5, 48, 17, 47], ⟨16, true, (269807/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [12, 24, 43, 2, 51, 50, 49], ⟨27, true, (4921/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [13, 25, 44, 3, 24, 21, 1], ⟨67, true, (240613/1000000)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (240613/1000000)⟩, ⟨27, true, (4921/40000)⟩, ⟨16, true, (269807/1000000)⟩, ⟨689, true, (37933/200000)⟩, ⟨457, true, (97167/500000)⟩, ⟨278, false, (64093/125000)⟩, ⟨79, true, (22927/125000)⟩, ⟨78, false, (505819/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [14, 26, 45, 4, 23, 21, 20], ⟨78, true, (54887/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [15, 27, 46, 5, 45, 10, 42], ⟨678, true, (55647/500000)⟩⟩, ⟨.polynomial 125, [29, 26, 6], ⟨45, true, (108213/200000)⟩⟩, ⟨.polynomial 104, [27, 2, 16], ⟨58, true, (20013/25000)⟩⟩, ⟨.polynomial 104, [42, 28, 3], ⟨578, false, (309561/1000000)⟩⟩, ⟨.polynomial 65, [7, 54, 46], ⟨18, true, (455807/1000000)⟩⟩, ⟨.polynomial 66, [6, 12, 46], ⟨69, true, (517029/1000000)⟩⟩, ⟨.polynomial 105, [7, 56, 5], ⟨78, true, (444907/1000000)⟩⟩]
def state40 : List Endpoint := [⟨78, true, (444907/1000000)⟩, ⟨69, true, (517029/1000000)⟩, ⟨18, true, (455807/1000000)⟩, ⟨578, false, (309561/1000000)⟩, ⟨58, true, (20013/25000)⟩, ⟨45, true, (108213/200000)⟩, ⟨678, true, (55647/500000)⟩, ⟨78, true, (54887/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨78, true, (444907/1000000)⟩, ⟨69, true, (517029/1000000)⟩, ⟨18, true, (455807/1000000)⟩, ⟨578, false, (309561/1000000)⟩, ⟨58, true, (20013/25000)⟩, ⟨45, true, (108213/200000)⟩, ⟨678, true, (55647/500000)⟩, ⟨27, true, (4921/40000)⟩, ⟨278, false, (64093/125000)⟩, ⟨79, true, (22927/125000)⟩, ⟨78, false, (505819/1000000)⟩, ⟨269, false, (569401/1000000)⟩, ⟨69, false, (296613/500000)⟩, ⟨578, true, (116793/500000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨789, true, (179511/1000000)⟩, ⟨59, true, (29077/250000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 9, 13, 14, 15, 19, 20, 21, 22, 38, 39, 43, 45, 46, 47, 48, 50, 51, 54, 55, 56, 57, 58, 60] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 105, [10, 27, 6], ⟨67, false, (12061/40000)⟩⟩, ⟨.polynomial 67, [1, 10, 16], ⟨89, true, (403917/500000)⟩⟩, ⟨.polynomial 67, [20, 2, 11], ⟨789, false, (62043/250000)⟩⟩, ⟨.polynomial 126, [7, 31, 19, 5, 21], ⟨15, true, (72711/500000)⟩⟩, ⟨.polynomial 127, [9, 27, 0, 28, 18], ⟨59, true, (6173/50000)⟩⟩, ⟨.polynomial 5, [9, 29, 0, 30, 25], ⟨589, true, (15567/125000)⟩⟩, ⟨.polynomial 110, [33, 27, 7, 12, 5], ⟨689, true, (219521/1000000)⟩⟩, ⟨.polynomial 128, [14, 20, 7, 33, 15], ⟨57, true, (136741/1000000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (136741/1000000)⟩, ⟨689, true, (219521/1000000)⟩, ⟨589, true, (15567/125000)⟩, ⟨59, true, (6173/50000)⟩, ⟨15, true, (72711/500000)⟩, ⟨789, false, (62043/250000)⟩, ⟨89, true, (403917/500000)⟩, ⟨67, false, (12061/40000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 129, [0, 23, 8, 30, 11], ⟨79, true, (42591/200000)⟩⟩, ⟨.polynomial 130, [9, 30, 0, 15, 6], ⟨67, true, (10489/40000)⟩⟩, ⟨.polynomial 130, [10, 31, 1, 16, 9], ⟨789, true, (107913/500000)⟩⟩, ⟨.polynomial 131, [33, 4, 5, 32, 8], ⟨569, true, (128931/1000000)⟩⟩, ⟨.polynomial 132, [41, 33, 38, 13, 19, 0, 23], ⟨57, true, (27709/200000)⟩⟩, ⟨.polynomial 121, [0, 6, 13, 1, 17, 34, 25], ⟨578, true, (273461/1000000)⟩⟩, ⟨.polynomial 37, [43, 3, 40, 12, 21, 8, 31], ⟨57, true, (142757/1000000)⟩⟩, ⟨.polynomial 123, [0, 34, 1], ⟨78, false, (460277/1000000)⟩⟩]
def state42 : List Endpoint := [⟨78, false, (460277/1000000)⟩, ⟨57, true, (142757/1000000)⟩, ⟨578, true, (273461/1000000)⟩, ⟨57, true, (27709/200000)⟩, ⟨569, true, (128931/1000000)⟩, ⟨789, true, (107913/500000)⟩, ⟨67, true, (10489/40000)⟩, ⟨79, true, (42591/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨78, false, (460277/1000000)⟩, ⟨67, true, (10489/40000)⟩, ⟨678, true, (55647/500000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 6, 22, 43] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [3, 0, 2], ⟨67, false, (255983/1000000)⟩⟩]
def state43 : List Endpoint := [⟨67, false, (255983/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 2) (u := 0) (low := (10489/40000)) (high := (255983/1000000))
    hstate43 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmmm
