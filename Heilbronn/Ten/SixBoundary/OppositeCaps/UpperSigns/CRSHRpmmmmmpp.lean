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

/-! The scalar contradiction of the CR/SH route Rpmmmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmmpp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (3,7,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht15 (by rfl)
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
  exact ht23

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52603973147/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,4) true (52603973147/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52603973147/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (265835756349/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-265835756349/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,3,5,8⟩
def clause : Clause := [[(-1,[239, 589]), (-1,[259, 389]), (1,[289, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(1,[126, 89]), (-1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 5 8
def clause : Clause := [[(-1,[45, 289]), (-1,[458, 29]), (1,[58, 249]), (-1,[48, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 2 4 8 9
def clause : Clause := [[(-1,[248, 169]), (-1,[489, 126]), (1,[289, 146]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (-1,[127, 489]), (1,[247, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 5 2 3 8 9
def clause : Clause := [[(-1,[238, 59]), (-1,[389, 25]), (1,[289, 35]), (-1,[239, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 2 3 8 9
def clause : Clause := [[(-1,[238, 79]), (-1,[389, 27]), (1,[289, 37]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (-1,[34, 257]), (1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (-1,[589, 246]), (1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 7 9 0 4 5 6
def clause : Clause := [[(-1,[45, 679]), (-1,[456, 79]), (1,[56, 479]), (-1,[46, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 6 2 4 5 8
def clause : Clause := [[(-1,[245, 168]), (-1,[458, 126]), (1,[258, 146]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [[(-1,[17, 368]), (-1,[178, 36]), (1,[78, 136]), (-1,[18, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (0,2,3,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨0,1,7,8,9⟩
def clause : Clause := [[(1,[17, 89]), (-1,[18, 79]), (-1,[19, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(1,[67, 689]), (-1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 6 8 0 1 7 9
def clause : Clause := [[(1,[17, 689]), (-1,[179, 68]), (-1,[79, 168]), (-1,[19, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (-1,[17, 489]), (1,[47, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C89.terms (by
      have h := p.upper_area.2
      norm_num [C89.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 75, 84, 79, 19], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [76, 72, 75, 73, 14], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [78, 69, 76, 70, 17], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [66, 54, 65, 55, 15], ⟨146, true, (24467/200000)⟩⟩, ⟨.polynomial 4, [70, 38, 67, 54, 8], ⟨247, true, (169469/1000000)⟩⟩, ⟨.polynomial 5, [68, 41, 66, 44, 16], ⟨148, true, (43009/250000)⟩⟩, ⟨.polynomial 6, [81, 41, 80, 42, 23], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [79, 40, 78, 1, 7], ⟨14, true, (17/125)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (17/125)⟩, ⟨589, true, (106073/1000000)⟩, ⟨148, true, (43009/250000)⟩, ⟨247, true, (169469/1000000)⟩, ⟨146, true, (24467/200000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 48, 75, 73, 14], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 9, [70, 2, 63, 45, 17], ⟨489, true, (28039/250000)⟩⟩, ⟨.polynomial 10, [91, 34, 81, 64, 23], ⟨129, true, (4231/40000)⟩⟩, ⟨.polynomial 11, [82, 4, 78, 40, 11], ⟨59, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [76, 5, 70, 52, 18], ⟨359, true, (122573/1000000)⟩⟩, ⟨.polynomial 13, [71, 3, 67, 48, 22], ⟨589, true, (109337/1000000)⟩⟩, ⟨.polynomial 14, [77, 90, 48, 98, 9, 12, 31], ⟨127, true, (122183/1000000)⟩⟩, ⟨.polynomial 15, [67, 91, 49, 95, 65, 13, 32], ⟨137, true, (7837/50000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (7837/50000)⟩, ⟨127, true, (122183/1000000)⟩, ⟨589, true, (109337/1000000)⟩, ⟨359, true, (122573/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨129, true, (4231/40000)⟩, ⟨489, true, (28039/250000)⟩, ⟨38, true, (53249/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 4, 57, 94, 64, 92, 35], ⟨479, true, (93531/1000000)⟩⟩, ⟨.polynomial 17, [59, 5, 57, 93, 58, 92, 36], ⟨789, true, (27513/200000)⟩⟩, ⟨.polynomial 18, [44, 17, 74, 90, 7, 88, 31], ⟨126, true, (26579/200000)⟩⟩, ⟨.polynomial 19, [45, 10, 62, 91, 65, 89, 32], ⟨136, true, (46553/500000)⟩⟩, ⟨.polynomial 20, [88, 84, 2, 106, 17, 85, 33], ⟨237, true, (114359/1000000)⟩⟩, ⟨.polynomial 21, [48, 106, 91, 84, 93, 83, 31], ⟨16, true, (12387/100000)⟩⟩, ⟨.polynomial 22, [100, 79, 58, 104, 97, 84, 38], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 23, [101, 77, 59, 104, 100, 81, 38], ⟨249, true, (20027/62500)⟩⟩]
def state2 : List Endpoint := [⟨249, true, (20027/62500)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (12387/100000)⟩, ⟨237, true, (114359/1000000)⟩, ⟨136, true, (46553/500000)⟩, ⟨126, true, (26579/200000)⟩, ⟨789, true, (27513/200000)⟩, ⟨479, true, (93531/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [83, 65, 10, 3, 82, 66, 30], ⟨357, true, (66339/500000)⟩⟩, ⟨.polynomial 25, [101, 65, 93, 12, 100, 66, 43], ⟨578, true, (29711/200000)⟩⟩, ⟨.polynomial 26, [110, 60, 86, 18, 102, 89, 28], ⟨27, true, (139103/1000000)⟩⟩, ⟨.polynomial 27, [107, 61, 2, 19, 103, 79, 29], ⟨37, true, (2664/15625)⟩⟩, ⟨.polynomial 28, [69, 91, 83, 80, 92, 62, 29], ⟨237, true, (47577/250000)⟩⟩, ⟨.polynomial 29, [51, 92, 84, 25, 85, 63, 30], ⟨267, true, (139471/1000000)⟩⟩, ⟨.polynomial 30, [114, 62, 105, 92, 29, 68, 38], ⟨46, true, (477/4000)⟩⟩, ⟨.polynomial 31, [103, 14, 98, 65, 102, 62, 31], ⟨47, true, (35973/250000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (35973/250000)⟩, ⟨46, true, (477/4000)⟩, ⟨267, true, (139471/1000000)⟩, ⟨237, true, (47577/250000)⟩, ⟨37, true, (2664/15625)⟩, ⟨27, true, (139103/1000000)⟩, ⟨578, true, (29711/200000)⟩, ⟨357, true, (66339/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨47, true, (35973/250000)⟩, ⟨46, true, (477/4000)⟩, ⟨267, true, (139471/1000000)⟩, ⟨237, true, (47577/250000)⟩, ⟨37, true, (2664/15625)⟩, ⟨27, true, (139103/1000000)⟩, ⟨578, true, (29711/200000)⟩, ⟨249, true, (20027/62500)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (12387/100000)⟩, ⟨136, true, (46553/500000)⟩, ⟨126, true, (26579/200000)⟩, ⟨789, true, (27513/200000)⟩, ⟨479, true, (93531/1000000)⟩, ⟨137, true, (7837/50000)⟩, ⟨127, true, (122183/1000000)⟩, ⟨589, true, (109337/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨489, true, (28039/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52603973147/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 29, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 115, 117, 118] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 43, 18, 11, 7, 44, 26], ⟨146, true, (69907/500000)⟩⟩, ⟨.polynomial 33, [52, 81, 82, 50, 84, 48, 36], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 34, [42, 81, 22, 46, 78, 0, 23], ⟨67, true, (21923/200000)⟩⟩, ⟨.polynomial 35, [75, 15, 52, 68, 18, 21, 24], ⟨247, true, (201001/1000000)⟩⟩, ⟨.polynomial 36, [9, 86, 73], ⟨25, true, (325103/1000000)⟩⟩, ⟨.polynomial 37, [42, 9, 87], ⟨357, false, (612999/1000000)⟩⟩, ⟨.polynomial 38, [6, 88, 58], ⟨45, true, (82473/250000)⟩⟩, ⟨.polynomial 39, [8, 84, 55], ⟨48, true, (1221/4000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (1221/4000)⟩, ⟨45, true, (82473/250000)⟩, ⟨357, false, (612999/1000000)⟩, ⟨25, true, (325103/1000000)⟩, ⟨247, true, (201001/1000000)⟩, ⟨67, true, (21923/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨146, true, (69907/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [17, 85, 52], ⟨18, true, (30987/100000)⟩⟩, ⟨.polynomial 41, [6, 86, 50], ⟨78, true, (59123/200000)⟩⟩, ⟨.polynomial 42, [7, 30, 50], ⟨69, true, (152927/500000)⟩⟩, ⟨.polynomial 43, [14, 77, 65], ⟨239, true, (94077/250000)⟩⟩, ⟨.polynomial 44, [8, 78, 25], ⟨249, true, (96883/250000)⟩⟩, ⟨.polynomial 45, [24, 80, 57], ⟨128, true, (63779/200000)⟩⟩, ⟨.polynomial 46, [16, 81, 55], ⟨278, true, (325471/1000000)⟩⟩, ⟨.polynomial 47, [17, 81, 55], ⟨269, true, (325471/1000000)⟩⟩]
def state5 : List Endpoint := [⟨269, true, (325471/1000000)⟩, ⟨278, true, (325471/1000000)⟩, ⟨128, true, (63779/200000)⟩, ⟨249, true, (96883/250000)⟩, ⟨239, true, (94077/250000)⟩, ⟨69, true, (152927/500000)⟩, ⟨78, true, (59123/200000)⟩, ⟨18, true, (30987/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [65, 29, 58], ⟨149, true, (279531/1000000)⟩⟩, ⟨.polynomial 49, [64, 23, 15], ⟨158, true, (385233/1000000)⟩⟩, ⟨.polynomial 50, [16, 60, 30], ⟨189, true, (374243/1000000)⟩⟩, ⟨.polynomial 51, [74, 13], ⟨358, true, (55909/500000)⟩⟩, ⟨.polynomial 52, [94], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 53, [74], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 91, 104, 27, 14, 92, 73], ⟨478, true, (146677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [59, 77, 43, 27, 104, 3, 39], ⟨578, true, (21803/125000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (21803/125000)⟩, ⟨478, true, (146677/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (55909/500000)⟩, ⟨189, true, (374243/1000000)⟩, ⟨158, true, (385233/1000000)⟩, ⟨149, true, (279531/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [58, 0, 14, 106, 58], ⟨78, false, (609071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [59, 1, 15, 107, 42, 100], ⟨79, true, (55003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [60, 2, 16, 108, 64, 51, 86], ⟨347, false, (25961/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [61, 3, 17, 109, 64, 7], ⟨357, false, (95203/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 4, 18, 110, 106, 74, 9], ⟨179, true, (122841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [62, 73, 106, 38, 107, 61], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [63, 74, 107, 39, 23, 83, 81], ⟨456, true, (14523/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [64, 75, 108, 40, 112, 13], ⟨568, true, (133293/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (133293/1000000)⟩, ⟨456, true, (14523/100000)⟩, ⟨69, false, (1297/2000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨357, false, (95203/200000)⟩, ⟨347, false, (25961/40000)⟩, ⟨79, true, (55003/500000)⟩, ⟨78, false, (609071/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [65, 76, 109, 41, 107, 13], ⟨689, true, (4123/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 73, 7, 30, 26, 2, 83], ⟨457, true, (16979/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [4, 74, 8, 31, 115, 2, 50], ⟨578, true, (39449/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [10, 76, 112, 32, 116, 0], ⟨568, true, (27217/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 3, 25, 113, 122, 109, 24], ⟨236, true, (6153/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [68, 99, 108, 0, 52, 51, 86], ⟨167, true, (106093/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [68, 86, 105, 109, 33, 31, 119], ⟨56, true, (377759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [66, 83, 106, 50, 35, 88, 16], ⟨467, true, (28383/250000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (28383/250000)⟩, ⟨56, true, (377759/1000000)⟩, ⟨167, true, (106093/1000000)⟩, ⟨236, true, (6153/50000)⟩, ⟨568, true, (27217/200000)⟩, ⟨578, true, (39449/200000)⟩, ⟨457, true, (16979/125000)⟩, ⟨689, true, (4123/31250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨467, true, (28383/250000)⟩, ⟨56, true, (377759/1000000)⟩, ⟨167, true, (106093/1000000)⟩, ⟨236, true, (6153/50000)⟩, ⟨568, true, (27217/200000)⟩, ⟨578, true, (39449/200000)⟩, ⟨457, true, (16979/125000)⟩, ⟨689, true, (4123/31250)⟩, ⟨456, true, (14523/100000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨357, false, (95203/200000)⟩, ⟨347, false, (25961/40000)⟩, ⟨79, true, (55003/500000)⟩, ⟨478, true, (146677/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, true, (279531/1000000)⟩, ⟨269, true, (325471/1000000)⟩, ⟨278, true, (325471/1000000)⟩, ⟨128, true, (63779/200000)⟩, ⟨249, true, (96883/250000)⟩, ⟨239, true, (94077/250000)⟩, ⟨18, true, (30987/100000)⟩, ⟨48, true, (1221/4000)⟩, ⟨25, true, (325103/1000000)⟩, ⟨178, true, (71839/500000)⟩, ⟨146, true, (69907/500000)⟩, ⟨47, true, (35973/250000)⟩, ⟨46, true, (477/4000)⟩, ⟨27, true, (139103/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨136, true, (46553/500000)⟩, ⟨126, true, (26579/200000)⟩, ⟨789, true, (27513/200000)⟩, ⟨479, true, (93531/1000000)⟩, ⟨137, true, (7837/50000)⟩, ⟨127, true, (122183/1000000)⟩, ⟨589, true, (109337/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨489, true, (28039/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 17, 18, 19, 23, 24, 25, 26, 27, 28, 31, 32, 35, 38, 39, 40, 41, 45, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 84, 85, 86, 87, 88, 89, 90, 91, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 121, 122, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [47, 59, 79, 32, 20, 16, 39], ⟨469, true, (161373/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 8, 18, 80, 93, 23, 90], ⟨16, true, (17353/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [48, 35, 80, 20, 94, 24, 91], ⟨17, true, (11601/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [14, 3, 73, 77, 97, 96, 32], ⟨26, true, (54651/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [15, 4, 74, 78, 19, 88, 40], ⟨126, true, (48767/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [49, 64, 74, 36, 78, 69, 18], ⟨467, true, (1958/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 68, 70, 12, 99, 30, 98], ⟨27, true, (28361/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 69, 71, 13, 35, 8, 5], ⟨67, true, (43561/250000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (43561/250000)⟩, ⟨27, true, (28361/200000)⟩, ⟨467, true, (1958/15625)⟩, ⟨126, true, (48767/250000)⟩, ⟨26, true, (54651/500000)⟩, ⟨17, true, (11601/100000)⟩, ⟨16, true, (17353/100000)⟩, ⟨469, true, (161373/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [51, 70, 72, 14, 53, 22], ⟨347, false, (28997/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 71, 73, 15, 72, 13, 68], ⟨678, true, (50007/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 19, 44, 74, 33, 32, 97], ⟨78, true, (370511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [53, 20, 45, 75, 97, 26, 32], ⟨237, true, (147571/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [54, 21, 46, 76, 95, 7, 29], ⟨267, true, (74297/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [55, 22, 47, 77, 95, 32, 90], ⟨278, true, (354501/1000000)⟩⟩, ⟨.polynomial 54, [7, 105, 95], ⟨25, true, (65561/200000)⟩⟩, ⟨.polynomial 55, [42, 106, 21], ⟨45, true, (93181/250000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (93181/250000)⟩, ⟨25, true, (65561/200000)⟩, ⟨278, true, (354501/1000000)⟩, ⟨267, true, (74297/500000)⟩, ⟨237, true, (147571/500000)⟩, ⟨78, true, (370511/1000000)⟩, ⟨678, true, (50007/500000)⟩, ⟨347, false, (28997/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [70, 107, 21], ⟨78, false, (469/800)⟩⟩, ⟨.polynomial 56, [71, 108, 6], ⟨578, false, (51623/125000)⟩⟩, ⟨.polynomial 57, [16, 106, 77], ⟨18, true, (35953/100000)⟩⟩, ⟨.polynomial 58, [11, 31, 77], ⟨69, true, (1509/4000)⟩⟩, ⟨.polynomial 59, [23, 103, 94], ⟨234, true, (15453/50000)⟩⟩, ⟨.polynomial 60, [9, 99, 88], ⟨239, true, (240571/500000)⟩⟩, ⟨.polynomial 61, [52, 101, 26], ⟨258, true, (45093/125000)⟩⟩, ⟨.polynomial 62, [10, 101, 81], ⟨269, true, (167297/500000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (167297/500000)⟩, ⟨258, true, (45093/125000)⟩, ⟨239, true, (240571/500000)⟩, ⟨234, true, (15453/50000)⟩, ⟨69, true, (1509/4000)⟩, ⟨18, true, (35953/100000)⟩, ⟨578, false, (51623/125000)⟩, ⟨78, false, (469/800)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [98, 94, 18], ⟨347, true, (19457/62500)⟩⟩, ⟨.polynomial 64, [99, 93, 24], ⟨349, true, (347373/1000000)⟩⟩, ⟨.polynomial 65, [61, 93, 35], ⟨139, true, (372581/1000000)⟩⟩, ⟨.polynomial 66, [97, 96, 17], ⟨378, true, (143007/500000)⟩⟩, ⟨.polynomial 67, [97, 96, 35], ⟨389, true, (19871/62500)⟩⟩, ⟨.polynomial 68, [35, 93, 91], ⟨145, true, (40229/125000)⟩⟩, ⟨.polynomial 69, [32, 39, 88], ⟨169, true, (160967/500000)⟩⟩, ⟨.polynomial 70, [56, 40, 64], ⟨189, true, (101021/250000)⟩⟩]
def state12 : List Endpoint := [⟨189, true, (101021/250000)⟩, ⟨169, true, (160967/500000)⟩, ⟨145, true, (40229/125000)⟩, ⟨389, true, (19871/62500)⟩, ⟨378, true, (143007/500000)⟩, ⟨139, true, (372581/1000000)⟩, ⟨349, true, (347373/1000000)⟩, ⟨347, true, (19457/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨189, true, (101021/250000)⟩, ⟨169, true, (160967/500000)⟩, ⟨145, true, (40229/125000)⟩, ⟨389, true, (19871/62500)⟩, ⟨378, true, (143007/500000)⟩, ⟨139, true, (372581/1000000)⟩, ⟨349, true, (347373/1000000)⟩, ⟨347, true, (19457/62500)⟩, ⟨269, true, (167297/500000)⟩, ⟨258, true, (45093/125000)⟩, ⟨239, true, (240571/500000)⟩, ⟨234, true, (15453/50000)⟩, ⟨69, true, (1509/4000)⟩, ⟨18, true, (35953/100000)⟩, ⟨578, false, (51623/125000)⟩, ⟨78, false, (469/800)⟩, ⟨45, true, (93181/250000)⟩, ⟨25, true, (65561/200000)⟩, ⟨278, true, (354501/1000000)⟩, ⟨237, true, (147571/500000)⟩, ⟨78, true, (370511/1000000)⟩, ⟨678, true, (50007/500000)⟩, ⟨347, false, (28997/50000)⟩, ⟨67, true, (43561/250000)⟩, ⟨467, true, (1958/15625)⟩, ⟨26, true, (54651/500000)⟩, ⟨17, true, (11601/100000)⟩, ⟨16, true, (17353/100000)⟩, ⟨578, true, (39449/200000)⟩, ⟨457, true, (16979/125000)⟩, ⟨456, true, (14523/100000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨357, false, (95203/200000)⟩, ⟨478, true, (146677/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨48, true, (1221/4000)⟩, ⟨146, true, (69907/500000)⟩, ⟨789, true, (27513/200000)⟩, ⟨589, true, (109337/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨38, true, (53249/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 28, 29, 30, 37, 38, 40, 41, 42, 45, 46, 47, 55, 58, 65, 69, 70, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [89, 86, 17, 41, 55], ⟨28, true, (56733/500000)⟩⟩, ⟨.polynomial 1, [87, 86, 41, 14, 52], ⟨15, true, (117869/1000000)⟩⟩, ⟨.polynomial 2, [89, 85, 42, 22, 55], ⟨79, true, (5961/50000)⟩⟩, ⟨.polynomial 71, [14, 5, 84, 76, 37], ⟨245, true, (106611/500000)⟩⟩, ⟨.polynomial 72, [91, 22, 24, 82, 18], ⟨27, true, (32653/200000)⟩⟩, ⟨.polynomial 8, [4, 8, 88, 87, 51], ⟨38, true, (57397/500000)⟩⟩, ⟨.polynomial 73, [92, 27, 90, 34, 21], ⟨568, true, (74843/500000)⟩⟩, ⟨.polynomial 74, [91, 45, 90, 28, 22], ⟨689, true, (70109/500000)⟩⟩]
def state13 : List Endpoint := [⟨689, true, (70109/500000)⟩, ⟨568, true, (74843/500000)⟩, ⟨38, true, (57397/500000)⟩, ⟨27, true, (32653/200000)⟩, ⟨245, true, (106611/500000)⟩, ⟨79, true, (5961/50000)⟩, ⟨15, true, (117869/1000000)⟩, ⟨28, true, (56733/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 9, [87, 47, 82, 72, 55], ⟨489, true, (113241/1000000)⟩⟩, ⟨.polynomial 11, [94, 48, 92, 69, 51], ⟨59, true, (4331/40000)⟩⟩, ⟨.polynomial 13, [87, 1, 84, 73, 58], ⟨589, true, (54841/500000)⟩⟩, ⟨.polynomial 75, [93, 1, 14, 28, 21, 97, 57], ⟨35, true, (511359/1000000)⟩⟩, ⟨.polynomial 15, [84, 99, 74, 0, 19, 10, 66], ⟨137, true, (179893/1000000)⟩⟩, ⟨.polynomial 16, [20, 3, 78, 29, 19, 100, 68], ⟨479, true, (57431/500000)⟩⟩, ⟨.polynomial 17, [18, 4, 17, 101, 79, 100, 69], ⟨789, true, (71351/500000)⟩⟩, ⟨.polynomial 76, [97, 27, 18, 40, 25, 99, 61], ⟨36, true, (130727/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (130727/1000000)⟩, ⟨789, true, (71351/500000)⟩, ⟨479, true, (57431/500000)⟩, ⟨137, true, (179893/1000000)⟩, ⟨35, true, (511359/1000000)⟩, ⟨589, true, (54841/500000)⟩, ⟨59, true, (4331/40000)⟩, ⟨489, true, (113241/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [98, 13, 19, 11, 26, 36, 62], ⟨37, true, (275259/1000000)⟩⟩, ⟨.polynomial 19, [18, 11, 83, 30, 22, 101, 68], ⟨136, true, (119843/1000000)⟩⟩, ⟨.polynomial 78, [31, 26, 18, 43, 103, 94, 69], ⟨126, true, (39501/200000)⟩⟩, ⟨.polynomial 79, [32, 94, 19, 14, 104, 37, 70], ⟨127, true, (15103/100000)⟩⟩, ⟨.polynomial 80, [16, 2, 50, 55, 100, 89, 54], ⟨256, true, (9149/62500)⟩⟩, ⟨.polynomial 24, [30, 86, 10, 40, 98, 25, 67], ⟨357, true, (166251/1000000)⟩⟩, ⟨.polynomial 29, [79, 103, 97, 59, 30, 84, 65], ⟨267, true, (75797/500000)⟩⟩, ⟨.polynomial 30, [40, 84, 109, 103, 22, 53, 70], ⟨46, true, (132851/1000000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (132851/1000000)⟩, ⟨267, true, (75797/500000)⟩, ⟨357, true, (166251/1000000)⟩, ⟨256, true, (9149/62500)⟩, ⟨127, true, (15103/100000)⟩, ⟨126, true, (39501/200000)⟩, ⟨136, true, (119843/1000000)⟩, ⟨37, true, (275259/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [37, 10, 107, 86, 109, 57, 66], ⟨47, true, (86579/500000)⟩⟩, ⟨.polynomial 81, [38, 84, 25, 112, 110, 53, 76], ⟨157, true, (101951/1000000)⟩⟩, ⟨.polynomial 33, [90, 52, 112, 88, 62, 0, 80], ⟨178, true, (154277/1000000)⟩⟩, ⟨.polynomial 36, [22, 114, 105], ⟨25, true, (69853/200000)⟩⟩, ⟨.polynomial 82, [12, 4, 99], ⟨34, true, (178289/500000)⟩⟩, ⟨.polynomial 37, [12, 116, 7], ⟨35, true, (53451/100000)⟩⟩, ⟨.polynomial 37, [85, 117, 8], ⟨37, false, (154311/250000)⟩⟩, ⟨.polynomial 38, [6, 118, 60], ⟨45, true, (40199/100000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (40199/100000)⟩, ⟨37, false, (154311/250000)⟩, ⟨35, true, (53451/100000)⟩, ⟨34, true, (178289/500000)⟩, ⟨25, true, (69853/200000)⟩, ⟨178, true, (154277/1000000)⟩, ⟨157, true, (101951/1000000)⟩, ⟨47, true, (86579/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨45, true, (40199/100000)⟩, ⟨37, false, (154311/250000)⟩, ⟨35, true, (53451/100000)⟩, ⟨34, true, (178289/500000)⟩, ⟨25, true, (69853/200000)⟩, ⟨178, true, (154277/1000000)⟩, ⟨157, true, (101951/1000000)⟩, ⟨47, true, (86579/500000)⟩, ⟨46, true, (132851/1000000)⟩, ⟨267, true, (75797/500000)⟩, ⟨357, true, (166251/1000000)⟩, ⟨256, true, (9149/62500)⟩, ⟨127, true, (15103/100000)⟩, ⟨126, true, (39501/200000)⟩, ⟨136, true, (119843/1000000)⟩, ⟨789, true, (71351/500000)⟩, ⟨479, true, (57431/500000)⟩, ⟨137, true, (179893/1000000)⟩, ⟨589, true, (54841/500000)⟩, ⟨59, true, (4331/40000)⟩, ⟨489, true, (113241/1000000)⟩, ⟨689, true, (70109/500000)⟩, ⟨568, true, (74843/500000)⟩, ⟨27, true, (32653/200000)⟩, ⟨79, true, (5961/50000)⟩, ⟨378, true, (143007/500000)⟩, ⟨347, true, (19457/62500)⟩, ⟨239, true, (240571/500000)⟩, ⟨234, true, (15453/50000)⟩, ⟨18, true, (35953/100000)⟩, ⟨78, false, (469/800)⟩, ⟨278, true, (354501/1000000)⟩, ⟨78, true, (370511/1000000)⟩, ⟨678, true, (50007/500000)⟩, ⟨347, false, (28997/50000)⟩, ⟨67, true, (43561/250000)⟩, ⟨467, true, (1958/15625)⟩, ⟨16, true, (17353/100000)⟩, ⟨578, true, (39449/200000)⟩, ⟨457, true, (16979/125000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨357, false, (95203/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 27, 29, 36, 39, 42, 43, 45, 47, 50, 52, 53, 54, 55, 56, 59, 60, 61, 63, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [8, 83, 61], ⟨48, true, (318851/1000000)⟩⟩, ⟨.polynomial 83, [8, 25, 17], ⟨49, true, (10181/25000)⟩⟩, ⟨.polynomial 42, [37, 26, 59], ⟨69, true, (12077/31250)⟩⟩, ⟨.polynomial 84, [86, 54, 24], ⟨69, false, (643277/1000000)⟩⟩, ⟨.polynomial 85, [81, 16, 10], ⟨125, true, (345981/1000000)⟩⟩, ⟨.polynomial 45, [18, 80, 63], ⟨128, true, (76701/200000)⟩⟩, ⟨.polynomial 47, [15, 80, 63], ⟨269, true, (168797/500000)⟩⟩, ⟨.polynomial 86, [17, 24, 13], ⟨135, true, (89619/200000)⟩⟩]
def state17 : List Endpoint := [⟨135, true, (89619/200000)⟩, ⟨269, true, (168797/500000)⟩, ⟨128, true, (76701/200000)⟩, ⟨125, true, (345981/1000000)⟩, ⟨69, false, (643277/1000000)⟩, ⟨69, true, (12077/31250)⟩, ⟨49, true, (10181/25000)⟩, ⟨48, true, (318851/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 87, [47, 70, 14], ⟨145, true, (330783/1000000)⟩⟩, ⟨.polynomial 48, [71, 25, 49], ⟨149, true, (330703/1000000)⟩⟩, ⟨.polynomial 49, [16, 48, 15], ⟨158, true, (453473/1000000)⟩⟩, ⟨.polynomial 50, [16, 51, 26], ⟨189, true, (20991/50000)⟩⟩, ⟨.polynomial 88, [37, 42], ⟨38, true, (30527/250000)⟩⟩, ⟨.polynomial 51, [38, 54], ⟨358, true, (4779/31250)⟩⟩, ⟨.polynomial 52, [42], ⟨123, true, (15453/50000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (669217/1000000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (669217/1000000)⟩, ⟨123, true, (15453/50000)⟩, ⟨358, true, (4779/31250)⟩, ⟨38, true, (30527/250000)⟩, ⟨189, true, (20991/50000)⟩, ⟨158, true, (453473/1000000)⟩, ⟨149, true, (330703/1000000)⟩, ⟨145, true, (330783/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 89, [8], ⟨345, false, (110381/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 94, 103, 40, 16, 95, 81], ⟨478, true, (14851/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [71, 56, 50, 104, 37, 100], ⟨79, true, (59703/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [72, 57, 51, 105, 74, 5], ⟨357, false, (396757/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 58, 52, 106, 104, 80, 8], ⟨179, true, (127677/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [73, 79, 104, 58, 21, 12, 85], ⟨456, true, (16053/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [74, 80, 105, 59, 20, 12, 42], ⟨469, true, (17641/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [19, 80, 4, 58, 23, 1, 86], ⟨457, true, (75103/500000)⟩⟩]
def state19 : List Endpoint := [⟨457, true, (75103/500000)⟩, ⟨469, true, (17641/100000)⟩, ⟨456, true, (16053/100000)⟩, ⟨179, true, (127677/1000000)⟩, ⟨357, false, (396757/1000000)⟩, ⟨79, true, (59703/500000)⟩, ⟨478, true, (14851/100000)⟩, ⟨345, false, (110381/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [20, 81, 5, 59, 109, 46, 42], ⟨578, true, (201583/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [55, 58, 108, 60, 110, 0], ⟨568, true, (75187/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [56, 59, 109, 61, 108, 41], ⟨689, true, (141033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [78, 0, 24, 110, 115, 108, 54], ⟨236, true, (134183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [78, 98, 107, 0, 40, 45, 90], ⟨167, true, (113421/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [78, 90, 104, 108, 52, 36, 61], ⟨67, true, (96931/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,1, false⟩, [79, 91, 105, 109, 25, 21, 19], ⟨156, true, (87553/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [77, 4, 24, 106, 118, 60, 115], ⟨16, true, (195657/1000000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (195657/1000000)⟩, ⟨156, true, (87553/250000)⟩, ⟨67, true, (96931/500000)⟩, ⟨167, true, (113421/1000000)⟩, ⟨236, true, (134183/1000000)⟩, ⟨689, true, (141033/1000000)⟩, ⟨568, true, (75187/500000)⟩, ⟨578, true, (201583/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [78, 47, 106, 63, 119, 61, 116], ⟨17, true, (379/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [67, 69, 101, 103, 18, 113, 45], ⟨126, true, (231419/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [79, 92, 101, 48, 60, 96, 16], ⟨467, true, (26413/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [79, 41, 97, 11, 34, 120, 64], ⟨78, true, (25/64)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [80, 42, 98, 12, 19, 20], ⟨347, false, (530677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [81, 43, 99, 13, 98, 11, 95], ⟨678, true, (5117/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [81, 17, 54, 100, 66, 23, 65], ⟨237, true, (337607/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [82, 18, 55, 101, 117, 33, 112], ⟨278, true, (369257/1000000)⟩⟩]
def state21 : List Endpoint := [⟨278, true, (369257/1000000)⟩, ⟨237, true, (337607/1000000)⟩, ⟨678, true, (5117/50000)⟩, ⟨347, false, (530677/1000000)⟩, ⟨78, true, (25/64)⟩, ⟨467, true, (26413/200000)⟩, ⟨126, true, (231419/1000000)⟩, ⟨17, true, (379/3125)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨278, true, (369257/1000000)⟩, ⟨237, true, (337607/1000000)⟩, ⟨678, true, (5117/50000)⟩, ⟨347, false, (530677/1000000)⟩, ⟨78, true, (25/64)⟩, ⟨467, true, (26413/200000)⟩, ⟨126, true, (231419/1000000)⟩, ⟨17, true, (379/3125)⟩, ⟨16, true, (195657/1000000)⟩, ⟨156, true, (87553/250000)⟩, ⟨67, true, (96931/500000)⟩, ⟨167, true, (113421/1000000)⟩, ⟨236, true, (134183/1000000)⟩, ⟨689, true, (141033/1000000)⟩, ⟨568, true, (75187/500000)⟩, ⟨578, true, (201583/1000000)⟩, ⟨457, true, (75103/500000)⟩, ⟨469, true, (17641/100000)⟩, ⟨456, true, (16053/100000)⟩, ⟨179, true, (127677/1000000)⟩, ⟨357, false, (396757/1000000)⟩, ⟨478, true, (14851/100000)⟩, ⟨134, false, (669217/1000000)⟩, ⟨123, true, (15453/50000)⟩, ⟨358, true, (4779/31250)⟩, ⟨38, true, (30527/250000)⟩, ⟨135, true, (89619/200000)⟩, ⟨48, true, (318851/1000000)⟩, ⟨37, false, (154311/250000)⟩, ⟨35, true, (53451/100000)⟩, ⟨34, true, (178289/500000)⟩, ⟨25, true, (69853/200000)⟩, ⟨178, true, (154277/1000000)⟩, ⟨157, true, (101951/1000000)⟩, ⟨47, true, (86579/500000)⟩, ⟨256, true, (9149/62500)⟩, ⟨789, true, (71351/500000)⟩, ⟨137, true, (179893/1000000)⟩, ⟨589, true, (54841/500000)⟩, ⟨59, true, (4331/40000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 32, 39, 41, 42, 43, 44, 45, 46, 47, 51, 55, 57, 58, 59, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [34, 83, 16], ⟨45, true, (104091/250000)⟩⟩, ⟨.polynomial 56, [52, 84, 16], ⟨78, false, (72739/125000)⟩⟩, ⟨.polynomial 56, [53, 85, 6], ⟨578, false, (39287/100000)⟩⟩, ⟨.polynomial 57, [11, 83, 59], ⟨18, true, (381657/1000000)⟩⟩, ⟨.polynomial 59, [16, 80, 72], ⟨234, true, (320183/1000000)⟩⟩, ⟨.polynomial 60, [6, 77, 68], ⟨239, true, (523607/1000000)⟩⟩, ⟨.polynomial 61, [41, 79, 20], ⟨258, true, (194879/500000)⟩⟩, ⟨.polynomial 63, [75, 73, 12], ⟨347, true, (63613/200000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (63613/200000)⟩, ⟨258, true, (194879/500000)⟩, ⟨239, true, (523607/1000000)⟩, ⟨234, true, (320183/1000000)⟩, ⟨18, true, (381657/1000000)⟩, ⟨578, false, (39287/100000)⟩, ⟨78, false, (72739/125000)⟩, ⟨45, true, (104091/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [76, 72, 25], ⟨349, true, (36241/100000)⟩⟩, ⟨.polynomial 65, [46, 72, 28], ⟨139, true, (40057/100000)⟩⟩, ⟨.polynomial 66, [76, 75, 12], ⟨378, true, (14417/50000)⟩⟩, ⟨.polynomial 67, [76, 75, 24], ⟨389, true, (327033/1000000)⟩⟩, ⟨.polynomial 68, [28, 72, 45], ⟨145, true, (345157/1000000)⟩⟩, ⟨.polynomial 69, [24, 32, 68], ⟨169, true, (167049/500000)⟩⟩, ⟨.polynomial 70, [46, 33, 50], ⟨189, true, (26541/62500)⟩⟩, ⟨.polynomial 0, [100, 97, 46, 40, 68], ⟨28, true, (61147/500000)⟩⟩]
def state23 : List Endpoint := [⟨28, true, (61147/500000)⟩, ⟨189, true, (26541/62500)⟩, ⟨169, true, (167049/500000)⟩, ⟨145, true, (345157/1000000)⟩, ⟨389, true, (327033/1000000)⟩, ⟨378, true, (14417/50000)⟩, ⟨139, true, (40057/100000)⟩, ⟨349, true, (36241/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [98, 97, 55, 12, 65], ⟨15, true, (120783/1000000)⟩⟩, ⟨.polynomial 71, [12, 4, 94, 87, 39], ⟨245, true, (24623/100000)⟩⟩, ⟨.polynomial 90, [47, 80, 17, 42, 69], ⟨345, true, (129359/1000000)⟩⟩, ⟨.polynomial 72, [102, 19, 23, 94, 16], ⟨27, true, (89939/500000)⟩⟩, ⟨.polynomial 91, [103, 56, 24, 77, 17], ⟨79, true, (15781/125000)⟩⟩, ⟨.polynomial 92, [48, 59, 100, 83, 72], ⟨489, true, (1774/15625)⟩⟩, ⟨.polynomial 73, [104, 24, 102, 37, 20], ⟨568, true, (154269/1000000)⟩⟩, ⟨.polynomial 11, [104, 61, 102, 81, 63], ⟨59, true, (54161/500000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (54161/500000)⟩, ⟨568, true, (154269/1000000)⟩, ⟨489, true, (1774/15625)⟩, ⟨79, true, (15781/125000)⟩, ⟨27, true, (89939/500000)⟩, ⟨345, true, (129359/1000000)⟩, ⟨245, true, (24623/100000)⟩, ⟨15, true, (120783/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 93, [18, 85, 98, 15, 70], ⟨359, true, (170917/1000000)⟩⟩, ⟨.polynomial 13, [99, 3, 96, 86, 71], ⟨589, true, (6861/62500)⟩⟩, ⟨.polynomial 75, [104, 2, 14, 57, 20, 108, 70], ⟨35, true, (139099/250000)⟩⟩, ⟨.polynomial 15, [96, 110, 87, 0, 19, 10, 79], ⟨137, true, (9423/50000)⟩⟩, ⟨.polynomial 16, [20, 4, 91, 27, 19, 111, 81], ⟨479, true, (121939/1000000)⟩⟩, ⟨.polynomial 17, [18, 5, 17, 112, 92, 111, 82], ⟨789, true, (14397/100000)⟩⟩, ⟨.polynomial 77, [108, 9, 18, 10, 24, 34, 74], ⟨37, true, (62773/200000)⟩⟩, ⟨.polynomial 19, [17, 56, 95, 27, 21, 111, 80], ⟨136, true, (64771/500000)⟩⟩]
def state25 : List Endpoint := [⟨136, true, (64771/500000)⟩, ⟨37, true, (62773/200000)⟩, ⟨789, true, (14397/100000)⟩, ⟨479, true, (121939/1000000)⟩, ⟨137, true, (9423/50000)⟩, ⟨35, true, (139099/250000)⟩, ⟨589, true, (6861/62500)⟩, ⟨359, true, (170917/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [28, 104, 17, 12, 113, 32, 81], ⟨127, true, (6673/40000)⟩⟩, ⟨.polynomial 94, [89, 24, 18, 101, 19, 100, 55], ⟨689, true, (77903/500000)⟩⟩, ⟨.polynomial 80, [16, 2, 52, 57, 110, 60, 56], ⟨256, true, (18407/100000)⟩⟩, ⟨.polynomial 24, [28, 98, 9, 36, 109, 24, 79], ⟨357, true, (175421/1000000)⟩⟩, ⟨.polynomial 30, [67, 95, 118, 112, 20, 54, 81], ⟨46, true, (69493/500000)⟩⟩, ⟨.polynomial 31, [33, 8, 116, 97, 118, 58, 77], ⟨47, true, (181003/1000000)⟩⟩, ⟨.polynomial 95, [123, 54, 33, 121, 68, 113, 58], ⟨24, true, (193841/1000000)⟩⟩, ⟨.polynomial 81, [35, 96, 24, 122, 120, 54, 88], ⟨157, true, (53471/500000)⟩⟩]
def state26 : List Endpoint := [⟨157, true, (53471/500000)⟩, ⟨24, true, (193841/1000000)⟩, ⟨47, true, (181003/1000000)⟩, ⟨46, true, (69493/500000)⟩, ⟨357, true, (175421/1000000)⟩, ⟨256, true, (18407/100000)⟩, ⟨689, true, (77903/500000)⟩, ⟨127, true, (6673/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨157, true, (53471/500000)⟩, ⟨24, true, (193841/1000000)⟩, ⟨47, true, (181003/1000000)⟩, ⟨46, true, (69493/500000)⟩, ⟨357, true, (175421/1000000)⟩, ⟨256, true, (18407/100000)⟩, ⟨689, true, (77903/500000)⟩, ⟨127, true, (6673/40000)⟩, ⟨136, true, (64771/500000)⟩, ⟨37, true, (62773/200000)⟩, ⟨789, true, (14397/100000)⟩, ⟨479, true, (121939/1000000)⟩, ⟨137, true, (9423/50000)⟩, ⟨589, true, (6861/62500)⟩, ⟨359, true, (170917/1000000)⟩, ⟨59, true, (54161/500000)⟩, ⟨568, true, (154269/1000000)⟩, ⟨489, true, (1774/15625)⟩, ⟨79, true, (15781/125000)⟩, ⟨27, true, (89939/500000)⟩, ⟨345, true, (129359/1000000)⟩, ⟨28, true, (61147/500000)⟩, ⟨378, true, (14417/50000)⟩, ⟨347, true, (63613/200000)⟩, ⟨239, true, (523607/1000000)⟩, ⟨234, true, (320183/1000000)⟩, ⟨18, true, (381657/1000000)⟩, ⟨78, false, (72739/125000)⟩, ⟨45, true, (104091/250000)⟩, ⟨237, true, (337607/1000000)⟩, ⟨678, true, (5117/50000)⟩, ⟨347, false, (530677/1000000)⟩, ⟨78, true, (25/64)⟩, ⟨467, true, (26413/200000)⟩, ⟨126, true, (231419/1000000)⟩, ⟨17, true, (379/3125)⟩, ⟨16, true, (195657/1000000)⟩, ⟨156, true, (87553/250000)⟩, ⟨67, true, (96931/500000)⟩, ⟨167, true, (113421/1000000)⟩, ⟨578, true, (201583/1000000)⟩, ⟨457, true, (75103/500000)⟩, ⟨179, true, (127677/1000000)⟩, ⟨357, false, (396757/1000000)⟩, ⟨134, false, (669217/1000000)⟩, ⟨123, true, (15453/50000)⟩, ⟨48, true, (318851/1000000)⟩, ⟨37, false, (154311/250000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 29, 32, 34, 35, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 56, 59, 60, 62, 63, 67, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 96, [28, 64, 70, 36, 46, 37, 59], ⟨146, true, (96169/500000)⟩⟩, ⟨.polynomial 33, [71, 36, 89, 69, 47, 1, 61], ⟨178, true, (159303/1000000)⟩⟩, ⟨.polynomial 97, [27, 41, 85, 76, 47, 35, 46], ⟨267, true, (88159/500000)⟩⟩, ⟨.polynomial 98, [94, 33, 32, 89, 22, 76, 50], ⟨268, true, (23347/250000)⟩⟩, ⟨.polynomial 36, [23, 93, 85], ⟨25, true, (182939/500000)⟩⟩, ⟨.polynomial 37, [14, 94, 9], ⟨35, true, (291143/500000)⟩⟩, ⟨.polynomial 37, [67, 95, 10], ⟨37, false, (304037/500000)⟩⟩, ⟨.polynomial 38, [9, 96, 48], ⟨45, true, (424209/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (424209/1000000)⟩, ⟨37, false, (304037/500000)⟩, ⟨35, true, (291143/500000)⟩, ⟨25, true, (182939/500000)⟩, ⟨268, true, (23347/250000)⟩, ⟨267, true, (88159/500000)⟩, ⟨178, true, (159303/1000000)⟩, ⟨146, true, (96169/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [11, 94, 75], ⟨48, true, (162493/500000)⟩⟩, ⟨.polynomial 83, [11, 27, 20], ⟨49, true, (42919/100000)⟩⟩, ⟨.polynomial 42, [48, 28, 73], ⟨69, true, (41311/100000)⟩⟩, ⟨.polynomial 84, [97, 68, 17], ⟨69, false, (627689/1000000)⟩⟩, ⟨.polynomial 99, [94, 8, 79], ⟨248, true, (69847/250000)⟩⟩, ⟨.polynomial 85, [94, 20, 13], ⟨125, true, (366767/1000000)⟩⟩, ⟨.polynomial 45, [48, 10, 78], ⟨128, true, (417807/1000000)⟩⟩, ⟨.polynomial 46, [12, 11, 45], ⟨278, true, (186023/500000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (186023/500000)⟩, ⟨128, true, (417807/1000000)⟩, ⟨125, true, (366767/1000000)⟩, ⟨248, true, (69847/250000)⟩, ⟨69, false, (627689/1000000)⟩, ⟨69, true, (41311/100000)⟩, ⟨49, true, (42919/100000)⟩, ⟨48, true, (162493/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [13, 95, 79], ⟨269, true, (181159/500000)⟩⟩, ⟨.polynomial 86, [21, 29, 17], ⟨135, true, (470823/1000000)⟩⟩, ⟨.polynomial 100, [91, 90, 24], ⟨389, true, (170903/500000)⟩⟩, ⟨.polynomial 87, [60, 87, 19], ⟨145, true, (87537/250000)⟩⟩, ⟨.polynomial 48, [88, 31, 62], ⟨149, true, (42827/125000)⟩⟩, ⟨.polynomial 50, [19, 63, 31], ⟨189, true, (8619/20000)⟩⟩, ⟨.polynomial 88, [44, 49], ⟨38, true, (124323/1000000)⟩⟩, ⟨.polynomial 51, [45, 66], ⟨358, true, (176511/1000000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (176511/1000000)⟩, ⟨38, true, (124323/1000000)⟩, ⟨189, true, (8619/20000)⟩, ⟨149, true, (42827/125000)⟩, ⟨145, true, (87537/250000)⟩, ⟨389, true, (170903/500000)⟩, ⟨135, true, (470823/1000000)⟩, ⟨269, true, (181159/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [49], ⟨123, true, (320183/1000000)⟩⟩, ⟨.polynomial 53, [5], ⟨134, false, (162463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 107, 115, 45, 17, 13, 96], ⟨478, true, (149389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [86, 67, 59, 116, 88, 3], ⟨357, false, (374141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 68, 60, 117, 115, 94, 6], ⟨179, true, (64429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [87, 93, 115, 65, 21, 9, 99], ⟨456, true, (82833/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [88, 94, 116, 66, 20, 9, 47], ⟨469, true, (90407/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [19, 94, 49, 69, 23, 1, 100], ⟨457, true, (9793/62500)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (9793/62500)⟩, ⟨469, true, (90407/500000)⟩, ⟨456, true, (82833/500000)⟩, ⟨179, true, (64429/500000)⟩, ⟨357, false, (374141/1000000)⟩, ⟨478, true, (149389/1000000)⟩, ⟨134, false, (162463/250000)⟩, ⟨123, true, (320183/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [20, 95, 50, 70, 120, 48, 45], ⟨578, true, (41057/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [60, 63, 119, 71, 121, 0], ⟨568, true, (7743/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [91, 40, 23, 120, 93, 49], ⟨56, false, (123239/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [92, 41, 24, 121, 126, 119, 59], ⟨236, true, (138689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [93, 42, 25, 122, 57, 114], ⟨268, true, (763/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [93, 113, 119, 1, 23, 19, 17], ⟨156, true, (184747/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [94, 114, 120, 2, 118, 52, 107], ⟨569, true, (32547/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [95, 115, 121, 3, 46, 51, 107], ⟨167, true, (58427/500000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (58427/500000)⟩, ⟨569, true, (32547/250000)⟩, ⟨156, true, (184747/500000)⟩, ⟨268, true, (763/8000)⟩, ⟨236, true, (138689/1000000)⟩, ⟨56, false, (123239/200000)⟩, ⟨568, true, (7743/50000)⟩, ⟨578, true, (41057/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, true, (58427/500000)⟩, ⟨569, true, (32547/250000)⟩, ⟨156, true, (184747/500000)⟩, ⟨268, true, (763/8000)⟩, ⟨236, true, (138689/1000000)⟩, ⟨56, false, (123239/200000)⟩, ⟨568, true, (7743/50000)⟩, ⟨578, true, (41057/200000)⟩, ⟨457, true, (9793/62500)⟩, ⟨469, true, (90407/500000)⟩, ⟨456, true, (82833/500000)⟩, ⟨179, true, (64429/500000)⟩, ⟨357, false, (374141/1000000)⟩, ⟨478, true, (149389/1000000)⟩, ⟨134, false, (162463/250000)⟩, ⟨123, true, (320183/1000000)⟩, ⟨358, true, (176511/1000000)⟩, ⟨38, true, (124323/1000000)⟩, ⟨389, true, (170903/500000)⟩, ⟨135, true, (470823/1000000)⟩, ⟨269, true, (181159/500000)⟩, ⟨278, true, (186023/500000)⟩, ⟨128, true, (417807/1000000)⟩, ⟨248, true, (69847/250000)⟩, ⟨69, false, (627689/1000000)⟩, ⟨48, true, (162493/500000)⟩, ⟨37, false, (304037/500000)⟩, ⟨35, true, (291143/500000)⟩, ⟨25, true, (182939/500000)⟩, ⟨178, true, (159303/1000000)⟩, ⟨146, true, (96169/500000)⟩, ⟨157, true, (53471/500000)⟩, ⟨24, true, (193841/1000000)⟩, ⟨47, true, (181003/1000000)⟩, ⟨256, true, (18407/100000)⟩, ⟨689, true, (77903/500000)⟩, ⟨136, true, (64771/500000)⟩, ⟨789, true, (14397/100000)⟩, ⟨479, true, (121939/1000000)⟩, ⟨137, true, (9423/50000)⟩, ⟨589, true, (6861/62500)⟩, ⟨59, true, (54161/500000)⟩, ⟨79, true, (15781/125000)⟩, ⟨27, true, (89939/500000)⟩, ⟨345, true, (129359/1000000)⟩, ⟨347, true, (63613/200000)⟩, ⟨239, true, (523607/1000000)⟩, ⟨234, true, (320183/1000000)⟩, ⟨18, true, (381657/1000000)⟩, ⟨347, false, (530677/1000000)⟩, ⟨78, true, (25/64)⟩, ⟨467, true, (26413/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 27, 28, 31, 33, 34, 35, 38, 39, 40, 41, 42, 45, 46, 48, 50, 51, 52, 53, 55, 58, 59, 60, 63, 64, 65, 66, 71, 72, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [59, 71, 3, 86, 43, 33, 50], ⟨67, true, (209737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [60, 72, 4, 87, 86, 9, 8], ⟨567, true, (4721/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 37, 22, 5, 96, 50, 93], ⟨16, true, (106161/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [59, 40, 86, 24, 97, 51, 94], ⟨17, true, (123627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [53, 55, 82, 84, 99, 36, 47], ⟨26, true, (125897/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [60, 73, 82, 41, 50, 77, 18], ⟨467, true, (133921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 37, 78, 14, 31, 98, 54], ⟨78, true, (400609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 18, 45, 79, 54, 22, 53], ⟨237, true, (353929/1000000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (353929/1000000)⟩, ⟨78, true, (400609/1000000)⟩, ⟨467, true, (133921/1000000)⟩, ⟨26, true, (125897/1000000)⟩, ⟨17, true, (123627/1000000)⟩, ⟨16, true, (106161/500000)⟩, ⟨567, true, (4721/40000)⟩, ⟨67, true, (209737/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 19, 46, 80, 31, 30, 90], ⟨278, true, (378277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 20, 47, 81, 80, 77, 44], ⟨678, true, (103419/1000000)⟩⟩, ⟨.polynomial 55, [43, 103, 18], ⟨45, true, (430691/1000000)⟩⟩, ⟨.polynomial 56, [104, 4, 18], ⟨58, true, (349447/500000)⟩⟩, ⟨.polynomial 56, [75, 105, 5], ⟨578, false, (191443/500000)⟩⟩, ⟨.polynomial 57, [10, 103, 81], ⟨18, true, (199161/500000)⟩⟩, ⟨.polynomial 58, [13, 56, 81], ⟨69, true, (85797/200000)⟩⟩, ⟨.polynomial 101, [14, 105, 5], ⟨78, true, (101539/250000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (101539/250000)⟩, ⟨69, true, (85797/200000)⟩, ⟨18, true, (199161/500000)⟩, ⟨578, false, (191443/500000)⟩, ⟨58, true, (349447/500000)⟩, ⟨45, true, (430691/1000000)⟩, ⟨678, true, (103419/1000000)⟩, ⟨278, true, (378277/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [20, 102, 96], ⟨234, true, (324689/1000000)⟩⟩, ⟨.polynomial 60, [9, 100, 92], ⟨239, true, (539929/1000000)⟩⟩, ⟨.polynomial 61, [52, 21, 24], ⟨258, true, (86861/200000)⟩⟩, ⟨.polynomial 63, [99, 97, 13], ⟨347, true, (319921/1000000)⟩⟩, ⟨.polynomial 64, [100, 96, 29], ⟨349, true, (183407/500000)⟩⟩, ⟨.polynomial 65, [60, 96, 32], ⟨139, true, (205159/500000)⟩⟩, ⟨.polynomial 66, [100, 99, 12], ⟨378, true, (289419/1000000)⟩⟩, ⟨.polynomial 68, [31, 95, 54], ⟨145, true, (35663/100000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (35663/100000)⟩, ⟨378, true, (289419/1000000)⟩, ⟨139, true, (205159/500000)⟩, ⟨349, true, (183407/500000)⟩, ⟨347, true, (319921/1000000)⟩, ⟨258, true, (86861/200000)⟩, ⟨239, true, (539929/1000000)⟩, ⟨234, true, (324689/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 69, [24, 35, 91], ⟨169, true, (42339/125000)⟩⟩, ⟨.polynomial 70, [54, 36, 62], ⟨189, true, (432131/1000000)⟩⟩, ⟨.polynomial 0, [121, 14, 54, 43, 91], ⟨28, true, (31513/250000)⟩⟩, ⟨.polynomial 1, [15, 118, 68, 13, 88], ⟨15, true, (61691/500000)⟩⟩, ⟨.polynomial 71, [11, 4, 115, 72, 42], ⟨245, true, (265651/1000000)⟩⟩, ⟨.polynomial 90, [56, 103, 18, 45, 92], ⟨345, true, (148517/1000000)⟩⟩, ⟨.polynomial 72, [123, 21, 14, 115, 17], ⟨27, true, (47633/250000)⟩⟩, ⟨.polynomial 91, [124, 68, 15, 100, 18], ⟨79, true, (133621/1000000)⟩⟩]
def state35 : List Endpoint := [⟨79, true, (133621/1000000)⟩, ⟨27, true, (47633/250000)⟩, ⟨345, true, (148517/1000000)⟩, ⟨245, true, (265651/1000000)⟩, ⟨15, true, (61691/500000)⟩, ⟨28, true, (31513/250000)⟩, ⟨189, true, (432131/1000000)⟩, ⟨169, true, (42339/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨79, true, (133621/1000000)⟩, ⟨27, true, (47633/250000)⟩, ⟨345, true, (148517/1000000)⟩, ⟨245, true, (265651/1000000)⟩, ⟨15, true, (61691/500000)⟩, ⟨28, true, (31513/250000)⟩, ⟨189, true, (432131/1000000)⟩, ⟨169, true, (42339/125000)⟩, ⟨378, true, (289419/1000000)⟩, ⟨139, true, (205159/500000)⟩, ⟨349, true, (183407/500000)⟩, ⟨347, true, (319921/1000000)⟩, ⟨258, true, (86861/200000)⟩, ⟨239, true, (539929/1000000)⟩, ⟨234, true, (324689/1000000)⟩, ⟨78, true, (101539/250000)⟩, ⟨69, true, (85797/200000)⟩, ⟨18, true, (199161/500000)⟩, ⟨58, true, (349447/500000)⟩, ⟨45, true, (430691/1000000)⟩, ⟨678, true, (103419/1000000)⟩, ⟨278, true, (378277/1000000)⟩, ⟨237, true, (353929/1000000)⟩, ⟨26, true, (125897/1000000)⟩, ⟨17, true, (123627/1000000)⟩, ⟨16, true, (106161/500000)⟩, ⟨567, true, (4721/40000)⟩, ⟨67, true, (209737/1000000)⟩, ⟨569, true, (32547/250000)⟩, ⟨156, true, (184747/500000)⟩, ⟨236, true, (138689/1000000)⟩, ⟨56, false, (123239/200000)⟩, ⟨578, true, (41057/200000)⟩, ⟨457, true, (9793/62500)⟩, ⟨456, true, (82833/500000)⟩, ⟨179, true, (64429/500000)⟩, ⟨357, false, (374141/1000000)⟩, ⟨478, true, (149389/1000000)⟩, ⟨134, false, (162463/250000)⟩, ⟨123, true, (320183/1000000)⟩, ⟨38, true, (124323/1000000)⟩, ⟨389, true, (170903/500000)⟩, ⟨135, true, (470823/1000000)⟩, ⟨69, false, (627689/1000000)⟩, ⟨48, true, (162493/500000)⟩, ⟨37, false, (304037/500000)⟩, ⟨25, true, (182939/500000)⟩, ⟨146, true, (96169/500000)⟩, ⟨689, true, (77903/500000)⟩, ⟨589, true, (6861/62500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 56, 57, 58, 60, 62, 67, 72, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 92, [44, 49, 86, 71, 60], ⟨489, true, (114339/1000000)⟩⟩, ⟨.polynomial 11, [89, 50, 87, 68, 51], ⟨59, true, (21667/200000)⟩⟩, ⟨.polynomial 12, [15, 51, 83, 43, 55], ⟨359, true, (22053/125000)⟩⟩, ⟨.polynomial 13, [84, 2, 82, 73, 58], ⟨589, true, (6877/62500)⟩⟩, ⟨.polynomial 75, [89, 2, 45, 50, 17, 22, 57], ⟨35, true, (584701/1000000)⟩⟩, ⟨.polynomial 15, [83, 94, 74, 0, 16, 9, 66], ⟨137, true, (38761/200000)⟩⟩, ⟨.polynomial 16, [17, 4, 78, 25, 16, 95, 68], ⟨479, true, (124161/1000000)⟩⟩, ⟨.polynomial 102, [27, 5, 55, 96, 71, 25, 38], ⟨789, true, (147179/1000000)⟩⟩]
def state36 : List Endpoint := [⟨789, true, (147179/1000000)⟩, ⟨479, true, (124161/1000000)⟩, ⟨137, true, (38761/200000)⟩, ⟨35, true, (584701/1000000)⟩, ⟨589, true, (6877/62500)⟩, ⟨359, true, (22053/125000)⟩, ⟨59, true, (21667/200000)⟩, ⟨489, true, (114339/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 76, [93, 24, 49, 31, 21, 95, 61], ⟨36, true, (75951/500000)⟩⟩, ⟨.polynomial 77, [94, 9, 50, 10, 22, 24, 62], ⟨37, true, (13547/40000)⟩⟩, ⟨.polynomial 19, [17, 50, 83, 27, 19, 97, 68], ⟨136, true, (133843/1000000)⟩⟩, ⟨.polynomial 79, [28, 91, 17, 12, 99, 32, 69], ⟨127, true, (176337/1000000)⟩⟩, ⟨.polynomial 94, [77, 22, 18, 89, 19, 88, 50], ⟨689, true, (162809/1000000)⟩⟩, ⟨.polynomial 80, [16, 2, 47, 52, 96, 55, 51], ⟨256, true, (50929/250000)⟩⟩, ⟨.polynomial 24, [26, 86, 10, 36, 95, 22, 67], ⟨357, true, (91319/500000)⟩⟩, ⟨.polynomial 103, [45, 84, 90, 99, 37, 62, 53], ⟨267, true, (93741/500000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (93741/500000)⟩, ⟨357, true, (91319/500000)⟩, ⟨256, true, (50929/250000)⟩, ⟨689, true, (162809/1000000)⟩, ⟨127, true, (176337/1000000)⟩, ⟨136, true, (133843/1000000)⟩, ⟨37, true, (13547/40000)⟩, ⟨36, true, (75951/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 30, [62, 84, 34, 99, 21, 50, 70], ⟨46, true, (142859/1000000)⟩⟩, ⟨.polynomial 31, [34, 10, 103, 86, 105, 54, 67], ⟨47, true, (185349/1000000)⟩⟩, ⟨.polynomial 81, [35, 84, 24, 107, 106, 50, 76], ⟨157, true, (13737/125000)⟩⟩, ⟨.polynomial 96, [38, 84, 90, 44, 63, 48, 79], ⟨146, true, (205227/1000000)⟩⟩, ⟨.polynomial 33, [91, 44, 38, 89, 64, 1, 81], ⟨178, true, (162621/1000000)⟩⟩, ⟨.polynomial 98, [112, 41, 43, 108, 22, 95, 66], ⟨268, true, (6193/62500)⟩⟩, ⟨.polynomial 104, [111, 9, 37, 50, 40, 86, 65], ⟨578, true, (26489/125000)⟩⟩, ⟨.polynomial 36, [24, 112, 105], ⟨25, true, (94133/250000)⟩⟩]
def state38 : List Endpoint := [⟨25, true, (94133/250000)⟩, ⟨578, true, (26489/125000)⟩, ⟨268, true, (6193/62500)⟩, ⟨178, true, (162621/1000000)⟩, ⟨146, true, (205227/1000000)⟩, ⟨157, true, (13737/125000)⟩, ⟨47, true, (185349/1000000)⟩, ⟨46, true, (142859/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨25, true, (94133/250000)⟩, ⟨578, true, (26489/125000)⟩, ⟨268, true, (6193/62500)⟩, ⟨178, true, (162621/1000000)⟩, ⟨146, true, (205227/1000000)⟩, ⟨157, true, (13737/125000)⟩, ⟨47, true, (185349/1000000)⟩, ⟨46, true, (142859/1000000)⟩, ⟨267, true, (93741/500000)⟩, ⟨357, true, (91319/500000)⟩, ⟨256, true, (50929/250000)⟩, ⟨689, true, (162809/1000000)⟩, ⟨127, true, (176337/1000000)⟩, ⟨136, true, (133843/1000000)⟩, ⟨37, true, (13547/40000)⟩, ⟨36, true, (75951/500000)⟩, ⟨789, true, (147179/1000000)⟩, ⟨479, true, (124161/1000000)⟩, ⟨137, true, (38761/200000)⟩, ⟨359, true, (22053/125000)⟩, ⟨59, true, (21667/200000)⟩, ⟨489, true, (114339/1000000)⟩, ⟨79, true, (133621/1000000)⟩, ⟨27, true, (47633/250000)⟩, ⟨345, true, (148517/1000000)⟩, ⟨169, true, (42339/125000)⟩, ⟨378, true, (289419/1000000)⟩, ⟨347, true, (319921/1000000)⟩, ⟨239, true, (539929/1000000)⟩, ⟨234, true, (324689/1000000)⟩, ⟨78, true, (101539/250000)⟩, ⟨18, true, (199161/500000)⟩, ⟨678, true, (103419/1000000)⟩, ⟨16, true, (106161/500000)⟩, ⟨567, true, (4721/40000)⟩, ⟨67, true, (209737/1000000)⟩, ⟨56, false, (123239/200000)⟩, ⟨457, true, (9793/62500)⟩, ⟨179, true, (64429/500000)⟩, ⟨357, false, (374141/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 31, 32, 35, 37, 38, 39, 41, 44, 49, 50, 51, 55, 57, 59, 60, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 82, [15, 7, 66], ⟨34, true, (387761/1000000)⟩⟩, ⟨.polynomial 37, [15, 76, 10], ⟨35, true, (614313/1000000)⟩⟩, ⟨.polynomial 37, [53, 77, 11], ⟨37, false, (600857/1000000)⟩⟩, ⟨.polynomial 38, [9, 78, 40], ⟨45, true, (435037/1000000)⟩⟩, ⟨.polynomial 39, [11, 77, 61], ⟨48, true, (328859/1000000)⟩⟩, ⟨.polynomial 83, [11, 27, 22], ⟨49, true, (443131/1000000)⟩⟩, ⟨.polynomial 105, [81, 55, 7], ⟨78, false, (571583/1000000)⟩⟩, ⟨.polynomial 105, [82, 37, 8], ⟨58, true, (177767/250000)⟩⟩]
def state39 : List Endpoint := [⟨58, true, (177767/250000)⟩, ⟨78, false, (571583/1000000)⟩, ⟨49, true, (443131/1000000)⟩, ⟨48, true, (328859/1000000)⟩, ⟨45, true, (435037/1000000)⟩, ⟨37, false, (600857/1000000)⟩, ⟨35, true, (614313/1000000)⟩, ⟨34, true, (387761/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [43, 30, 61], ⟨69, true, (218179/500000)⟩⟩, ⟨.polynomial 84, [82, 56, 20], ⟨69, false, (310343/500000)⟩⟩, ⟨.polynomial 99, [80, 12, 67], ⟨248, true, (8909/31250)⟩⟩, ⟨.polynomial 85, [80, 23, 16], ⟨125, true, (379233/1000000)⟩⟩, ⟨.polynomial 46, [20, 14, 44], ⟨278, true, (389989/1000000)⟩⟩, ⟨.polynomial 47, [21, 80, 66], ⟨269, true, (186741/500000)⟩⟩, ⟨.polynomial 106, [80, 27, 18], ⟨134, true, (43207/100000)⟩⟩, ⟨.polynomial 86, [24, 33, 20], ⟨135, true, (486339/1000000)⟩⟩]
def state40 : List Endpoint := [⟨135, true, (486339/1000000)⟩, ⟨134, true, (43207/100000)⟩, ⟨269, true, (186741/500000)⟩, ⟨278, true, (389989/1000000)⟩, ⟨125, true, (379233/1000000)⟩, ⟨248, true, (8909/31250)⟩, ⟨69, false, (310343/500000)⟩, ⟨69, true, (218179/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 100, [79, 78, 27], ⟨389, true, (348809/1000000)⟩⟩, ⟨.polynomial 87, [54, 75, 22], ⟨145, true, (11237/31250)⟩⟩, ⟨.polynomial 48, [76, 35, 56], ⟨149, true, (346019/1000000)⟩⟩, ⟨.polynomial 88, [45, 12], ⟨38, true, (127711/1000000)⟩⟩, ⟨.polynomial 51, [46, 59], ⟨358, true, (18357/100000)⟩⟩, ⟨.polynomial 52, [50], ⟨123, true, (324689/1000000)⟩⟩, ⟨.polynomial 53, [4], ⟨134, false, (20013/31250)⟩⟩, ⟨.polynomial 53, [8], ⟨145, false, (56793/100000)⟩⟩]
def state41 : List Endpoint := [⟨145, false, (56793/100000)⟩, ⟨134, false, (20013/31250)⟩, ⟨123, true, (324689/1000000)⟩, ⟨358, true, (18357/100000)⟩, ⟨38, true, (127711/1000000)⟩, ⟨149, true, (346019/1000000)⟩, ⟨145, true, (11237/31250)⟩, ⟨389, true, (348809/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 89, [8], ⟨345, false, (513661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [77, 94, 100, 48, 20, 14, 85], ⟨478, true, (150679/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [62, 60, 61, 101, 100, 82, 51], ⟨179, true, (32521/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [76, 28, 57, 102, 78, 6], ⟨357, false, (357861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [76, 82, 101, 61, 24, 10, 88], ⟨456, true, (168169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [77, 83, 102, 62, 23, 10, 50], ⟨469, true, (183561/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [20, 83, 52, 65, 26, 1, 89], ⟨457, true, (160431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [24, 63, 104, 66, 31, 100, 75], ⟨256, false, (467643/1000000)⟩⟩]
def state42 : List Endpoint := [⟨256, false, (467643/1000000)⟩, ⟨457, true, (160431/1000000)⟩, ⟨469, true, (183561/1000000)⟩, ⟨456, true, (168169/1000000)⟩, ⟨357, false, (357861/1000000)⟩, ⟨179, true, (32521/250000)⟩, ⟨478, true, (150679/1000000)⟩, ⟨345, false, (513661/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [25, 64, 105, 67, 24, 33], ⟨568, true, (32627/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [80, 44, 24, 106, 82, 53], ⟨56, false, (609191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [81, 45, 25, 107, 111, 106, 62], ⟨236, true, (140421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [81, 101, 105, 0, 23, 19, 17], ⟨156, true, (380213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [82, 102, 106, 1, 105, 45, 5], ⟨567, true, (119977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [83, 103, 107, 2, 105, 56, 96], ⟨569, true, (32741/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [84, 104, 108, 3, 50, 56, 96], ⟨167, true, (118947/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [84, 96, 41, 109, 62, 45, 69], ⟨67, true, (217193/1000000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (217193/1000000)⟩, ⟨167, true, (118947/1000000)⟩, ⟨569, true, (32741/250000)⟩, ⟨567, true, (119977/1000000)⟩, ⟨156, true, (380213/1000000)⟩, ⟨236, true, (140421/1000000)⟩, ⟨56, false, (609191/1000000)⟩, ⟨568, true, (32627/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [83, 51, 26, 42, 116, 71, 114], ⟨16, true, (2231/10000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [84, 57, 108, 28, 117, 72, 115], ⟨17, true, (31349/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [84, 96, 105, 55, 69, 100, 16], ⟨467, true, (134773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 48, 101, 12, 38, 35, 74], ⟨78, true, (102767/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 49, 102, 13, 19, 21], ⟨347, false, (247869/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [86, 18, 62, 103, 74, 23, 73], ⟨237, true, (72079/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [87, 19, 63, 104, 103, 100, 57], ⟨678, true, (5229/50000)⟩⟩, ⟨.polynomial 55, [53, 122, 16], ⟨45, true, (21939/50000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (21939/50000)⟩, ⟨678, true, (5229/50000)⟩, ⟨237, true, (72079/200000)⟩, ⟨347, false, (247869/500000)⟩, ⟨78, true, (102767/250000)⟩, ⟨467, true, (134773/1000000)⟩, ⟨17, true, (31349/250000)⟩, ⟨16, true, (2231/10000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨45, true, (21939/50000)⟩, ⟨678, true, (5229/50000)⟩, ⟨237, true, (72079/200000)⟩, ⟨347, false, (247869/500000)⟩, ⟨78, true, (102767/250000)⟩, ⟨467, true, (134773/1000000)⟩, ⟨17, true, (31349/250000)⟩, ⟨16, true, (2231/10000)⟩, ⟨67, true, (217193/1000000)⟩, ⟨167, true, (118947/1000000)⟩, ⟨569, true, (32741/250000)⟩, ⟨567, true, (119977/1000000)⟩, ⟨156, true, (380213/1000000)⟩, ⟨236, true, (140421/1000000)⟩, ⟨56, false, (609191/1000000)⟩, ⟨568, true, (32627/200000)⟩, ⟨256, false, (467643/1000000)⟩, ⟨457, true, (160431/1000000)⟩, ⟨469, true, (183561/1000000)⟩, ⟨456, true, (168169/1000000)⟩, ⟨357, false, (357861/1000000)⟩, ⟨179, true, (32521/250000)⟩, ⟨478, true, (150679/1000000)⟩, ⟨134, false, (20013/31250)⟩, ⟨123, true, (324689/1000000)⟩, ⟨358, true, (18357/100000)⟩, ⟨38, true, (127711/1000000)⟩, ⟨389, true, (348809/1000000)⟩, ⟨135, true, (486339/1000000)⟩, ⟨134, true, (43207/100000)⟩, ⟨269, true, (186741/500000)⟩, ⟨69, false, (310343/500000)⟩, ⟨48, true, (328859/1000000)⟩, ⟨37, false, (600857/1000000)⟩, ⟨35, true, (614313/1000000)⟩, ⟨34, true, (387761/1000000)⟩, ⟨25, true, (94133/250000)⟩, ⟨578, true, (26489/125000)⟩, ⟨268, true, (6193/62500)⟩, ⟨178, true, (162621/1000000)⟩, ⟨146, true, (205227/1000000)⟩, ⟨157, true, (13737/125000)⟩, ⟨267, true, (93741/500000)⟩, ⟨256, true, (50929/250000)⟩, ⟨689, true, (162809/1000000)⟩, ⟨789, true, (147179/1000000)⟩, ⟨137, true, (38761/200000)⟩, ⟨59, true, (21667/200000)⟩, ⟨79, true, (133621/1000000)⟩, ⟨345, true, (148517/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 31, 32, 33, 34, 38, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 58, 59, 64, 66, 68, 70, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [85, 4, 37], ⟨58, true, (35799/50000)⟩⟩, ⟨.polynomial 56, [60, 86, 5], ⟨578, false, (372427/1000000)⟩⟩, ⟨.polynomial 57, [9, 85, 66], ⟨18, true, (4091/10000)⟩⟩, ⟨.polynomial 58, [11, 51, 66], ⟨69, true, (221907/500000)⟩⟩, ⟨.polynomial 101, [12, 87, 5], ⟨78, true, (414773/1000000)⟩⟩, ⟨.polynomial 107, [88, 1, 49], ⟨89, true, (699623/1000000)⟩⟩, ⟨.polynomial 59, [19, 86, 82], ⟨234, true, (326421/1000000)⟩⟩, ⟨.polynomial 60, [9, 84, 78], ⟨239, true, (109279/200000)⟩⟩]
def state45 : List Endpoint := [⟨239, true, (109279/200000)⟩, ⟨234, true, (326421/1000000)⟩, ⟨89, true, (699623/1000000)⟩, ⟨78, true, (414773/1000000)⟩, ⟨69, true, (221907/500000)⟩, ⟨18, true, (4091/10000)⟩, ⟨578, false, (372427/1000000)⟩, ⟨58, true, (35799/50000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 61, [51, 46, 23], ⟨258, true, (465939/1000000)⟩⟩, ⟨.polynomial 108, [51, 47, 10], ⟨278, true, (7823/20000)⟩⟩, ⟨.polynomial 63, [86, 84, 15], ⟨347, true, (320773/1000000)⟩⟩, ⟨.polynomial 64, [87, 83, 29], ⟨349, true, (369561/1000000)⟩⟩, ⟨.polynomial 65, [58, 83, 33], ⟨139, true, (416889/1000000)⟩⟩, ⟨.polynomial 66, [87, 86, 14], ⟨378, true, (14529/50000)⟩⟩, ⟨.polynomial 68, [31, 82, 55], ⟨145, true, (363327/1000000)⟩⟩, ⟨.polynomial 69, [24, 36, 78], ⟨169, true, (342031/1000000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (342031/1000000)⟩, ⟨145, true, (363327/1000000)⟩, ⟨378, true, (14529/50000)⟩, ⟨139, true, (416889/1000000)⟩, ⟨349, true, (369561/1000000)⟩, ⟨347, true, (320773/1000000)⟩, ⟨278, true, (7823/20000)⟩, ⟨258, true, (465939/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 70, [55, 37, 61], ⟨189, true, (109971/250000)⟩⟩, ⟨.polynomial 0, [104, 16, 53, 43, 78], ⟨28, true, (130831/1000000)⟩⟩, ⟨.polynomial 1, [17, 102, 65, 15, 75], ⟨15, true, (126533/1000000)⟩⟩, ⟨.polynomial 71, [12, 4, 100, 68, 42], ⟨245, true, (287087/1000000)⟩⟩, ⟨.polynomial 90, [54, 90, 20, 45, 79], ⟨345, true, (78539/500000)⟩⟩, ⟨.polynomial 6, [20, 90, 68, 91, 81], ⟨589, true, (111103/1000000)⟩⟩, ⟨.polynomial 72, [107, 12, 17, 101, 20], ⟨27, true, (201249/1000000)⟩⟩, ⟨.polynomial 91, [108, 68, 18, 88, 21], ⟨79, true, (70163/500000)⟩⟩]
def state47 : List Endpoint := [⟨79, true, (70163/500000)⟩, ⟨27, true, (201249/1000000)⟩, ⟨589, true, (111103/1000000)⟩, ⟨345, true, (78539/500000)⟩, ⟨245, true, (287087/1000000)⟩, ⟨15, true, (126533/1000000)⟩, ⟨28, true, (130831/1000000)⟩, ⟨189, true, (109971/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [108, 2, 18, 90, 74], ⟨59, true, (109271/1000000)⟩⟩, ⟨.polynomial 12, [17, 3, 103, 52, 78], ⟨359, true, (18029/100000)⟩⟩, ⟨.polynomial 15, [55, 111, 94, 60, 15, 7, 86], ⟨137, true, (199857/1000000)⟩⟩, ⟨.polynomial 16, [16, 2, 98, 27, 15, 112, 88], ⟨479, true, (62879/500000)⟩⟩, ⟨.polynomial 102, [29, 3, 72, 113, 91, 27, 42], ⟨789, true, (30583/200000)⟩⟩, ⟨.polynomial 77, [111, 5, 56, 6, 21, 24, 82], ⟨37, true, (176771/500000)⟩⟩, ⟨.polynomial 19, [14, 56, 102, 27, 17, 113, 87], ⟨136, true, (137477/1000000)⟩⟩, ⟨.polynomial 109, [101, 61, 9, 111, 100, 69, 47], ⟨489, true, (58037/500000)⟩⟩]
def state48 : List Endpoint := [⟨489, true, (58037/500000)⟩, ⟨136, true, (137477/1000000)⟩, ⟨37, true, (176771/500000)⟩, ⟨789, true, (30583/200000)⟩, ⟨479, true, (62879/500000)⟩, ⟨137, true, (199857/1000000)⟩, ⟨359, true, (18029/100000)⟩, ⟨59, true, (109271/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 79, [29, 109, 15, 9, 116, 22, 89], ⟨127, true, (18591/100000)⟩⟩, ⟨.polynomial 94, [97, 21, 16, 109, 17, 108, 56], ⟨689, true, (33443/200000)⟩⟩, ⟨.polynomial 80, [14, 3, 53, 58, 114, 62, 57], ⟨256, true, (108757/500000)⟩⟩, ⟨.polynomial 24, [26, 106, 13, 37, 113, 21, 88], ⟨357, true, (5863/31250)⟩⟩, ⟨.polynomial 103, [49, 104, 110, 117, 38, 76, 59], ⟨267, true, (199691/1000000)⟩⟩, ⟨.polynomial 30, [73, 104, 36, 117, 19, 56, 91], ⟨46, true, (73633/500000)⟩⟩, ⟨.polynomial 31, [35, 10, 32, 106, 122, 60, 88], ⟨47, true, (189167/1000000)⟩⟩, ⟨.polynomial 95, [126, 56, 32, 124, 74, 118, 59], ⟨24, true, (56823/250000)⟩⟩]
def state49 : List Endpoint := [⟨24, true, (56823/250000)⟩, ⟨47, true, (189167/1000000)⟩, ⟨46, true, (73633/500000)⟩, ⟨267, true, (199691/1000000)⟩, ⟨357, true, (5863/31250)⟩, ⟨256, true, (108757/500000)⟩, ⟨689, true, (33443/200000)⟩, ⟨127, true, (18591/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨24, true, (56823/250000)⟩, ⟨47, true, (189167/1000000)⟩, ⟨46, true, (73633/500000)⟩, ⟨267, true, (199691/1000000)⟩, ⟨357, true, (5863/31250)⟩, ⟨256, true, (108757/500000)⟩, ⟨689, true, (33443/200000)⟩, ⟨127, true, (18591/100000)⟩, ⟨489, true, (58037/500000)⟩, ⟨136, true, (137477/1000000)⟩, ⟨37, true, (176771/500000)⟩, ⟨789, true, (30583/200000)⟩, ⟨137, true, (199857/1000000)⟩, ⟨359, true, (18029/100000)⟩, ⟨59, true, (109271/1000000)⟩, ⟨79, true, (70163/500000)⟩, ⟨27, true, (201249/1000000)⟩, ⟨345, true, (78539/500000)⟩, ⟨189, true, (109971/250000)⟩, ⟨169, true, (342031/1000000)⟩, ⟨378, true, (14529/50000)⟩, ⟨347, true, (320773/1000000)⟩, ⟨239, true, (109279/200000)⟩, ⟨234, true, (326421/1000000)⟩, ⟨78, true, (414773/1000000)⟩, ⟨18, true, (4091/10000)⟩, ⟨58, true, (35799/50000)⟩, ⟨45, true, (21939/50000)⟩, ⟨678, true, (5229/50000)⟩, ⟨237, true, (72079/200000)⟩, ⟨347, false, (247869/500000)⟩, ⟨467, true, (134773/1000000)⟩, ⟨17, true, (31349/250000)⟩, ⟨16, true, (2231/10000)⟩, ⟨67, true, (217193/1000000)⟩, ⟨569, true, (32741/250000)⟩, ⟨567, true, (119977/1000000)⟩, ⟨156, true, (380213/1000000)⟩, ⟨56, false, (609191/1000000)⟩, ⟨457, true, (160431/1000000)⟩, ⟨456, true, (168169/1000000)⟩, ⟨357, false, (357861/1000000)⟩, ⟨179, true, (32521/250000)⟩, ⟨69, false, (310343/500000)⟩, ⟨48, true, (328859/1000000)⟩, ⟨37, false, (600857/1000000)⟩, ⟨578, true, (26489/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 23, 24, 26, 29, 32, 33, 35, 37, 39, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 54, 57, 59, 60, 61, 71, 72, 73, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 81, [25, 62, 18, 82, 81, 46, 54], ⟨157, true, (22513/200000)⟩⟩, ⟨.polynomial 96, [28, 62, 68, 34, 45, 38, 57], ⟨146, true, (212883/1000000)⟩⟩, ⟨.polynomial 33, [69, 34, 28, 67, 46, 1, 59], ⟨178, true, (41763/250000)⟩⟩, ⟨.polynomial 98, [87, 31, 32, 83, 19, 73, 48], ⟨268, true, (103117/1000000)⟩⟩, ⟨.polynomial 104, [86, 10, 28, 39, 30, 64, 47], ⟨578, true, (219849/1000000)⟩⟩, ⟨.polynomial 110, [32, 65, 45, 20, 7, 67, 43], ⟨479, true, (32051/250000)⟩⟩, ⟨.polynomial 36, [22, 88, 82], ⟨25, true, (387249/1000000)⟩⟩, ⟨.polynomial 37, [17, 89, 11], ⟨35, true, (317079/500000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (317079/500000)⟩, ⟨25, true, (387249/1000000)⟩, ⟨479, true, (32051/250000)⟩, ⟨578, true, (219849/1000000)⟩, ⟨268, true, (103117/1000000)⟩, ⟨178, true, (41763/250000)⟩, ⟨146, true, (212883/1000000)⟩, ⟨157, true, (22513/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [66, 90, 12], ⟨37, false, (595879/1000000)⟩⟩, ⟨.polynomial 38, [10, 91, 48], ⟨45, true, (221299/500000)⟩⟩, ⟨.polynomial 39, [12, 90, 74], ⟨48, true, (166633/500000)⟩⟩, ⟨.polynomial 83, [12, 26, 5], ⟨49, true, (457697/1000000)⟩⟩, ⟨.polynomial 105, [94, 68, 7], ⟨78, false, (281823/500000)⟩⟩, ⟨.polynomial 105, [95, 37, 8], ⟨58, true, (363811/500000)⟩⟩, ⟨.polynomial 42, [48, 29, 74], ⟨69, true, (450519/1000000)⟩⟩, ⟨.polynomial 84, [95, 69, 21], ⟨69, false, (15407/25000)⟩⟩]
def state51 : List Endpoint := [⟨69, false, (15407/25000)⟩, ⟨69, true, (450519/1000000)⟩, ⟨58, true, (363811/500000)⟩, ⟨78, false, (281823/500000)⟩, ⟨49, true, (457697/1000000)⟩, ⟨48, true, (166633/500000)⟩, ⟨45, true, (221299/500000)⟩, ⟨37, false, (595879/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 99, [93, 12, 80], ⟨248, true, (289117/1000000)⟩⟩, ⟨.polynomial 85, [93, 24, 16], ⟨125, true, (15659/40000)⟩⟩, ⟨.polynomial 46, [21, 14, 46], ⟨278, true, (101847/250000)⟩⟩, ⟨.polynomial 47, [22, 93, 79], ⟨269, true, (385691/1000000)⟩⟩, ⟨.polynomial 106, [93, 29, 18], ⟨134, true, (2771/6250)⟩⟩, ⟨.polynomial 86, [25, 33, 20], ⟨135, true, (250019/500000)⟩⟩, ⟨.polynomial 100, [92, 91, 28], ⟨389, true, (70643/200000)⟩⟩, ⟨.polynomial 87, [62, 88, 22], ⟨145, true, (91499/250000)⟩⟩]
def state52 : List Endpoint := [⟨145, true, (91499/250000)⟩, ⟨389, true, (70643/200000)⟩, ⟨135, true, (250019/500000)⟩, ⟨134, true, (2771/6250)⟩, ⟨269, true, (385691/1000000)⟩, ⟨278, true, (101847/250000)⟩, ⟨125, true, (15659/40000)⟩, ⟨248, true, (289117/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 48, [89, 18, 66], ⟨149, true, (43911/125000)⟩⟩, ⟨.polynomial 88, [45, 12], ⟨38, true, (65239/500000)⟩⟩, ⟨.polynomial 51, [46, 67], ⟨358, true, (18893/100000)⟩⟩, ⟨.polynomial 52, [50], ⟨123, true, (326421/1000000)⟩⟩, ⟨.polynomial 53, [4], ⟨134, false, (158501/250000)⟩⟩, ⟨.polynomial 53, [8], ⟨145, false, (3479/6250)⟩⟩, ⟨.polynomial 89, [8], ⟨345, false, (249981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 107, 113, 47, 20, 14, 98], ⟨478, true, (18977/125000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (18977/125000)⟩, ⟨345, false, (249981/500000)⟩, ⟨145, false, (3479/6250)⟩, ⟨134, false, (158501/250000)⟩, ⟨123, true, (326421/1000000)⟩, ⟨358, true, (18893/100000)⟩, ⟨38, true, (65239/500000)⟩, ⟨149, true, (43911/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [70, 68, 66, 114, 113, 95, 51], ⟨179, true, (131017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [89, 28, 57, 115, 91, 6], ⟨357, false, (13947/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [89, 95, 114, 67, 24, 10, 101], ⟨456, true, (33979/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [90, 96, 115, 68, 23, 10, 43], ⟨469, true, (187317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [20, 96, 51, 70, 26, 1, 102], ⟨457, true, (32653/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [24, 65, 117, 71, 30, 113, 88], ⟨256, false, (114479/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [25, 66, 118, 72, 24, 33], ⟨568, true, (85639/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [93, 45, 24, 119, 95, 53], ⟨56, false, (120937/200000)⟩⟩]
def state54 : List Endpoint := [⟨56, false, (120937/200000)⟩, ⟨568, true, (85639/500000)⟩, ⟨256, false, (114479/250000)⟩, ⟨457, true, (32653/200000)⟩, ⟨469, true, (187317/1000000)⟩, ⟨456, true, (33979/200000)⟩, ⟨357, false, (13947/40000)⟩, ⟨179, true, (131017/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [94, 46, 25, 120, 124, 119, 62], ⟨236, true, (141107/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [94, 114, 118, 0, 23, 19, 17], ⟨156, true, (194237/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [95, 115, 119, 1, 117, 55, 108], ⟨569, true, (131509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [96, 116, 120, 2, 50, 55, 108], ⟨167, true, (121149/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [96, 108, 40, 121, 60, 45, 68], ⟨67, true, (222659/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [95, 51, 25, 41, 128, 70, 126], ⟨16, true, (7253/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [96, 57, 120, 27, 129, 71, 127], ⟨17, true, (126539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [77, 78, 118, 120, 131, 47, 63], ⟨26, true, (277/2000)⟩⟩]
def state55 : List Endpoint := [⟨26, true, (277/2000)⟩, ⟨17, true, (126539/1000000)⟩, ⟨16, true, (7253/31250)⟩, ⟨67, true, (222659/1000000)⟩, ⟨167, true, (121149/1000000)⟩, ⟨569, true, (131509/1000000)⟩, ⟨156, true, (194237/500000)⟩, ⟨236, true, (141107/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨26, true, (277/2000)⟩, ⟨17, true, (126539/1000000)⟩, ⟨16, true, (7253/31250)⟩, ⟨67, true, (222659/1000000)⟩, ⟨167, true, (121149/1000000)⟩, ⟨569, true, (131509/1000000)⟩, ⟨156, true, (194237/500000)⟩, ⟨236, true, (141107/1000000)⟩, ⟨56, false, (120937/200000)⟩, ⟨568, true, (85639/500000)⟩, ⟨256, false, (114479/250000)⟩, ⟨457, true, (32653/200000)⟩, ⟨469, true, (187317/1000000)⟩, ⟨456, true, (33979/200000)⟩, ⟨357, false, (13947/40000)⟩, ⟨179, true, (131017/1000000)⟩, ⟨478, true, (18977/125000)⟩, ⟨345, false, (249981/500000)⟩, ⟨145, false, (3479/6250)⟩, ⟨134, false, (158501/250000)⟩, ⟨123, true, (326421/1000000)⟩, ⟨358, true, (18893/100000)⟩, ⟨38, true, (65239/500000)⟩, ⟨389, true, (70643/200000)⟩, ⟨135, true, (250019/500000)⟩, ⟨134, true, (2771/6250)⟩, ⟨269, true, (385691/1000000)⟩, ⟨69, false, (15407/25000)⟩, ⟨58, true, (363811/500000)⟩, ⟨48, true, (166633/500000)⟩, ⟨37, false, (595879/1000000)⟩, ⟨35, true, (317079/500000)⟩, ⟨25, true, (387249/1000000)⟩, ⟨479, true, (32051/250000)⟩, ⟨578, true, (219849/1000000)⟩, ⟨268, true, (103117/1000000)⟩, ⟨178, true, (41763/250000)⟩, ⟨146, true, (212883/1000000)⟩, ⟨157, true, (22513/200000)⟩, ⟨47, true, (189167/1000000)⟩, ⟨267, true, (199691/1000000)⟩, ⟨256, true, (108757/500000)⟩, ⟨689, true, (33443/200000)⟩, ⟨136, true, (137477/1000000)⟩, ⟨789, true, (30583/200000)⟩, ⟨137, true, (199857/1000000)⟩, ⟨59, true, (109271/1000000)⟩, ⟨79, true, (70163/500000)⟩, ⟨345, true, (78539/500000)⟩, ⟨347, true, (320773/1000000)⟩, ⟨239, true, (109279/200000)⟩, ⟨234, true, (326421/1000000)⟩, ⟨18, true, (4091/10000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 32, 34, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 57, 59, 60, 62, 63, 65, 69, 70, 71, 73, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [55, 67, 76, 43, 49, 71, 16], ⟨467, true, (67709/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 39, 72, 12, 30, 29, 53], ⟨78, true, (84279/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 40, 73, 13, 19, 21], ⟨347, false, (2417/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [21, 41, 74, 14, 73, 12, 70], ⟨678, true, (53039/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [58, 19, 37, 75, 55, 24, 54], ⟨237, true, (362913/1000000)⟩⟩, ⟨.polynomial 55, [44, 93, 16], ⟨45, true, (55679/125000)⟩⟩, ⟨.polynomial 56, [94, 4, 40], ⟨58, true, (183561/250000)⟩⟩, ⟨.polynomial 56, [69, 95, 5], ⟨578, false, (3621/10000)⟩⟩]
def state56 : List Endpoint := [⟨578, false, (3621/10000)⟩, ⟨58, true, (183561/250000)⟩, ⟨45, true, (55679/125000)⟩, ⟨237, true, (362913/1000000)⟩, ⟨678, true, (53039/500000)⟩, ⟨347, false, (2417/5000)⟩, ⟨78, true, (84279/200000)⟩, ⟨467, true, (67709/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [10, 94, 75], ⟨18, true, (26131/62500)⟩⟩, ⟨.polynomial 58, [12, 56, 75], ⟨69, true, (91197/200000)⟩⟩, ⟨.polynomial 101, [13, 96, 6], ⟨78, true, (421737/1000000)⟩⟩, ⟨.polynomial 107, [97, 1, 53], ⟨89, true, (3581/5000)⟩⟩, ⟨.polynomial 59, [19, 95, 91], ⟨234, true, (327107/1000000)⟩⟩, ⟨.polynomial 60, [8, 93, 87], ⟨239, true, (548913/1000000)⟩⟩, ⟨.polynomial 61, [55, 49, 23], ⟨258, true, (491909/1000000)⟩⟩, ⟨.polynomial 108, [55, 50, 11], ⟨278, true, (204443/500000)⟩⟩]
def state57 : List Endpoint := [⟨278, true, (204443/500000)⟩, ⟨258, true, (491909/1000000)⟩, ⟨239, true, (548913/1000000)⟩, ⟨234, true, (327107/1000000)⟩, ⟨89, true, (3581/5000)⟩, ⟨78, true, (421737/1000000)⟩, ⟨69, true, (91197/200000)⟩, ⟨18, true, (26131/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 63, [95, 93, 15], ⟨347, true, (160709/500000)⟩⟩, ⟨.polynomial 64, [96, 92, 29], ⟨349, true, (373317/1000000)⟩⟩, ⟨.polynomial 65, [63, 92, 33], ⟨139, true, (211937/500000)⟩⟩, ⟨.polynomial 66, [96, 95, 15], ⟨378, true, (146039/500000)⟩⟩, ⟨.polynomial 68, [31, 91, 58], ⟨145, true, (36883/100000)⟩⟩, ⟨.polynomial 69, [25, 36, 87], ⟨169, true, (172583/500000)⟩⟩, ⟨.polynomial 70, [58, 37, 66], ⟨189, true, (56373/125000)⟩⟩, ⟨.polynomial 0, [113, 16, 55, 45, 87], ⟨28, true, (135553/1000000)⟩⟩]
def state58 : List Endpoint := [⟨28, true, (135553/1000000)⟩, ⟨189, true, (56373/125000)⟩, ⟨169, true, (172583/500000)⟩, ⟨145, true, (36883/100000)⟩, ⟨378, true, (146039/500000)⟩, ⟨139, true, (211937/500000)⟩, ⟨349, true, (373317/1000000)⟩, ⟨347, true, (160709/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 1, [17, 111, 70, 15, 84], ⟨15, true, (130029/1000000)⟩⟩, ⟨.polynomial 71, [12, 4, 109, 73, 44], ⟨245, true, (74789/250000)⟩⟩, ⟨.polynomial 90, [57, 99, 20, 47, 88], ⟨345, true, (1633/10000)⟩⟩, ⟨.polynomial 6, [20, 99, 73, 100, 90], ⟨589, true, (113691/1000000)⟩⟩, ⟨.polynomial 72, [116, 12, 17, 110, 20], ⟨27, true, (213333/1000000)⟩⟩, ⟨.polynomial 91, [117, 73, 18, 97, 21], ⟨79, true, (14759/100000)⟩⟩, ⟨.polynomial 111, [13, 98, 104, 41, 44], ⟨479, true, (32319/250000)⟩⟩, ⟨.polynomial 8, [7, 54, 19, 116, 87], ⟨38, true, (65309/500000)⟩⟩]
def state59 : List Endpoint := [⟨38, true, (65309/500000)⟩, ⟨479, true, (32319/250000)⟩, ⟨79, true, (14759/100000)⟩, ⟨27, true, (213333/1000000)⟩, ⟨589, true, (113691/1000000)⟩, ⟨345, true, (1633/10000)⟩, ⟨245, true, (74789/250000)⟩, ⟨15, true, (130029/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 11, [119, 4, 20, 101, 85], ⟨59, true, (55927/500000)⟩⟩, ⟨.polynomial 12, [19, 5, 114, 56, 89], ⟨359, true, (183633/1000000)⟩⟩, ⟨.polynomial 15, [59, 122, 105, 65, 17, 9, 97], ⟨137, true, (205801/1000000)⟩⟩, ⟨.polynomial 102, [31, 2, 77, 123, 101, 28, 43], ⟨789, true, (31653/200000)⟩⟩, ⟨.polynomial 76, [121, 26, 59, 36, 22, 122, 92], ⟨36, true, (162437/1000000)⟩⟩, ⟨.polynomial 77, [122, 7, 60, 8, 23, 26, 93], ⟨37, true, (365747/1000000)⟩⟩, ⟨.polynomial 19, [16, 6, 113, 29, 19, 124, 98], ⟨136, true, (70387/500000)⟩⟩, ⟨.polynomial 109, [112, 65, 11, 122, 111, 74, 49], ⟨489, true, (122363/1000000)⟩⟩]
def state60 : List Endpoint := [⟨489, true, (122363/1000000)⟩, ⟨136, true, (70387/500000)⟩, ⟨37, true, (365747/1000000)⟩, ⟨36, true, (162437/1000000)⟩, ⟨789, true, (31653/200000)⟩, ⟨137, true, (205801/1000000)⟩, ⟨359, true, (183633/1000000)⟩, ⟨59, true, (55927/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨489, true, (122363/1000000)⟩, ⟨136, true, (70387/500000)⟩, ⟨37, true, (365747/1000000)⟩, ⟨36, true, (162437/1000000)⟩, ⟨789, true, (31653/200000)⟩, ⟨137, true, (205801/1000000)⟩, ⟨359, true, (183633/1000000)⟩, ⟨59, true, (55927/500000)⟩, ⟨479, true, (32319/250000)⟩, ⟨79, true, (14759/100000)⟩, ⟨27, true, (213333/1000000)⟩, ⟨589, true, (113691/1000000)⟩, ⟨345, true, (1633/10000)⟩, ⟨245, true, (74789/250000)⟩, ⟨28, true, (135553/1000000)⟩, ⟨189, true, (56373/125000)⟩, ⟨169, true, (172583/500000)⟩, ⟨378, true, (146039/500000)⟩, ⟨349, true, (373317/1000000)⟩, ⟨347, true, (160709/500000)⟩, ⟨278, true, (204443/500000)⟩, ⟨258, true, (491909/1000000)⟩, ⟨239, true, (548913/1000000)⟩, ⟨234, true, (327107/1000000)⟩, ⟨89, true, (3581/5000)⟩, ⟨78, true, (421737/1000000)⟩, ⟨18, true, (26131/62500)⟩, ⟨58, true, (183561/250000)⟩, ⟨45, true, (55679/125000)⟩, ⟨237, true, (362913/1000000)⟩, ⟨678, true, (53039/500000)⟩, ⟨347, false, (2417/5000)⟩, ⟨467, true, (67709/500000)⟩, ⟨17, true, (126539/1000000)⟩, ⟨16, true, (7253/31250)⟩, ⟨67, true, (222659/1000000)⟩, ⟨569, true, (131509/1000000)⟩, ⟨156, true, (194237/500000)⟩, ⟨236, true, (141107/1000000)⟩, ⟨56, false, (120937/200000)⟩, ⟨457, true, (32653/200000)⟩, ⟨456, true, (33979/200000)⟩, ⟨357, false, (13947/40000)⟩, ⟨179, true, (131017/1000000)⟩, ⟨478, true, (18977/125000)⟩, ⟨134, false, (158501/250000)⟩, ⟨123, true, (326421/1000000)⟩, ⟨135, true, (250019/500000)⟩, ⟨69, false, (15407/25000)⟩, ⟨48, true, (166633/500000)⟩, ⟨37, false, (595879/1000000)⟩, ⟨25, true, (387249/1000000)⟩, ⟨578, true, (219849/1000000)⟩, ⟨146, true, (212883/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 39, 41, 42, 43, 45, 46, 47, 48, 51, 53, 54, 55, 56, 59, 60, 64, 67, 69, 70, 72, 74, 77, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 79, [26, 81, 15, 10, 88, 20, 61], ⟨127, true, (197513/1000000)⟩⟩, ⟨.polynomial 94, [69, 19, 16, 81, 17, 80, 46], ⟨689, true, (34309/200000)⟩⟩, ⟨.polynomial 80, [15, 3, 43, 48, 86, 49, 47], ⟨256, true, (56811/250000)⟩⟩, ⟨.polynomial 24, [24, 78, 14, 32, 85, 20, 60], ⟨357, true, (2403/12500)⟩⟩, ⟨.polynomial 103, [42, 76, 82, 89, 33, 57, 49], ⟨267, true, (207009/1000000)⟩⟩, ⟨.polynomial 30, [56, 76, 32, 89, 19, 46, 63], ⟨46, true, (75851/500000)⟩⟩, ⟨.polynomial 31, [32, 14, 30, 78, 94, 50, 60], ⟨47, true, (97663/500000)⟩⟩, ⟨.polynomial 81, [33, 76, 22, 96, 95, 59, 68], ⟨157, true, (5777/50000)⟩⟩]
def state61 : List Endpoint := [⟨157, true, (5777/50000)⟩, ⟨47, true, (97663/500000)⟩, ⟨46, true, (75851/500000)⟩, ⟨267, true, (207009/1000000)⟩, ⟨357, true, (2403/12500)⟩, ⟨256, true, (56811/250000)⟩, ⟨689, true, (34309/200000)⟩, ⟨127, true, (197513/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 96, [36, 76, 82, 42, 57, 45, 71], ⟨146, true, (54899/250000)⟩⟩, ⟨.polynomial 33, [83, 42, 36, 81, 58, 1, 73], ⟨178, true, (171823/1000000)⟩⟩, ⟨.polynomial 98, [101, 40, 39, 97, 20, 87, 60], ⟨268, true, (106491/1000000)⟩⟩, ⟨.polynomial 104, [100, 9, 36, 47, 38, 78, 59], ⟨578, true, (226683/1000000)⟩⟩, ⟨.polynomial 110, [40, 79, 53, 21, 6, 81, 51], ⟨479, true, (66653/500000)⟩⟩, ⟨.polynomial 36, [23, 102, 96], ⟨25, true, (399333/1000000)⟩⟩, ⟨.polynomial 82, [17, 8, 94], ⟨34, true, (407139/1000000)⟩⟩, ⟨.polynomial 37, [17, 104, 11], ⟨35, true, (650987/1000000)⟩⟩]
def state62 : List Endpoint := [⟨35, true, (650987/1000000)⟩, ⟨34, true, (407139/1000000)⟩, ⟨25, true, (399333/1000000)⟩, ⟨479, true, (66653/500000)⟩, ⟨578, true, (226683/1000000)⟩, ⟨268, true, (106491/1000000)⟩, ⟨178, true, (171823/1000000)⟩, ⟨146, true, (54899/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 37, [81, 105, 12], ⟨37, false, (118251/200000)⟩⟩, ⟨.polynomial 38, [10, 106, 57], ⟨45, true, (451591/1000000)⟩⟩, ⟨.polynomial 39, [12, 105, 89], ⟨48, true, (168851/500000)⟩⟩, ⟨.polynomial 83, [12, 28, 6], ⟨49, true, (238111/500000)⟩⟩, ⟨.polynomial 105, [109, 83, 8], ⟨78, false, (139203/250000)⟩⟩, ⟨.polynomial 105, [110, 46, 9], ⟨58, true, (37071/50000)⟩⟩, ⟨.polynomial 42, [57, 31, 89], ⟨69, true, (463249/1000000)⟩⟩, ⟨.polynomial 84, [110, 84, 21], ⟨69, false, (12239/20000)⟩⟩]
def state63 : List Endpoint := [⟨69, false, (12239/20000)⟩, ⟨69, true, (463249/1000000)⟩, ⟨58, true, (37071/50000)⟩, ⟨78, false, (139203/250000)⟩, ⟨49, true, (238111/500000)⟩, ⟨48, true, (168851/500000)⟩, ⟨45, true, (451591/1000000)⟩, ⟨37, false, (118251/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 99, [108, 13, 95], ⟨248, true, (292491/1000000)⟩⟩, ⟨.polynomial 85, [108, 24, 17], ⟨125, true, (406053/1000000)⟩⟩, ⟨.polynomial 46, [21, 15, 56], ⟨278, true, (209789/500000)⟩⟩, ⟨.polynomial 47, [22, 108, 94], ⟨269, true, (393009/1000000)⟩⟩, ⟨.polynomial 106, [108, 29, 19], ⟨134, true, (45337/100000)⟩⟩, ⟨.polynomial 86, [25, 34, 21], ⟨135, true, (513581/1000000)⟩⟩, ⟨.polynomial 100, [107, 106, 28], ⟨389, true, (71509/200000)⟩⟩, ⟨.polynomial 87, [71, 103, 23], ⟨145, true, (74361/200000)⟩⟩]
def state64 : List Endpoint := [⟨145, true, (74361/200000)⟩, ⟨389, true, (71509/200000)⟩, ⟨135, true, (513581/1000000)⟩, ⟨134, true, (45337/100000)⟩, ⟨269, true, (393009/1000000)⟩, ⟨278, true, (209789/500000)⟩, ⟨125, true, (406053/1000000)⟩, ⟨248, true, (292491/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨145, true, (74361/200000)⟩, ⟨389, true, (71509/200000)⟩, ⟨135, true, (513581/1000000)⟩, ⟨134, true, (45337/100000)⟩, ⟨269, true, (393009/1000000)⟩, ⟨278, true, (209789/500000)⟩, ⟨125, true, (406053/1000000)⟩, ⟨248, true, (292491/1000000)⟩, ⟨69, false, (12239/20000)⟩, ⟨69, true, (463249/1000000)⟩, ⟨58, true, (37071/50000)⟩, ⟨78, false, (139203/250000)⟩, ⟨49, true, (238111/500000)⟩, ⟨48, true, (168851/500000)⟩, ⟨45, true, (451591/1000000)⟩, ⟨37, false, (118251/200000)⟩, ⟨35, true, (650987/1000000)⟩, ⟨34, true, (407139/1000000)⟩, ⟨25, true, (399333/1000000)⟩, ⟨479, true, (66653/500000)⟩, ⟨578, true, (226683/1000000)⟩, ⟨268, true, (106491/1000000)⟩, ⟨178, true, (171823/1000000)⟩, ⟨146, true, (54899/250000)⟩, ⟨157, true, (5777/50000)⟩, ⟨47, true, (97663/500000)⟩, ⟨46, true, (75851/500000)⟩, ⟨267, true, (207009/1000000)⟩, ⟨256, true, (56811/250000)⟩, ⟨689, true, (34309/200000)⟩, ⟨127, true, (197513/1000000)⟩, ⟨489, true, (122363/1000000)⟩, ⟨136, true, (70387/500000)⟩, ⟨789, true, (31653/200000)⟩, ⟨137, true, (205801/1000000)⟩, ⟨359, true, (183633/1000000)⟩, ⟨59, true, (55927/500000)⟩, ⟨79, true, (14759/100000)⟩, ⟨27, true, (213333/1000000)⟩, ⟨345, true, (1633/10000)⟩, ⟨378, true, (146039/500000)⟩, ⟨347, true, (160709/500000)⟩, ⟨239, true, (548913/1000000)⟩, ⟨234, true, (327107/1000000)⟩, ⟨78, true, (421737/1000000)⟩, ⟨18, true, (26131/62500)⟩, ⟨678, true, (53039/500000)⟩, ⟨347, false, (2417/5000)⟩, ⟨467, true, (67709/500000)⟩, ⟨16, true, (7253/31250)⟩, ⟨67, true, (222659/1000000)⟩, ⟨357, false, (13947/40000)⟩, ⟨179, true, (131017/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 37, 38, 39, 41, 42, 44, 49, 51, 54, 55, 57, 58, 62, 63, 64, 66, 67, 74, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 48, [71, 19, 52], ⟨149, true, (357323/1000000)⟩⟩, ⟨.polynomial 49, [25, 21, 23], ⟨158, true, (257023/500000)⟩⟩, ⟨.polynomial 50, [24, 54, 35], ⟨189, true, (92221/200000)⟩⟩, ⟨.polynomial 88, [43, 14], ⟨38, true, (133101/1000000)⟩⟩, ⟨.polynomial 51, [44, 55], ⟨358, true, (192527/1000000)⟩⟩, ⟨.polynomial 52, [48], ⟨123, true, (327107/1000000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (125639/200000)⟩⟩, ⟨.polynomial 53, [10], ⟨145, false, (54663/100000)⟩⟩]
def state65 : List Endpoint := [⟨145, false, (54663/100000)⟩, ⟨134, false, (125639/200000)⟩, ⟨123, true, (327107/1000000)⟩, ⟨358, true, (192527/1000000)⟩, ⟨38, true, (133101/1000000)⟩, ⟨189, true, (92221/200000)⟩, ⟨158, true, (257023/500000)⟩, ⟨149, true, (357323/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 89, [10], ⟨345, false, (486419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 91, 97, 47, 22, 16, 82], ⟨478, true, (152869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [72, 30, 54, 98, 74, 5], ⟨357, false, (34133/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 31, 55, 99, 98, 80, 8], ⟨179, true, (132057/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [73, 79, 98, 61, 26, 12, 85], ⟨456, true, (171723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [74, 80, 99, 62, 25, 12, 44], ⟨469, true, (97543/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [22, 80, 51, 64, 28, 1, 86], ⟨457, true, (83241/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [26, 61, 101, 65, 33, 97, 72], ⟨256, false, (447633/1000000)⟩⟩]
def state66 : List Endpoint := [⟨256, false, (447633/1000000)⟩, ⟨457, true, (83241/500000)⟩, ⟨469, true, (97543/500000)⟩, ⟨456, true, (171723/1000000)⟩, ⟨179, true, (132057/1000000)⟩, ⟨357, false, (34133/100000)⟩, ⟨478, true, (152869/1000000)⟩, ⟨345, false, (486419/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [27, 62, 102, 66, 30, 1, 89], ⟨456, true, (43397/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [28, 63, 103, 67, 27, 37], ⟨568, true, (44777/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [78, 47, 27, 104, 80, 54], ⟨56, false, (600081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 48, 28, 105, 109, 104, 61], ⟨236, true, (70687/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [79, 99, 103, 0, 101, 55, 92], ⟨569, true, (6599/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [80, 100, 104, 1, 51, 55, 92], ⟨167, true, (61811/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [80, 92, 43, 105, 40, 36, 32], ⟨56, true, (14249/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,1, false⟩, [81, 93, 44, 106, 29, 23, 21], ⟨156, true, (198337/500000)⟩⟩]
def state67 : List Endpoint := [⟨156, true, (198337/500000)⟩, ⟨56, true, (14249/31250)⟩, ⟨167, true, (61811/500000)⟩, ⟨569, true, (6599/50000)⟩, ⟨236, true, (70687/500000)⟩, ⟨56, false, (600081/1000000)⟩, ⟨568, true, (44777/250000)⟩, ⟨456, true, (43397/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [80, 53, 28, 45, 113, 69, 111], ⟨16, true, (14923/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [81, 58, 105, 30, 114, 70, 112], ⟨17, true, (63747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [73, 74, 103, 105, 20, 110, 56], ⟨126, true, (8761/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [74, 75, 104, 106, 20, 98], ⟨146, false, (36859/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [83, 95, 104, 60, 69, 99, 18], ⟨467, true, (136001/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 53, 100, 14, 55, 6, 4], ⟨67, true, (7187/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 54, 101, 15, 43, 40, 75], ⟨78, true, (53859/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [23, 55, 102, 16, 22, 24], ⟨347, false, (235647/500000)⟩⟩]
def state68 : List Endpoint := [⟨347, false, (235647/500000)⟩, ⟨78, true, (53859/125000)⟩, ⟨67, true, (7187/31250)⟩, ⟨467, true, (136001/1000000)⟩, ⟨146, false, (36859/100000)⟩, ⟨126, true, (8761/31250)⟩, ⟨17, true, (63747/500000)⟩, ⟨16, true, (14923/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨347, false, (235647/500000)⟩, ⟨78, true, (53859/125000)⟩, ⟨67, true, (7187/31250)⟩, ⟨467, true, (136001/1000000)⟩, ⟨146, false, (36859/100000)⟩, ⟨126, true, (8761/31250)⟩, ⟨17, true, (63747/500000)⟩, ⟨16, true, (14923/62500)⟩, ⟨156, true, (198337/500000)⟩, ⟨167, true, (61811/500000)⟩, ⟨569, true, (6599/50000)⟩, ⟨236, true, (70687/500000)⟩, ⟨56, false, (600081/1000000)⟩, ⟨568, true, (44777/250000)⟩, ⟨456, true, (43397/250000)⟩, ⟨256, false, (447633/1000000)⟩, ⟨457, true, (83241/500000)⟩, ⟨469, true, (97543/500000)⟩, ⟨179, true, (132057/1000000)⟩, ⟨357, false, (34133/100000)⟩, ⟨478, true, (152869/1000000)⟩, ⟨145, false, (54663/100000)⟩, ⟨134, false, (125639/200000)⟩, ⟨123, true, (327107/1000000)⟩, ⟨38, true, (133101/1000000)⟩, ⟨389, true, (71509/200000)⟩, ⟨135, true, (513581/1000000)⟩, ⟨134, true, (45337/100000)⟩, ⟨269, true, (393009/1000000)⟩, ⟨69, false, (12239/20000)⟩, ⟨48, true, (168851/500000)⟩, ⟨37, false, (118251/200000)⟩, ⟨35, true, (650987/1000000)⟩, ⟨34, true, (407139/1000000)⟩, ⟨25, true, (399333/1000000)⟩, ⟨479, true, (66653/500000)⟩, ⟨578, true, (226683/1000000)⟩, ⟨268, true, (106491/1000000)⟩, ⟨178, true, (171823/1000000)⟩, ⟨146, true, (54899/250000)⟩, ⟨157, true, (5777/50000)⟩, ⟨47, true, (97663/500000)⟩, ⟨267, true, (207009/1000000)⟩, ⟨256, true, (56811/250000)⟩, ⟨689, true, (34309/200000)⟩, ⟨789, true, (31653/200000)⟩, ⟨137, true, (205801/1000000)⟩, ⟨59, true, (55927/500000)⟩, ⟨79, true, (14759/100000)⟩, ⟨345, true, (1633/10000)⟩, ⟨239, true, (548913/1000000)⟩, ⟨234, true, (327107/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 33, 34, 35, 36, 40, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 65, 66, 68, 69, 71, 74, 75, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [21, 40, 68, 16, 67, 13, 64], ⟨678, true, (107649/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [54, 19, 36, 69, 52, 24, 51], ⟨237, true, (363903/1000000)⟩⟩, ⟨.polynomial 55, [43, 87, 18], ⟨45, true, (56851/125000)⟩⟩, ⟨.polynomial 56, [88, 4, 39], ⟨58, true, (150111/200000)⟩⟩, ⟨.polynomial 56, [63, 89, 5], ⟨578, false, (352623/1000000)⟩⟩, ⟨.polynomial 57, [12, 88, 69], ⟨18, true, (6637/15625)⟩⟩, ⟨.polynomial 58, [8, 54, 69], ⟨69, true, (235287/500000)⟩⟩, ⟨.polynomial 107, [64, 90, 0], ⟨689, false, (312921/1000000)⟩⟩]
def state69 : List Endpoint := [⟨689, false, (312921/1000000)⟩, ⟨69, true, (235287/500000)⟩, ⟨18, true, (6637/15625)⟩, ⟨578, false, (352623/1000000)⟩, ⟨58, true, (150111/200000)⟩, ⟨45, true, (56851/125000)⟩, ⟨237, true, (363903/1000000)⟩, ⟨678, true, (107649/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 112, [9, 56, 53], ⟨89, true, (736727/1000000)⟩⟩, ⟨.polynomial 59, [20, 89, 85], ⟨234, true, (163687/500000)⟩⟩, ⟨.polynomial 60, [8, 87, 81], ⟨239, true, (549903/1000000)⟩⟩, ⟨.polynomial 61, [54, 48, 24], ⟨258, true, (512843/1000000)⟩⟩, ⟨.polynomial 108, [54, 49, 11], ⟨278, true, (421149/1000000)⟩⟩, ⟨.polynomial 63, [89, 87, 16], ⟨347, true, (322001/1000000)⟩⟩, ⟨.polynomial 64, [90, 86, 31], ⟨349, true, (190543/500000)⟩⟩, ⟨.polynomial 65, [61, 86, 33], ⟨139, true, (215429/500000)⟩⟩]
def state70 : List Endpoint := [⟨139, true, (215429/500000)⟩, ⟨349, true, (190543/500000)⟩, ⟨347, true, (322001/1000000)⟩, ⟨278, true, (421149/1000000)⟩, ⟨258, true, (512843/1000000)⟩, ⟨239, true, (549903/1000000)⟩, ⟨234, true, (163687/500000)⟩, ⟨89, true, (736727/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 66, [90, 89, 15], ⟨378, true, (293649/1000000)⟩⟩, ⟨.polynomial 68, [33, 85, 57], ⟨145, true, (187511/500000)⟩⟩, ⟨.polynomial 69, [27, 36, 81], ⟨169, true, (348679/1000000)⟩⟩, ⟨.polynomial 70, [57, 37, 64], ⟨189, true, (92429/200000)⟩⟩, ⟨.polynomial 0, [107, 16, 54, 44, 81], ⟨28, true, (70139/500000)⟩⟩, ⟨.polynomial 1, [17, 105, 68, 15, 78], ⟨15, true, (33461/250000)⟩⟩, ⟨.polynomial 71, [12, 4, 103, 71, 44], ⟨245, true, (154829/500000)⟩⟩, ⟨.polynomial 6, [19, 92, 70, 93, 83], ⟨589, true, (116237/1000000)⟩⟩]
def state71 : List Endpoint := [⟨589, true, (116237/1000000)⟩, ⟨245, true, (154829/500000)⟩, ⟨15, true, (33461/250000)⟩, ⟨28, true, (70139/500000)⟩, ⟨189, true, (92429/200000)⟩, ⟨169, true, (348679/1000000)⟩, ⟨145, true, (187511/500000)⟩, ⟨378, true, (293649/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 113, [107, 5, 17, 88, 16], ⟨16, true, (243481/1000000)⟩⟩, ⟨.polynomial 72, [110, 12, 26, 104, 20], ⟨27, true, (22471/100000)⟩⟩, ⟨.polynomial 91, [111, 71, 27, 91, 21], ⟨79, true, (155377/1000000)⟩⟩, ⟨.polynomial 8, [6, 52, 18, 109, 81], ⟨38, true, (135393/1000000)⟩⟩, ⟨.polynomial 11, [112, 4, 19, 94, 80], ⟨59, true, (28741/250000)⟩⟩, ⟨.polynomial 15, [56, 114, 97, 61, 15, 7, 89], ⟨137, true, (52827/250000)⟩⟩, ⟨.polynomial 102, [29, 1, 74, 115, 93, 26, 42], ⟨789, true, (163529/1000000)⟩⟩, ⟨.polynomial 19, [12, 3, 103, 25, 15, 114, 88], ⟨136, true, (72323/500000)⟩⟩]
def state72 : List Endpoint := [⟨136, true, (72323/500000)⟩, ⟨789, true, (163529/1000000)⟩, ⟨137, true, (52827/250000)⟩, ⟨59, true, (28741/250000)⟩, ⟨38, true, (135393/1000000)⟩, ⟨79, true, (155377/1000000)⟩, ⟨27, true, (22471/100000)⟩, ⟨16, true, (243481/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 109, [102, 60, 8, 112, 101, 69, 47], ⟨489, true, (5117/40000)⟩⟩, ⟨.polynomial 79, [27, 110, 13, 7, 117, 20, 90], ⟨127, true, (208237/1000000)⟩⟩, ⟨.polynomial 94, [98, 19, 14, 110, 15, 109, 56], ⟨689, true, (88227/500000)⟩⟩, ⟨.polynomial 80, [12, 3, 49, 58, 115, 61, 57], ⟨256, true, (237721/1000000)⟩⟩, ⟨.polynomial 24, [24, 107, 12, 34, 114, 19, 90], ⟨357, true, (98073/500000)⟩⟩, ⟨.polynomial 103, [48, 105, 111, 118, 35, 76, 59], ⟨267, true, (213187/1000000)⟩⟩, ⟨.polynomial 30, [72, 105, 34, 118, 17, 52, 93], ⟨46, true, (78211/500000)⟩⟩, ⟨.polynomial 31, [33, 74, 30, 107, 123, 59, 91], ⟨47, true, (100983/500000)⟩⟩]
def state73 : List Endpoint := [⟨47, true, (100983/500000)⟩, ⟨46, true, (78211/500000)⟩, ⟨267, true, (213187/1000000)⟩, ⟨357, true, (98073/500000)⟩, ⟨256, true, (237721/1000000)⟩, ⟨689, true, (88227/500000)⟩, ⟨127, true, (208237/1000000)⟩, ⟨489, true, (5117/40000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨47, true, (100983/500000)⟩, ⟨46, true, (78211/500000)⟩, ⟨267, true, (213187/1000000)⟩, ⟨357, true, (98073/500000)⟩, ⟨256, true, (237721/1000000)⟩, ⟨689, true, (88227/500000)⟩, ⟨127, true, (208237/1000000)⟩, ⟨489, true, (5117/40000)⟩, ⟨136, true, (72323/500000)⟩, ⟨789, true, (163529/1000000)⟩, ⟨137, true, (52827/250000)⟩, ⟨59, true, (28741/250000)⟩, ⟨79, true, (155377/1000000)⟩, ⟨27, true, (22471/100000)⟩, ⟨16, true, (243481/1000000)⟩, ⟨589, true, (116237/1000000)⟩, ⟨245, true, (154829/500000)⟩, ⟨189, true, (92429/200000)⟩, ⟨378, true, (293649/1000000)⟩, ⟨239, true, (549903/1000000)⟩, ⟨234, true, (163687/500000)⟩, ⟨18, true, (6637/15625)⟩, ⟨58, true, (150111/200000)⟩, ⟨45, true, (56851/125000)⟩, ⟨237, true, (363903/1000000)⟩, ⟨678, true, (107649/1000000)⟩, ⟨347, false, (235647/500000)⟩, ⟨78, true, (53859/125000)⟩, ⟨67, true, (7187/31250)⟩, ⟨467, true, (136001/1000000)⟩, ⟨146, false, (36859/100000)⟩, ⟨126, true, (8761/31250)⟩, ⟨17, true, (63747/500000)⟩, ⟨156, true, (198337/500000)⟩, ⟨569, true, (6599/50000)⟩, ⟨56, false, (600081/1000000)⟩, ⟨456, true, (43397/250000)⟩, ⟨457, true, (83241/500000)⟩, ⟨179, true, (132057/1000000)⟩, ⟨357, false, (34133/100000)⟩, ⟨69, false, (12239/20000)⟩, ⟨48, true, (168851/500000)⟩, ⟨37, false, (118251/200000)⟩, ⟨34, true, (407139/1000000)⟩, ⟨578, true, (226683/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 29, 30, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 52, 54, 56, 58, 59, 69, 70, 71, 73, 76, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 95, [79, 37, 20, 77, 43, 72, 39], ⟨24, true, (15343/62500)⟩⟩, ⟨.polynomial 81, [22, 59, 18, 78, 77, 45, 51], ⟨157, true, (118157/1000000)⟩⟩, ⟨.polynomial 96, [25, 59, 65, 16, 43, 35, 54], ⟨146, true, (9077/40000)⟩⟩, ⟨.polynomial 114, [51, 33, 19, 60, 66, 34, 36], ⟨248, false, (641579/1000000)⟩⟩, ⟨.polynomial 33, [67, 36, 26, 65, 45, 2, 57], ⟨178, true, (88087/500000)⟩⟩, ⟨.polynomial 98, [84, 30, 29, 80, 18, 71, 47], ⟨268, true, (27379/250000)⟩⟩, ⟨.polynomial 104, [83, 11, 33, 40, 28, 62, 46], ⟨578, true, (233807/1000000)⟩⟩, ⟨.polynomial 110, [30, 63, 43, 19, 8, 65, 42], ⟨479, true, (69837/500000)⟩⟩]
def state74 : List Endpoint := [⟨479, true, (69837/500000)⟩, ⟨578, true, (233807/1000000)⟩, ⟨268, true, (27379/250000)⟩, ⟨178, true, (88087/500000)⟩, ⟨248, false, (641579/1000000)⟩, ⟨146, true, (9077/40000)⟩, ⟨157, true, (118157/1000000)⟩, ⟨24, true, (15343/62500)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 36, [21, 85, 80], ⟨25, true, (41071/100000)⟩⟩, ⟨.polynomial 37, [63, 86, 12], ⟨37, false, (587349/1000000)⟩⟩, ⟨.polynomial 38, [10, 87, 47], ⟨45, true, (57681/125000)⟩⟩, ⟨.polynomial 39, [12, 86, 71], ⟨48, true, (171211/500000)⟩⟩, ⟨.polynomial 83, [12, 24, 4], ⟨49, true, (497017/1000000)⟩⟩, ⟨.polynomial 105, [65, 40, 6], ⟨57, false, (26477/125000)⟩⟩, ⟨.polynomial 105, [91, 66, 7], ⟨78, false, (68711/125000)⟩⟩, ⟨.polynomial 105, [92, 42, 8], ⟨58, true, (757679/1000000)⟩⟩]
def state75 : List Endpoint := [⟨58, true, (757679/1000000)⟩, ⟨78, false, (68711/125000)⟩, ⟨57, false, (26477/125000)⟩, ⟨49, true, (497017/1000000)⟩, ⟨48, true, (171211/500000)⟩, ⟨45, true, (57681/125000)⟩, ⟨37, false, (587349/1000000)⟩, ⟨25, true, (41071/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 40, [30, 91, 73], ⟨18, true, (429481/1000000)⟩⟩, ⟨.polynomial 42, [45, 29, 73], ⟨69, true, (478361/1000000)⟩⟩, ⟨.polynomial 84, [93, 68, 23], ⟨69, false, (607041/1000000)⟩⟩, ⟨.polynomial 115, [46, 69, 28], ⟨79, false, (141047/500000)⟩⟩, ⟨.polynomial 99, [93, 14, 80], ⟨248, true, (73879/250000)⟩⟩, ⟨.polynomial 85, [93, 27, 19], ⟨125, true, (209697/500000)⟩⟩, ⟨.polynomial 46, [24, 16, 47], ⟨278, true, (26897/62500)⟩⟩, ⟨.polynomial 47, [25, 93, 79], ⟨269, true, (399187/1000000)⟩⟩]
def state76 : List Endpoint := [⟨269, true, (399187/1000000)⟩, ⟨278, true, (26897/62500)⟩, ⟨125, true, (209697/500000)⟩, ⟨248, true, (73879/250000)⟩, ⟨79, false, (141047/500000)⟩, ⟨69, false, (607041/1000000)⟩, ⟨69, true, (478361/1000000)⟩, ⟨18, true, (429481/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 116, [94, 71, 33], ⟨278, false, (309983/500000)⟩⟩, ⟨.polynomial 106, [94, 33, 22], ⟨134, true, (464571/1000000)⟩⟩, ⟨.polynomial 100, [92, 91, 31], ⟨389, true, (181227/500000)⟩⟩, ⟨.polynomial 87, [64, 88, 25], ⟨145, true, (377639/1000000)⟩⟩, ⟨.polynomial 48, [89, 20, 66], ⟨149, true, (364731/1000000)⟩⟩, ⟨.polynomial 49, [27, 22, 24], ⟨158, true, (264069/500000)⟩⟩, ⟨.polynomial 50, [25, 68, 39], ⟨189, true, (5897/12500)⟩⟩, ⟨.polynomial 88, [49, 16], ⟨38, true, (67931/500000)⟩⟩]
def state77 : List Endpoint := [⟨38, true, (67931/500000)⟩, ⟨189, true, (5897/12500)⟩, ⟨158, true, (264069/500000)⟩, ⟨149, true, (364731/1000000)⟩, ⟨145, true, (377639/1000000)⟩, ⟨389, true, (181227/500000)⟩, ⟨134, true, (464571/1000000)⟩, ⟨278, false, (309983/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 52, [52], ⟨123, true, (163687/500000)⟩⟩, ⟨.polynomial 53, [5], ⟨134, false, (622361/1000000)⟩⟩, ⟨.polynomial 53, [8], ⟨145, false, (535429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 107, 112, 48, 23, 14, 98], ⟨478, true, (153913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 29, 63, 113, 112, 95, 5], ⟨179, true, (33297/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [88, 94, 112, 51, 26, 9, 100], ⟨456, true, (173661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [89, 95, 113, 52, 25, 9, 45], ⟨469, true, (101379/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [20, 95, 51, 67, 28, 1, 101], ⟨457, true, (42523/250000)⟩⟩]
def state78 : List Endpoint := [⟨457, true, (42523/250000)⟩, ⟨469, true, (101379/500000)⟩, ⟨456, true, (173661/1000000)⟩, ⟨179, true, (33297/250000)⟩, ⟨478, true, (153913/1000000)⟩, ⟨145, false, (535429/1000000)⟩, ⟨134, false, (622361/1000000)⟩, ⟨123, true, (163687/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨457, true, (42523/250000)⟩, ⟨469, true, (101379/500000)⟩, ⟨179, true, (33297/250000)⟩, ⟨478, true, (153913/1000000)⟩, ⟨145, false, (535429/1000000)⟩, ⟨134, false, (622361/1000000)⟩, ⟨123, true, (163687/500000)⟩, ⟨38, true, (67931/500000)⟩, ⟨158, true, (264069/500000)⟩, ⟨145, true, (377639/1000000)⟩, ⟨389, true, (181227/500000)⟩, ⟨134, true, (464571/1000000)⟩, ⟨278, false, (309983/500000)⟩, ⟨269, true, (399187/1000000)⟩, ⟨278, true, (26897/62500)⟩, ⟨125, true, (209697/500000)⟩, ⟨79, false, (141047/500000)⟩, ⟨69, true, (478361/1000000)⟩, ⟨18, true, (429481/1000000)⟩, ⟨58, true, (757679/1000000)⟩, ⟨78, false, (68711/125000)⟩, ⟨57, false, (26477/125000)⟩, ⟨48, true, (171211/500000)⟩, ⟨45, true, (57681/125000)⟩, ⟨37, false, (587349/1000000)⟩, ⟨25, true, (41071/100000)⟩, ⟨479, true, (69837/500000)⟩, ⟨578, true, (233807/1000000)⟩, ⟨268, true, (27379/250000)⟩, ⟨178, true, (88087/500000)⟩, ⟨248, false, (641579/1000000)⟩, ⟨146, true, (9077/40000)⟩, ⟨157, true, (118157/1000000)⟩, ⟨24, true, (15343/62500)⟩, ⟨47, true, (100983/500000)⟩, ⟨46, true, (78211/500000)⟩, ⟨267, true, (213187/1000000)⟩, ⟨256, true, (237721/1000000)⟩, ⟨689, true, (88227/500000)⟩, ⟨127, true, (208237/1000000)⟩, ⟨789, true, (163529/1000000)⟩, ⟨137, true, (52827/250000)⟩, ⟨59, true, (28741/250000)⟩, ⟨79, true, (155377/1000000)⟩, ⟨27, true, (22471/100000)⟩, ⟨589, true, (116237/1000000)⟩, ⟨239, true, (549903/1000000)⟩, ⟨234, true, (163687/500000)⟩, ⟨678, true, (107649/1000000)⟩, ⟨347, false, (235647/500000)⟩, ⟨67, true, (7187/31250)⟩, ⟨467, true, (136001/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 49, 50, 51, 52, 53, 55, 59, 60, 65, 66, 68, 69, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [20, 48, 80, 50, 21, 58], ⟨56, false, (59239/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [21, 49, 81, 51, 17, 58], ⟨69, false, (15107/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [22, 50, 82, 52, 25, 2, 70], ⟨456, true, (89099/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [23, 51, 83, 53, 25, 6], ⟨468, true, (46549/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [24, 52, 84, 54, 23, 31], ⟨568, true, (93969/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 43, 22, 85, 89, 84, 51], ⟨236, true, (141479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [62, 80, 84, 0, 45, 47, 72], ⟨167, true, (125909/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [37, 3, 35, 85, 32, 30, 26], ⟨56, true, (93933/200000)⟩⟩]
def state79 : List Endpoint := [⟨56, true, (93933/200000)⟩, ⟨167, true, (125909/1000000)⟩, ⟨236, true, (141479/1000000)⟩, ⟨568, true, (93969/500000)⟩, ⟨468, true, (46549/500000)⟩, ⟨456, true, (89099/500000)⟩, ⟨69, false, (15107/25000)⟩, ⟨56, false, (59239/100000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,1, false⟩, [38, 4, 36, 86, 23, 17, 16], ⟨156, true, (405513/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,9, false⟩, [21, 57, 37, 45, 85, 73, 54], ⟨569, true, (66643/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 48, 23, 38, 93, 28, 91], ⟨16, true, (49249/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [65, 51, 86, 25, 94, 29, 92], ⟨17, true, (64351/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [61, 63, 84, 86, 96, 45, 56], ⟨26, true, (3727/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 64, 85, 87, 18, 79], ⟨146, false, (35839/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 46, 80, 14, 49, 6, 3], ⟨67, true, (59841/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 47, 81, 15, 37, 34, 33], ⟨78, true, (88441/200000)⟩⟩]
def state80 : List Endpoint := [⟨78, true, (88441/200000)⟩, ⟨67, true, (59841/250000)⟩, ⟨146, false, (35839/100000)⟩, ⟨26, true, (3727/25000)⟩, ⟨17, true, (64351/500000)⟩, ⟨16, true, (49249/200000)⟩, ⟨569, true, (66643/500000)⟩, ⟨156, true, (405513/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [20, 48, 82, 16, 12, 11, 79], ⟨678, true, (109511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [70, 19, 43, 83, 64, 23, 63], ⟨237, true, (36429/100000)⟩⟩, ⟨.polynomial 55, [52, 100, 18], ⟨45, true, (232529/500000)⟩⟩, ⟨.polynomial 117, [54, 99, 15], ⟨48, true, (8563/25000)⟩⟩, ⟨.polynomial 56, [102, 4, 47], ⟨58, true, (192253/250000)⟩⟩, ⟨.polynomial 56, [79, 103, 5], ⟨578, false, (34129/100000)⟩⟩, ⟨.polynomial 57, [11, 102, 85], ⟨18, true, (86449/200000)⟩⟩, ⟨.polynomial 58, [8, 66, 85], ⟨69, true, (487741/1000000)⟩⟩]
def state81 : List Endpoint := [⟨69, true, (487741/1000000)⟩, ⟨18, true, (86449/200000)⟩, ⟨578, false, (34129/100000)⟩, ⟨58, true, (192253/250000)⟩, ⟨48, true, (8563/25000)⟩, ⟨45, true, (232529/500000)⟩, ⟨237, true, (36429/100000)⟩, ⟨678, true, (109511/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨69, true, (487741/1000000)⟩, ⟨18, true, (86449/200000)⟩, ⟨578, false, (34129/100000)⟩, ⟨58, true, (192253/250000)⟩, ⟨48, true, (8563/25000)⟩, ⟨45, true, (232529/500000)⟩, ⟨237, true, (36429/100000)⟩, ⟨678, true, (109511/1000000)⟩, ⟨78, true, (88441/200000)⟩, ⟨67, true, (59841/250000)⟩, ⟨146, false, (35839/100000)⟩, ⟨26, true, (3727/25000)⟩, ⟨17, true, (64351/500000)⟩, ⟨569, true, (66643/500000)⟩, ⟨156, true, (405513/1000000)⟩, ⟨167, true, (125909/1000000)⟩, ⟨236, true, (141479/1000000)⟩, ⟨568, true, (93969/500000)⟩, ⟨456, true, (89099/500000)⟩, ⟨69, false, (15107/25000)⟩, ⟨56, false, (59239/100000)⟩, ⟨457, true, (42523/250000)⟩, ⟨469, true, (101379/500000)⟩, ⟨179, true, (33297/250000)⟩, ⟨478, true, (153913/1000000)⟩, ⟨134, false, (622361/1000000)⟩, ⟨123, true, (163687/500000)⟩, ⟨38, true, (67931/500000)⟩, ⟨389, true, (181227/500000)⟩, ⟨134, true, (464571/1000000)⟩, ⟨269, true, (399187/1000000)⟩, ⟨78, false, (68711/125000)⟩, ⟨37, false, (587349/1000000)⟩, ⟨25, true, (41071/100000)⟩, ⟨479, true, (69837/500000)⟩, ⟨578, true, (233807/1000000)⟩, ⟨268, true, (27379/250000)⟩, ⟨178, true, (88087/500000)⟩, ⟨146, true, (9077/40000)⟩, ⟨267, true, (213187/1000000)⟩, ⟨256, true, (237721/1000000)⟩, ⟨789, true, (163529/1000000)⟩, ⟨59, true, (28741/250000)⟩, ⟨79, true, (155377/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 35, 37, 44, 48, 49, 50, 51, 52, 53, 55, 60, 61, 64, 66, 67, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 101, [31, 71, 7], ⟨67, false, (347177/1000000)⟩⟩, ⟨.polynomial 107, [49, 72, 1], ⟨689, false, (147877/500000)⟩⟩, ⟨.polynomial 112, [10, 45, 43], ⟨89, true, (761111/1000000)⟩⟩, ⟨.polynomial 59, [19, 72, 68], ⟨234, true, (327479/1000000)⟩⟩, ⟨.polynomial 60, [10, 70, 64], ⟨239, true, (55029/100000)⟩⟩, ⟨.polynomial 61, [45, 41, 22], ⟨258, true, (21407/40000)⟩⟩, ⟨.polynomial 108, [45, 42, 13], ⟨278, true, (216107/500000)⟩⟩, ⟨.polynomial 64, [72, 68, 29], ⟨349, true, (194379/500000)⟩⟩]
def state82 : List Endpoint := [⟨349, true, (194379/500000)⟩, ⟨278, true, (216107/500000)⟩, ⟨258, true, (21407/40000)⟩, ⟨239, true, (55029/100000)⟩, ⟨234, true, (327479/1000000)⟩, ⟨89, true, (761111/1000000)⟩, ⟨689, false, (147877/500000)⟩, ⟨67, false, (347177/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 69, [23, 31, 61], ⟨169, true, (352097/1000000)⟩⟩, ⟨.polynomial 70, [46, 32, 50], ⟨189, true, (472891/1000000)⟩⟩, ⟨.polynomial 0, [84, 13, 43, 37, 61], ⟨28, true, (72629/500000)⟩⟩, ⟨.polynomial 1, [14, 83, 53, 12, 59], ⟨15, true, (13829/100000)⟩⟩, ⟨.polynomial 118, [45, 71, 17, 6, 61], ⟨245, true, (20471/62500)⟩⟩, ⟨.polynomial 6, [16, 71, 55, 72, 63], ⟨589, true, (14893/125000)⟩⟩, ⟨.polynomial 113, [85, 5, 14, 68, 12], ⟨16, true, (264087/1000000)⟩⟩, ⟨.polynomial 72, [88, 8, 23, 83, 17], ⟨27, true, (9531/40000)⟩⟩]
def state83 : List Endpoint := [⟨27, true, (9531/40000)⟩, ⟨16, true, (264087/1000000)⟩, ⟨589, true, (14893/125000)⟩, ⟨245, true, (20471/62500)⟩, ⟨15, true, (13829/100000)⟩, ⟨28, true, (72629/500000)⟩, ⟨189, true, (472891/1000000)⟩, ⟨169, true, (352097/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 91, [89, 57, 24, 71, 18], ⟨79, true, (165059/1000000)⟩⟩, ⟨.polynomial 119, [25, 70, 0, 24, 16], ⟨789, true, (4263/25000)⟩⟩, ⟨.polynomial 120, [22, 25, 89, 42, 49], ⟨468, true, (47139/500000)⟩⟩, ⟨.polynomial 74, [90, 1, 16, 26, 50], ⟨689, true, (180481/1000000)⟩⟩, ⟨.polynomial 11, [92, 6, 17, 76, 64], ⟨59, true, (118643/1000000)⟩⟩, ⟨.polynomial 121, [17, 9, 50, 54, 47, 26, 72], ⟨124, true, (443059/1000000)⟩⟩, ⟨.polynomial 102, [29, 1, 2, 95, 75, 25, 42], ⟨789, true, (85497/500000)⟩⟩, ⟨.polynomial 76, [93, 23, 51, 34, 18, 94, 69], ⟨36, true, (42947/250000)⟩⟩]
def state84 : List Endpoint := [⟨36, true, (42947/250000)⟩, ⟨789, true, (85497/500000)⟩, ⟨124, true, (443059/1000000)⟩, ⟨59, true, (118643/1000000)⟩, ⟨689, true, (180481/1000000)⟩, ⟨468, true, (47139/500000)⟩, ⟨789, true, (4263/25000)⟩, ⟨79, true, (165059/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 78, [25, 54, 14, 35, 96, 60, 72], ⟨126, true, (18057/62500)⟩⟩, ⟨.polynomial 79, [26, 91, 15, 9, 97, 18, 73], ⟨127, true, (110139/500000)⟩⟩, ⟨.polynomial 94, [80, 18, 16, 91, 17, 90, 51], ⟨689, true, (181371/1000000)⟩⟩, ⟨.polynomial 122, [39, 89, 64, 3, 28, 90, 58], ⟨136, true, (74981/500000)⟩⟩, ⟨.polynomial 103, [44, 85, 91, 6, 34, 66, 53], ⟨267, true, (8807/40000)⟩⟩, ⟨.polynomial 30, [62, 10, 32, 98, 18, 47, 76], ⟨46, true, (162181/1000000)⟩⟩, ⟨.polynomial 31, [31, 64, 27, 87, 102, 54, 74], ⟨47, true, (105413/500000)⟩⟩, ⟨.polynomial 81, [32, 86, 21, 104, 103, 66, 79], ⟨157, true, (120847/1000000)⟩⟩]
def state85 : List Endpoint := [⟨157, true, (120847/1000000)⟩, ⟨47, true, (105413/500000)⟩, ⟨46, true, (162181/1000000)⟩, ⟨267, true, (8807/40000)⟩, ⟨136, true, (74981/500000)⟩, ⟨689, true, (181371/1000000)⟩, ⟨127, true, (110139/500000)⟩, ⟨126, true, (18057/62500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨157, true, (120847/1000000)⟩, ⟨47, true, (105413/500000)⟩, ⟨46, true, (162181/1000000)⟩, ⟨267, true, (8807/40000)⟩, ⟨136, true, (74981/500000)⟩, ⟨689, true, (181371/1000000)⟩, ⟨127, true, (110139/500000)⟩, ⟨126, true, (18057/62500)⟩, ⟨789, true, (85497/500000)⟩, ⟨59, true, (118643/1000000)⟩, ⟨468, true, (47139/500000)⟩, ⟨79, true, (165059/1000000)⟩, ⟨27, true, (9531/40000)⟩, ⟨16, true, (264087/1000000)⟩, ⟨589, true, (14893/125000)⟩, ⟨245, true, (20471/62500)⟩, ⟨239, true, (55029/100000)⟩, ⟨234, true, (327479/1000000)⟩, ⟨58, true, (192253/250000)⟩, ⟨48, true, (8563/25000)⟩, ⟨45, true, (232529/500000)⟩, ⟨237, true, (36429/100000)⟩, ⟨678, true, (109511/1000000)⟩, ⟨78, true, (88441/200000)⟩, ⟨67, true, (59841/250000)⟩, ⟨146, false, (35839/100000)⟩, ⟨17, true, (64351/500000)⟩, ⟨569, true, (66643/500000)⟩, ⟨156, true, (405513/1000000)⟩, ⟨456, true, (89099/500000)⟩, ⟨69, false, (15107/25000)⟩, ⟨56, false, (59239/100000)⟩, ⟨457, true, (42523/250000)⟩, ⟨179, true, (33297/250000)⟩, ⟨37, false, (587349/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 16, 17, 18, 19, 27, 28, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 50, 51, 52, 53, 55, 64, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 96, [20, 44, 49, 13, 19, 28, 40], ⟨146, true, (235833/1000000)⟩⟩, ⟨.polynomial 114, [39, 26, 16, 45, 50, 8, 29], ⟨248, false, (600419/1000000)⟩⟩, ⟨.polynomial 33, [51, 28, 20, 49, 21, 2, 43], ⟨178, true, (36197/200000)⟩⟩, ⟨.polynomial 98, [66, 25, 24, 63, 15, 55, 37], ⟨268, true, (112749/1000000)⟩⟩, ⟨.polynomial 104, [66, 9, 27, 31, 22, 47, 34], ⟨578, true, (243803/1000000)⟩⟩, ⟨.polynomial 110, [25, 48, 34, 16, 7, 50, 36], ⟨479, true, (74061/500000)⟩⟩, ⟨.polynomial 36, [18, 68, 63], ⟨25, true, (16971/40000)⟩⟩, ⟨.polynomial 38, [8, 69, 39], ⟨45, true, (236959/500000)⟩⟩]
def state86 : List Endpoint := [⟨45, true, (236959/500000)⟩, ⟨25, true, (16971/40000)⟩, ⟨479, true, (74061/500000)⟩, ⟨578, true, (243803/1000000)⟩, ⟨268, true, (112749/1000000)⟩, ⟨178, true, (36197/200000)⟩, ⟨248, false, (600419/1000000)⟩, ⟨146, true, (235833/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 39, [10, 68, 18], ⟨48, true, (349459/1000000)⟩⟩, ⟨.polynomial 83, [10, 20, 3], ⟨49, true, (524007/1000000)⟩⟩, ⟨.polynomial 105, [72, 50, 5], ⟨78, false, (134923/250000)⟩⟩, ⟨.polynomial 105, [73, 34, 6], ⟨58, true, (12172/15625)⟩⟩, ⟨.polynomial 40, [25, 72, 56], ⟨18, true, (450087/1000000)⟩⟩, ⟨.polynomial 41, [73, 2, 35], ⟨67, false, (337181/1000000)⟩⟩, ⟨.polynomial 42, [38, 25, 57], ⟨69, true, (497423/1000000)⟩⟩, ⟨.polynomial 84, [75, 54, 20], ⟨69, false, (150531/250000)⟩⟩]
def state87 : List Endpoint := [⟨69, false, (150531/250000)⟩, ⟨69, true, (497423/1000000)⟩, ⟨67, false, (337181/1000000)⟩, ⟨18, true, (450087/1000000)⟩, ⟨58, true, (12172/15625)⟩, ⟨78, false, (134923/250000)⟩, ⟨49, true, (524007/1000000)⟩, ⟨48, true, (349459/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 115, [39, 27, 24], ⟨89, true, (389129/500000)⟩⟩, ⟨.polynomial 115, [40, 56, 25], ⟨79, false, (4114/15625)⟩⟩, ⟨.polynomial 99, [76, 14, 28], ⟨248, true, (300027/1000000)⟩⟩, ⟨.polynomial 85, [76, 25, 19], ⟨125, true, (3473/8000)⟩⟩, ⟨.polynomial 47, [23, 75, 63], ⟨269, true, (16247/40000)⟩⟩, ⟨.polynomial 116, [76, 58, 29], ⟨278, false, (612501/1000000)⟩⟩, ⟨.polynomial 106, [76, 26, 21], ⟨134, true, (95759/200000)⟩⟩, ⟨.polynomial 87, [55, 70, 23], ⟨145, true, (383939/1000000)⟩⟩]
def state88 : List Endpoint := [⟨145, true, (383939/1000000)⟩, ⟨134, true, (95759/200000)⟩, ⟨278, false, (612501/1000000)⟩, ⟨269, true, (16247/40000)⟩, ⟨125, true, (3473/8000)⟩, ⟨248, true, (300027/1000000)⟩, ⟨79, false, (4114/15625)⟩, ⟨89, true, (389129/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 49, [24, 19, 21], ⟨158, true, (109127/200000)⟩⟩, ⟨.polynomial 50, [22, 58, 33], ⟨189, true, (485167/1000000)⟩⟩, ⟨.polynomial 123, [38, 12], ⟨26, true, (159739/1000000)⟩⟩, ⟨.polynomial 52, [44], ⟨123, true, (327479/1000000)⟩⟩, ⟨.polynomial 53, [5], ⟨145, false, (104241/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 86, 91, 41, 20, 10, 78], ⟨478, true, (155469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 25, 53, 92, 91, 76, 4], ⟨179, true, (13461/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [15, 74, 42, 55, 23, 60, 79], ⟨457, true, (175189/1000000)⟩⟩]
def state89 : List Endpoint := [⟨457, true, (175189/1000000)⟩, ⟨179, true, (13461/100000)⟩, ⟨478, true, (155469/1000000)⟩, ⟨145, false, (104241/200000)⟩, ⟨123, true, (327479/1000000)⟩, ⟨26, true, (159739/1000000)⟩, ⟨189, true, (485167/1000000)⟩, ⟨158, true, (109127/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [21, 54, 92, 56, 14, 71], ⟨69, false, (23719/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [22, 55, 93, 57, 26, 90, 71], ⟨256, false, (105567/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [23, 56, 94, 58, 26, 2, 83], ⟨456, true, (23057/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [24, 57, 95, 59, 26, 5], ⟨468, true, (977/10000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [25, 58, 96, 60, 24, 31], ⟨568, true, (200083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [26, 59, 97, 61, 20, 45], ⟨689, true, (37477/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [77, 0, 23, 98, 25, 99], ⟨16, true, (132649/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [37, 3, 35, 97, 32, 31, 27], ⟨56, true, (244271/500000)⟩⟩]
def state90 : List Endpoint := [⟨56, true, (244271/500000)⟩, ⟨16, true, (132649/500000)⟩, ⟨689, true, (37477/200000)⟩, ⟨568, true, (200083/1000000)⟩, ⟨468, true, (977/10000)⟩, ⟨456, true, (23057/125000)⟩, ⟨256, false, (105567/250000)⟩, ⟨69, false, (23719/40000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨56, true, (244271/500000)⟩, ⟨16, true, (132649/500000)⟩, ⟨689, true, (37477/200000)⟩, ⟨568, true, (200083/1000000)⟩, ⟨468, true, (977/10000)⟩, ⟨456, true, (23057/125000)⟩, ⟨256, false, (105567/250000)⟩, ⟨69, false, (23719/40000)⟩, ⟨457, true, (175189/1000000)⟩, ⟨179, true, (13461/100000)⟩, ⟨478, true, (155469/1000000)⟩, ⟨145, false, (104241/200000)⟩, ⟨123, true, (327479/1000000)⟩, ⟨26, true, (159739/1000000)⟩, ⟨158, true, (109127/200000)⟩, ⟨145, true, (383939/1000000)⟩, ⟨278, false, (612501/1000000)⟩, ⟨269, true, (16247/40000)⟩, ⟨125, true, (3473/8000)⟩, ⟨18, true, (450087/1000000)⟩, ⟨58, true, (12172/15625)⟩, ⟨78, false, (134923/250000)⟩, ⟨49, true, (524007/1000000)⟩, ⟨48, true, (349459/1000000)⟩, ⟨479, true, (74061/500000)⟩, ⟨578, true, (243803/1000000)⟩, ⟨268, true, (112749/1000000)⟩, ⟨178, true, (36197/200000)⟩, ⟨248, false, (600419/1000000)⟩, ⟨146, true, (235833/1000000)⟩, ⟨157, true, (120847/1000000)⟩, ⟨47, true, (105413/500000)⟩, ⟨46, true, (162181/1000000)⟩, ⟨267, true, (8807/40000)⟩, ⟨789, true, (85497/500000)⟩, ⟨59, true, (118643/1000000)⟩, ⟨79, true, (165059/1000000)⟩, ⟨589, true, (14893/125000)⟩, ⟨239, true, (55029/100000)⟩, ⟨234, true, (327479/1000000)⟩, ⟨678, true, (109511/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 48, 49, 51, 54, 56, 57, 62, 75, 76, 77, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,1, false⟩, [28, 4, 26, 60, 18, 15, 14], ⟨156, true, (8343/20000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,9, false⟩, [17, 41, 27, 34, 60, 50, 38], ⟨569, true, (135653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [13, 32, 52, 10, 34, 2, 3], ⟨67, true, (127537/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [14, 33, 53, 11, 26, 23, 22], ⟨78, true, (459927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [15, 34, 54, 12, 33, 3], ⟨167, true, (129113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [16, 35, 55, 13, 9, 8, 53], ⟨678, true, (28299/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [48, 15, 30, 56, 45, 18, 44], ⟨237, true, (364441/1000000)⟩⟩, ⟨.polynomial 55, [38, 71, 15], ⟨45, true, (95803/200000)⟩⟩]
def state91 : List Endpoint := [⟨45, true, (95803/200000)⟩, ⟨237, true, (364441/1000000)⟩, ⟨678, true, (28299/250000)⟩, ⟨167, true, (129113/1000000)⟩, ⟨78, true, (459927/1000000)⟩, ⟨67, true, (127537/500000)⟩, ⟨569, true, (135653/1000000)⟩, ⟨156, true, (8343/20000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 117, [40, 70, 12], ⟨48, true, (352881/1000000)⟩⟩, ⟨.polynomial 56, [73, 5, 34], ⟨58, true, (79673/100000)⟩⟩, ⟨.polynomial 56, [55, 74, 6], ⟨578, false, (20223/62500)⟩⟩, ⟨.polynomial 57, [12, 73, 59], ⟨18, true, (225649/500000)⟩⟩, ⟨.polynomial 58, [9, 48, 59], ⟨69, true, (513133/1000000)⟩⟩, ⟨.polynomial 101, [10, 75, 7], ⟨78, true, (46127/100000)⟩⟩, ⟨.polynomial 101, [35, 76, 8], ⟨67, false, (41687/125000)⟩⟩, ⟨.polynomial 107, [59, 77, 2], ⟨689, false, (135181/500000)⟩⟩]
def state92 : List Endpoint := [⟨689, false, (135181/500000)⟩, ⟨67, false, (41687/125000)⟩, ⟨78, true, (46127/100000)⟩, ⟨69, true, (513133/1000000)⟩, ⟨18, true, (225649/500000)⟩, ⟨578, false, (20223/62500)⟩, ⟨58, true, (79673/100000)⟩, ⟨48, true, (352881/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 112, [2, 52, 50], ⟨89, true, (797323/1000000)⟩⟩, ⟨.polynomial 60, [10, 75, 70], ⟨239, true, (550441/1000000)⟩⟩, ⟨.polynomial 67, [73, 72, 20], ⟨389, true, (74677/200000)⟩⟩, ⟨.polynomial 124, [69, 43, 28], ⟨149, true, (93933/250000)⟩⟩, ⟨.polynomial 69, [15, 29, 67], ⟨169, true, (356723/1000000)⟩⟩, ⟨.polynomial 70, [48, 30, 55], ⟨189, true, (486589/1000000)⟩⟩, ⟨.polynomial 125, [10, 58, 85, 8, 66], ⟨17, true, (13393/100000)⟩⟩, ⟨.polynomial 6, [13, 74, 58, 75, 69], ⟨589, true, (7711/62500)⟩⟩]
def state93 : List Endpoint := [⟨589, true, (7711/62500)⟩, ⟨17, true, (13393/100000)⟩, ⟨189, true, (486589/1000000)⟩, ⟨169, true, (356723/1000000)⟩, ⟨149, true, (93933/250000)⟩, ⟨389, true, (74677/200000)⟩, ⟨239, true, (550441/1000000)⟩, ⟨89, true, (797323/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨589, true, (7711/62500)⟩, ⟨17, true, (13393/100000)⟩, ⟨189, true, (486589/1000000)⟩, ⟨169, true, (356723/1000000)⟩, ⟨149, true, (93933/250000)⟩, ⟨389, true, (74677/200000)⟩, ⟨239, true, (550441/1000000)⟩, ⟨89, true, (797323/1000000)⟩, ⟨689, false, (135181/500000)⟩, ⟨67, false, (41687/125000)⟩, ⟨78, true, (46127/100000)⟩, ⟨69, true, (513133/1000000)⟩, ⟨18, true, (225649/500000)⟩, ⟨578, false, (20223/62500)⟩, ⟨58, true, (79673/100000)⟩, ⟨48, true, (352881/1000000)⟩, ⟨45, true, (95803/200000)⟩, ⟨678, true, (28299/250000)⟩, ⟨67, true, (127537/500000)⟩, ⟨569, true, (135653/1000000)⟩, ⟨156, true, (8343/20000)⟩, ⟨56, true, (244271/500000)⟩, ⟨456, true, (23057/125000)⟩, ⟨256, false, (105567/250000)⟩, ⟨69, false, (23719/40000)⟩, ⟨457, true, (175189/1000000)⟩, ⟨179, true, (13461/100000)⟩, ⟨478, true, (155469/1000000)⟩, ⟨26, true, (159739/1000000)⟩, ⟨269, true, (16247/40000)⟩, ⟨78, false, (134923/250000)⟩, ⟨49, true, (524007/1000000)⟩, ⟨578, true, (243803/1000000)⟩, ⟨178, true, (36197/200000)⟩, ⟨267, true, (8807/40000)⟩, ⟨789, true, (85497/500000)⟩, ⟨189, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 37, 41, 45, 46, 49, 51, 57, 58, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 79, 80, 81, 84, 85, 86, 87, 88] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 126, [28, 22, 21, 49, 23], ⟨46, true, (177373/1000000)⟩⟩, ⟨.polynomial 127, [29, 18, 52, 35, 10], ⟨268, true, (115617/1000000)⟩⟩, ⟨.polynomial 113, [53, 5, 13, 43, 10], ⟨16, true, (59843/200000)⟩⟩, ⟨.polynomial 128, [54, 43, 14, 20, 12], ⟨689, true, (200103/1000000)⟩⟩, ⟨.polynomial 91, [57, 39, 14, 46, 17], ⟨79, true, (7269/40000)⟩⟩, ⟨.polynomial 119, [15, 45, 0, 22, 14], ⟨789, true, (190313/1000000)⟩⟩, ⟨.polynomial 120, [21, 23, 57, 33, 36], ⟨468, true, (25201/250000)⟩⟩, ⟨.polynomial 76, [57, 18, 12, 35, 13, 58, 44], ⟨36, true, (90449/500000)⟩⟩]
def state94 : List Endpoint := [⟨36, true, (90449/500000)⟩, ⟨468, true, (25201/250000)⟩, ⟨789, true, (190313/1000000)⟩, ⟨79, true, (7269/40000)⟩, ⟨689, true, (200103/1000000)⟩, ⟨16, true, (59843/200000)⟩, ⟨268, true, (115617/1000000)⟩, ⟨46, true, (177373/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 109, [53, 37, 8, 57, 52, 6, 31], ⟨489, true, (142091/1000000)⟩⟩, ⟨.polynomial 122, [10, 55, 42, 1, 21, 56, 39], ⟨136, true, (16151/100000)⟩⟩, ⟨.polynomial 81, [22, 52, 12, 63, 62, 42, 48], ⟨157, true, (62691/500000)⟩⟩, ⟨.polynomial 96, [27, 52, 56, 8, 26, 31, 50], ⟨146, true, (6263/25000)⟩⟩, ⟨.polynomial 129, [16, 63, 64, 5, 43, 53, 20], ⟨14, true, (34417/100000)⟩⟩, ⟨.polynomial 130, [39, 64, 8, 54, 65, 30, 21], ⟨17, true, (147751/1000000)⟩⟩, ⟨.polynomial 104, [67, 10, 24, 33, 28, 54, 38], ⟨578, true, (130931/500000)⟩⟩, ⟨.polynomial 131, [2, 9, 58, 22, 1, 6, 51], ⟨47, true, (232819/1000000)⟩⟩]
def state95 : List Endpoint := [⟨47, true, (232819/1000000)⟩, ⟨578, true, (130931/500000)⟩, ⟨17, true, (147751/1000000)⟩, ⟨14, true, (34417/100000)⟩, ⟨146, true, (6263/25000)⟩, ⟨157, true, (62691/500000)⟩, ⟨136, true, (16151/100000)⟩, ⟨489, true, (142091/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨47, true, (232819/1000000)⟩, ⟨578, true, (130931/500000)⟩, ⟨146, true, (6263/25000)⟩, ⟨157, true, (62691/500000)⟩, ⟨136, true, (16151/100000)⟩, ⟨489, true, (142091/1000000)⟩, ⟨468, true, (25201/250000)⟩, ⟨789, true, (190313/1000000)⟩, ⟨79, true, (7269/40000)⟩, ⟨689, true, (200103/1000000)⟩, ⟨46, true, (177373/1000000)⟩, ⟨78, true, (46127/100000)⟩, ⟨678, true, (28299/250000)⟩, ⟨67, true, (127537/500000)⟩, ⟨456, true, (23057/125000)⟩, ⟨457, true, (175189/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 4, 5, 6, 7, 9, 10, 11, 12, 15, 26, 33, 34, 38, 41, 54, 56, 57, 59, 60, 64, 67, 69] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 38, [0, 23, 15], ⟨45, true, (31313/62500)⟩⟩, ⟨.polynomial 39, [11, 23, 7], ⟨48, true, (371177/1000000)⟩⟩, ⟨.polynomial 105, [25, 13, 3], ⟨58, true, (204033/250000)⟩⟩, ⟨.polynomial 42, [16, 11, 20], ⟨69, true, (529799/1000000)⟩⟩, ⟨.polynomial 84, [26, 20, 13], ⟨69, false, (18231/31250)⟩⟩, ⟨.polynomial 84, [27, 1, 21], ⟨689, false, (3964/15625)⟩⟩, ⟨.polynomial 115, [14, 22, 13], ⟨78, false, (504457/1000000)⟩⟩, ⟨.polynomial 106, [28, 11, 9], ⟨134, true, (50503/100000)⟩⟩]
def state96 : List Endpoint := [⟨134, true, (50503/100000)⟩, ⟨78, false, (504457/1000000)⟩, ⟨689, false, (3964/15625)⟩, ⟨69, false, (18231/31250)⟩, ⟨69, true, (529799/1000000)⟩, ⟨58, true, (204033/250000)⟩, ⟨48, true, (371177/1000000)⟩, ⟨45, true, (31313/62500)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 53, [0], ⟨145, false, (49497/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 26, 17, 22, 8, 23, 29], ⟨457, true, (186529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [5, 27, 18, 23, 8, 16, 15], ⟨478, true, (40489/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 6,8, true⟩, [6, 28, 19, 24, 33, 5], ⟨678, false, (119403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [5, 24, 34, 25, 10, 1], ⟨468, true, (56573/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [6, 25, 35, 26, 10, 14], ⟨568, true, (231409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [5, 17, 33, 4, 1, 0, 32], ⟨678, true, (31027/250000)⟩⟩]
def state97 : List Endpoint := [⟨678, true, (31027/250000)⟩, ⟨568, true, (231409/1000000)⟩, ⟨468, true, (56573/500000)⟩, ⟨678, false, (119403/1000000)⟩, ⟨478, true, (40489/250000)⟩, ⟨457, true, (186529/1000000)⟩, ⟨145, false, (49497/100000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBQS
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 0) (u := 3) (low := (31027/250000)) (high := (119403/1000000))
    hstate97 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmmpp
