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

/-! The scalar contradiction of the CR/SH route Rpmmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmpmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht15 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (8,1,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht22 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht22 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht22 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb23 := (Bracket.fact (0,4,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (138517357/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52603973147/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (201789981/630010000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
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
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,3,8) true (138517357/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((138517357/251000000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (15066923671/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((15066923671/27500000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (201789981/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-201789981/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (265835756349/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-265835756349/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (1,[578, 29]), (-1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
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
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(1,[247]), (-1,[279]), (-1,[249]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.supportPent (1,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.supportPent (9,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 6 8 0 1 7 9
def clause : Clause := [[(1,[17, 689]), (-1,[179, 68]), (-1,[79, 168]), (-1,[19, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (1,[38, 269]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (-1,[38, 279]), (1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(1,[127]), (1,[278]), (-1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [[(1,[16, 89]), (-1,[18, 69]), (-1,[19, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨0,1,7,8,9⟩
def clause : Clause := [[(1,[17, 89]), (-1,[18, 79]), (-1,[19, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (-1,[16, 269]), (1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (-1,[57, 279]), (1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(1,[257, 789]), (-1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨8,0,4,5,7⟩
def clause : Clause := [[(-1,[48, 578]), (1,[58, 478]), (-1,[78, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨8,0,4,1,9⟩
def clause : Clause := [[(-1,[48, 189]), (-1,[18, 489]), (1,[89, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨8,0,4,7,9⟩
def clause : Clause := [[(-1,[48, 789]), (-1,[78, 489]), (1,[89, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨8,2,3,6,7⟩
def clause : Clause := [[(-1,[238, 678]), (-1,[268, 378]), (1,[278, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(1,[29, 179]), (-1,[19, 279]), (-1,[79, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (-1,[279, 389]), (1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨9,2,5,7,8⟩
def clause : Clause := [[(1,[259, 789]), (-1,[279, 589]), (-1,[289, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨9,3,5,7,8⟩
def clause : Clause := [[(1,[359, 789]), (-1,[379, 589]), (-1,[389, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 9 2 1 7 8
def clause : Clause := [[(1,[127, 89]), (-1,[178, 29]), (-1,[278, 19]), (-1,[128, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(1,[67, 289]), (-1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 2 9 4 6 7 8
def clause : Clause := [[(1,[467, 289]), (-1,[678, 249]), (-1,[478, 269]), (-1,[468, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 2 9 5 6 7 8
def clause : Clause := [[(1,[567, 289]), (-1,[678, 259]), (-1,[578, 269]), (-1,[568, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 4 7 2 3 6 9
def clause : Clause := [[(-1,[236, 479]), (-1,[369, 247]), (1,[269, 347]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 1 7 2 3 8 9
def clause : Clause := [[(-1,[238, 179]), (-1,[389, 127]), (1,[289, 137]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.1
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C100.terms (by
      have h := p.upper_area.2
      norm_num [C100.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 38, 28], ⟨479, false, (374603/1000000)⟩⟩, ⟨.polynomial 1, [93, 71, 89, 87, 18], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [89, 73, 88, 81, 17], ⟨37, true, (28993/200000)⟩⟩, ⟨.polynomial 3, [87, 78, 84, 83, 18], ⟨14, true, (29603/250000)⟩⟩, ⟨.polynomial 4, [82, 78, 81, 79, 17], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [84, 75, 82, 76, 20], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [98, 64, 96, 72, 28], ⟨235, true, (23679/250000)⟩⟩, ⟨.polynomial 7, [71, 66, 70, 67, 19], ⟨126, true, (96827/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (96827/1000000)⟩, ⟨235, true, (23679/250000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨14, true, (29603/250000)⟩, ⟨37, true, (28993/200000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨479, false, (374603/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 48, 89, 49, 24], ⟨148, true, (32193/250000)⟩⟩, ⟨.polynomial 9, [4, 49, 87, 50, 25], ⟨158, true, (73633/250000)⟩⟩, ⟨.polynomial 10, [88, 49, 87, 50, 26], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [86, 48, 85, 2, 11], ⟨14, true, (130169/1000000)⟩⟩, ⟨.polynomial 12, [93, 1, 82, 52, 27], ⟨489, true, (107401/1000000)⟩⟩, ⟨.polynomial 13, [91, 43, 86, 3, 27], ⟨568, true, (122091/1000000)⟩⟩, ⟨.polynomial 14, [87, 41, 84, 44, 28], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 15, [89, 4, 85, 48, 15], ⟨59, true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (21567/200000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨568, true, (122091/1000000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨14, true, (130169/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, true, (73633/250000)⟩, ⟨148, true, (32193/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 47, 70, 55, 15], ⟨259, true, (51303/500000)⟩⟩, ⟨.polynomial 17, [81, 96, 55, 107, 79, 12, 33], ⟨127, true, (34643/250000)⟩⟩, ⟨.polynomial 18, [80, 2, 72, 102, 79, 97, 41], ⟨479, true, (124377/1000000)⟩⟩, ⟨.polynomial 19, [74, 3, 72, 98, 73, 97, 42], ⟨789, true, (87373/500000)⟩⟩, ⟨.polynomial 20, [72, 99, 58, 107, 70, 15, 36], ⟨137, true, (7837/50000)⟩⟩, ⟨.polynomial 21, [50, 90, 65, 85, 67, 84, 32], ⟨136, true, (26457/250000)⟩⟩, ⟨.polynomial 22, [106, 76, 101, 83, 104, 5, 43], ⟨457, true, (11341/100000)⟩⟩, ⟨.polynomial 23, [102, 76, 94, 6, 101, 77, 44], ⟨578, true, (51737/250000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (51737/250000)⟩, ⟨457, true, (11341/100000)⟩, ⟨136, true, (26457/250000)⟩, ⟨137, true, (7837/50000)⟩, ⟨789, true, (87373/500000)⟩, ⟨479, true, (124377/1000000)⟩, ⟨127, true, (34643/250000)⟩, ⟨259, true, (51303/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 68, 94, 91, 112, 69, 32], ⟨36, true, (57339/500000)⟩⟩, ⟨.polynomial 25, [103, 67, 14, 22, 9, 68, 38], ⟨357, true, (25101/200000)⟩⟩, ⟨.polynomial 26, [56, 111, 99, 72, 101, 70, 29], ⟨16, true, (112813/1000000)⟩⟩, ⟨.polynomial 27, [81, 15, 21, 91, 115, 65, 28], ⟨27, true, (37199/250000)⟩⟩, ⟨.polynomial 28, [115, 66, 2, 16, 107, 80, 30], ⟨37, true, (167507/1000000)⟩⟩, ⟨.polynomial 29, [60, 93, 83, 70, 12, 67, 30], ⟨257, true, (68099/500000)⟩⟩, ⟨.polynomial 30, [105, 11, 100, 68, 104, 65, 30], ⟨47, true, (31273/200000)⟩⟩, ⟨.polynomial 31, [71, 107, 109, 69, 112, 65, 47], ⟨178, true, (71839/500000)⟩⟩]
def state3 : List Endpoint := [⟨178, true, (71839/500000)⟩, ⟨47, true, (31273/200000)⟩, ⟨257, true, (68099/500000)⟩, ⟨37, true, (167507/1000000)⟩, ⟨27, true, (37199/250000)⟩, ⟨16, true, (112813/1000000)⟩, ⟨357, true, (25101/200000)⟩, ⟨36, true, (57339/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [57, 107, 26, 62, 104, 0, 32], ⟨67, true, (21923/200000)⟩⟩, ⟨.polynomial 33, [111, 58, 22, 0, 17, 59, 46], ⟨567, true, (98343/1000000)⟩⟩, ⟨.polynomial 34, [118, 19, 74, 106, 115, 66, 49], ⟨469, true, (97459/1000000)⟩⟩, ⟨.polynomial 35, [7, 29, 89], ⟨29, true, (69007/200000)⟩⟩, ⟨.polynomial 36, [11, 119, 87], ⟨34, true, (150339/500000)⟩⟩, ⟨.polynomial 37, [8, 31, 79], ⟨39, true, (181873/500000)⟩⟩, ⟨.polynomial 38, [7, 117, 15], ⟨45, true, (14511/40000)⟩⟩, ⟨.polynomial 39, [8, 33, 20], ⟨49, true, (383981/1000000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (383981/1000000)⟩, ⟨45, true, (14511/40000)⟩, ⟨39, true, (181873/500000)⟩, ⟨34, true, (150339/500000)⟩, ⟨29, true, (69007/200000)⟩, ⟨469, true, (97459/1000000)⟩, ⟨567, true, (98343/1000000)⟩, ⟨67, true, (21923/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨49, true, (383981/1000000)⟩, ⟨45, true, (14511/40000)⟩, ⟨39, true, (181873/500000)⟩, ⟨34, true, (150339/500000)⟩, ⟨29, true, (69007/200000)⟩, ⟨469, true, (97459/1000000)⟩, ⟨567, true, (98343/1000000)⟩, ⟨67, true, (21923/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (31273/200000)⟩, ⟨257, true, (68099/500000)⟩, ⟨27, true, (37199/250000)⟩, ⟨16, true, (112813/1000000)⟩, ⟨36, true, (57339/500000)⟩, ⟨578, true, (51737/250000)⟩, ⟨457, true, (11341/100000)⟩, ⟨136, true, (26457/250000)⟩, ⟨137, true, (7837/50000)⟩, ⟨789, true, (87373/500000)⟩, ⟨479, true, (124377/1000000)⟩, ⟨127, true, (34643/250000)⟩, ⟨259, true, (51303/500000)⟩, ⟨59, true, (21567/200000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨568, true, (122091/1000000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨126, true, (96827/1000000)⟩, ⟨235, true, (23679/250000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (138517357/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52603973147/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 73, 74, 76, 78, 79, 80, 82, 83, 84, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 103, 104, 105, 106, 107, 108, 110, 113, 114, 116, 118, 119, 121, 123, 129, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [92, 7, 6], ⟨56, true, (150479/500000)⟩⟩, ⟨.polynomial 41, [93, 47, 15], ⟨78, false, (576547/1000000)⟩⟩, ⟨.polynomial 42, [14, 90, 61], ⟨18, true, (298813/1000000)⟩⟩, ⟨.polynomial 43, [10, 91, 60], ⟨78, true, (59123/200000)⟩⟩, ⟨.polynomial 44, [11, 33, 60], ⟨69, true, (152927/500000)⟩⟩, ⟨.polynomial 45, [93, 49, 28], ⟨69, false, (331661/500000)⟩⟩, ⟨.polynomial 46, [86, 84, 30], ⟨258, true, (308091/1000000)⟩⟩, ⟨.polynomial 47, [34, 85, 66], ⟨128, true, (282827/1000000)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (282827/1000000)⟩, ⟨258, true, (308091/1000000)⟩, ⟨69, false, (331661/500000)⟩, ⟨69, true, (152927/500000)⟩, ⟨78, true, (59123/200000)⟩, ⟨18, true, (298813/1000000)⟩, ⟨78, false, (576547/1000000)⟩, ⟨56, true, (150479/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [28, 84, 66], ⟨129, true, (81143/250000)⟩⟩, ⟨.polynomial 49, [83, 78, 14], ⟨349, true, (283459/1000000)⟩⟩, ⟨.polynomial 50, [25, 74, 72], ⟨145, true, (29941/100000)⟩⟩, ⟨.polynomial 51, [75, 30, 69], ⟨149, true, (310377/1000000)⟩⟩, ⟨.polynomial 52, [20, 70, 30], ⟨189, true, (12857/31250)⟩⟩, ⟨.polynomial 53, [17, 7], ⟨26, true, (121311/1000000)⟩⟩, ⟨.polynomial 54, [9, 66], ⟨269, true, (133767/1000000)⟩⟩, ⟨.polynomial 55, [83, 13], ⟨38, true, (121759/1000000)⟩⟩]
def state6 : List Endpoint := [⟨38, true, (121759/1000000)⟩, ⟨269, true, (133767/1000000)⟩, ⟨26, true, (121311/1000000)⟩, ⟨189, true, (12857/31250)⟩, ⟨149, true, (310377/1000000)⟩, ⟨145, true, (29941/100000)⟩, ⟨349, true, (283459/1000000)⟩, ⟨129, true, (81143/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [46], ⟨13, true, (103239/1000000)⟩⟩, ⟨.polynomial 57, [6], ⟨134, false, (70059/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [73, 99, 112, 4, 72, 65], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [74, 100, 113, 5, 41, 40, 84], ⟨569, true, (48147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [74, 30, 112, 31, 75, 63], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [73, 97, 50, 32, 34, 106, 90], ⟨367, true, (48251/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [74, 98, 51, 33, 23, 105, 87], ⟨457, true, (3399/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [75, 99, 52, 34, 22, 103, 3], ⟨567, true, (31863/250000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (31863/250000)⟩, ⟨457, true, (3399/20000)⟩, ⟨367, true, (48251/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨569, true, (48147/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (70059/100000)⟩, ⟨13, true, (103239/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [76, 100, 53, 35, 115, 17, 50], ⟨578, true, (118651/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [76, 99, 119, 38, 115, 42, 89], ⟨167, true, (100099/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [7, 2, 33, 118, 119, 92, 89], ⟨478, true, (33177/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [73, 51, 115, 26, 57, 24], ⟨16, true, (28389/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 52, 116, 27, 125, 56, 112], ⟨236, true, (46591/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [75, 4, 25, 121, 75], ⟨78, false, (546193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [76, 5, 26, 122, 52, 117], ⟨79, true, (55003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 6, 27, 123, 128, 59, 115], ⟨237, true, (46789/500000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (46789/500000)⟩, ⟨79, true, (55003/500000)⟩, ⟨78, false, (546193/1000000)⟩, ⟨236, true, (46591/500000)⟩, ⟨16, true, (28389/250000)⟩, ⟨478, true, (33177/250000)⟩, ⟨167, true, (100099/1000000)⟩, ⟨578, true, (118651/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [78, 7, 28, 124, 81, 68], ⟨378, false, (508089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 8, 29, 125, 122, 94, 20], ⟨179, true, (63393/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [79, 93, 122, 6, 43, 98, 7], ⟨467, true, (53407/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [80, 94, 123, 7, 35, 23, 60], ⟨469, true, (166629/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 93, 124, 43, 37, 13, 102], ⟨456, true, (38009/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 94, 125, 44, 128, 12], ⟨568, true, (39643/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 95, 126, 45, 125, 56], ⟨689, true, (1849/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 4, 118, 120, 123, 111, 107], ⟨368, true, (60987/500000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (60987/500000)⟩, ⟨689, true, (1849/12500)⟩, ⟨568, true, (39643/250000)⟩, ⟨456, true, (38009/250000)⟩, ⟨469, true, (166629/1000000)⟩, ⟨467, true, (53407/500000)⟩, ⟨179, true, (63393/500000)⟩, ⟨378, false, (508089/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (60987/500000)⟩, ⟨689, true, (1849/12500)⟩, ⟨568, true, (39643/250000)⟩, ⟨456, true, (38009/250000)⟩, ⟨469, true, (166629/1000000)⟩, ⟨179, true, (63393/500000)⟩, ⟨378, false, (508089/1000000)⟩, ⟨237, true, (46789/500000)⟩, ⟨79, true, (55003/500000)⟩, ⟨78, false, (546193/1000000)⟩, ⟨236, true, (46591/500000)⟩, ⟨478, true, (33177/250000)⟩, ⟨167, true, (100099/1000000)⟩, ⟨567, true, (31863/250000)⟩, ⟨457, true, (3399/20000)⟩, ⟨367, true, (48251/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (70059/100000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨38, true, (121759/1000000)⟩, ⟨269, true, (133767/1000000)⟩, ⟨149, true, (310377/1000000)⟩, ⟨349, true, (283459/1000000)⟩, ⟨129, true, (81143/250000)⟩, ⟨128, true, (282827/1000000)⟩, ⟨18, true, (298813/1000000)⟩, ⟨56, true, (150479/500000)⟩, ⟨39, true, (181873/500000)⟩, ⟨34, true, (150339/500000)⟩, ⟨29, true, (69007/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (31273/200000)⟩, ⟨257, true, (68099/500000)⟩, ⟨136, true, (26457/250000)⟩, ⟨789, true, (87373/500000)⟩, ⟨479, true, (124377/1000000)⟩, ⟨127, true, (34643/250000)⟩, ⟨59, true, (21567/200000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨235, true, (23679/250000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 30, 31, 32, 37, 39, 42, 43, 44, 48, 49, 50, 56, 58, 59, 60, 62, 65, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 90, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [52, 4, 21, 83, 50, 43], ⟨169, false, (16007/31250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [52, 3, 82, 83, 80, 65, 36], ⟨679, true, (102057/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [52, 7, 81, 39, 42, 76, 75], ⟨357, true, (146927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [50, 7, 75, 80, 100, 99, 33], ⟨26, true, (28307/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [50, 67, 4, 38, 80, 72, 15], ⟨467, true, (124159/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [51, 68, 5, 39, 28, 27, 44], ⟨469, true, (167011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [12, 68, 6, 21, 25, 96, 32], ⟨16, true, (33491/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [52, 8, 79, 7, 93, 32, 31], ⟨126, true, (159521/1000000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (159521/1000000)⟩, ⟨16, true, (33491/250000)⟩, ⟨469, true, (167011/1000000)⟩, ⟨467, true, (124159/1000000)⟩, ⟨26, true, (28307/200000)⟩, ⟨357, true, (146927/1000000)⟩, ⟨679, true, (102057/1000000)⟩, ⟨169, false, (16007/31250)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [53, 9, 80, 8, 15, 88, 87], ⟨267, true, (118193/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 75, 77, 23, 103, 36, 2], ⟨67, true, (34761/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [54, 76, 78, 24, 103, 101, 36], ⟨78, true, (17623/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 77, 79, 25, 59, 29], ⟨347, false, (17693/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [56, 78, 80, 26, 79, 14, 75], ⟨678, true, (4147/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [56, 18, 49, 81, 109, 108, 43], ⟨27, true, (44219/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [57, 19, 50, 82, 43, 33, 42], ⟨37, true, (47777/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [58, 20, 51, 83, 99, 39], ⟨127, true, (76609/500000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (76609/500000)⟩, ⟨37, true, (47777/250000)⟩, ⟨27, true, (44219/250000)⟩, ⟨678, true, (4147/40000)⟩, ⟨347, false, (17693/31250)⟩, ⟨78, true, (17623/50000)⟩, ⟨67, true, (34761/250000)⟩, ⟨267, true, (118193/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [59, 21, 52, 84, 59], ⟨479, false, (340817/1000000)⟩⟩, ⟨.polynomial 58, [104, 75], ⟨289, true, (24029/62500)⟩⟩, ⟨.polynomial 59, [14, 112, 101], ⟨24, true, (65507/200000)⟩⟩, ⟨.polynomial 60, [5, 111, 52], ⟨25, true, (203037/500000)⟩⟩, ⟨.polynomial 61, [6, 28, 99], ⟨29, true, (189941/500000)⟩⟩, ⟨.polynomial 61, [79, 29, 100], ⟨27, false, (11643/31250)⟩⟩, ⟨.polynomial 62, [7, 114, 19], ⟨35, true, (86207/200000)⟩⟩, ⟨.polynomial 63, [55, 115, 37], ⟨45, true, (83863/200000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (83863/200000)⟩, ⟨35, true, (86207/200000)⟩, ⟨27, false, (11643/31250)⟩, ⟨29, true, (189941/500000)⟩, ⟨25, true, (203037/500000)⟩, ⟨24, true, (65507/200000)⟩, ⟨289, true, (24029/62500)⟩, ⟨479, false, (340817/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨45, true, (83863/200000)⟩, ⟨35, true, (86207/200000)⟩, ⟨27, false, (11643/31250)⟩, ⟨29, true, (189941/500000)⟩, ⟨25, true, (203037/500000)⟩, ⟨24, true, (65507/200000)⟩, ⟨289, true, (24029/62500)⟩, ⟨479, false, (340817/1000000)⟩, ⟨127, true, (76609/500000)⟩, ⟨37, true, (47777/250000)⟩, ⟨678, true, (4147/40000)⟩, ⟨347, false, (17693/31250)⟩, ⟨78, true, (17623/50000)⟩, ⟨67, true, (34761/250000)⟩, ⟨267, true, (118193/1000000)⟩, ⟨126, true, (159521/1000000)⟩, ⟨16, true, (33491/250000)⟩, ⟨469, true, (167011/1000000)⟩, ⟨467, true, (124159/1000000)⟩, ⟨679, true, (102057/1000000)⟩, ⟨169, false, (16007/31250)⟩, ⟨368, true, (60987/500000)⟩, ⟨568, true, (39643/250000)⟩, ⟨456, true, (38009/250000)⟩, ⟨179, true, (63393/500000)⟩, ⟨79, true, (55003/500000)⟩, ⟨78, false, (546193/1000000)⟩, ⟨236, true, (46591/500000)⟩, ⟨478, true, (33177/250000)⟩, ⟨167, true, (100099/1000000)⟩, ⟨567, true, (31863/250000)⟩, ⟨457, true, (3399/20000)⟩, ⟨367, true, (48251/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨38, true, (121759/1000000)⟩, ⟨269, true, (133767/1000000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (31273/200000)⟩, ⟨789, true, (87373/500000)⟩, ⟨479, true, (124377/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 55, 56, 59, 60, 62, 65, 66, 67, 68, 69, 70, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [38, 25, 40], ⟨49, true, (97687/250000)⟩⟩, ⟨.polynomial 65, [86, 14, 31], ⟨56, true, (44937/125000)⟩⟩, ⟨.polynomial 66, [54, 0, 83], ⟨568, false, (423999/1000000)⟩⟩, ⟨.polynomial 67, [19, 84, 63], ⟨18, true, (79991/250000)⟩⟩, ⟨.polynomial 68, [17, 29, 23], ⟨69, true, (351107/1000000)⟩⟩, ⟨.polynomial 69, [81, 80, 28], ⟨245, true, (84509/250000)⟩⟩, ⟨.polynomial 70, [82, 20, 24], ⟨247, true, (41919/125000)⟩⟩, ⟨.polynomial 71, [83, 43, 24], ⟨249, true, (196889/500000)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (196889/500000)⟩, ⟨247, true, (41919/125000)⟩, ⟨245, true, (84509/250000)⟩, ⟨69, true, (351107/1000000)⟩, ⟨18, true, (79991/250000)⟩, ⟨568, false, (423999/1000000)⟩, ⟨56, true, (44937/125000)⟩, ⟨49, true, (97687/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [83, 82, 30], ⟨258, true, (86143/250000)⟩⟩, ⟨.polynomial 73, [24, 83, 69], ⟨128, true, (345521/1000000)⟩⟩, ⟨.polynomial 74, [18, 83, 34], ⟨129, true, (93251/250000)⟩⟩, ⟨.polynomial 75, [25, 85, 21], ⟨278, true, (78717/250000)⟩⟩, ⟨.polynomial 76, [83, 44, 30], ⟨347, true, (313661/1000000)⟩⟩, ⟨.polynomial 77, [84, 82, 30], ⟨349, true, (353011/1000000)⟩⟩, ⟨.polynomial 78, [46, 35, 24], ⟨378, true, (322151/1000000)⟩⟩, ⟨.polynomial 79, [46, 80, 78], ⟨145, true, (7119/20000)⟩⟩]
def state14 : List Endpoint := [⟨145, true, (7119/20000)⟩, ⟨378, true, (322151/1000000)⟩, ⟨349, true, (353011/1000000)⟩, ⟨347, true, (313661/1000000)⟩, ⟨278, true, (78717/250000)⟩, ⟨129, true, (93251/250000)⟩, ⟨128, true, (345521/1000000)⟩, ⟨258, true, (86143/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [79, 46, 45], ⟨156, true, (320551/1000000)⟩⟩, ⟨.polynomial 81, [46, 41, 36], ⟨169, true, (164471/500000)⟩⟩, ⟨.polynomial 82, [55, 42, 57], ⟨189, true, (44521/100000)⟩⟩, ⟨.polynomial 1, [108, 99, 22, 54, 73], ⟨28, true, (26401/200000)⟩⟩, ⟨.polynomial 3, [20, 16, 106, 62, 72], ⟨14, true, (185933/1000000)⟩⟩, ⟨.polynomial 4, [105, 103, 62, 17, 72], ⟨15, true, (113001/1000000)⟩⟩, ⟨.polynomial 5, [107, 102, 63, 34, 74], ⟨79, true, (116999/1000000)⟩⟩, ⟨.polynomial 6, [112, 14, 27, 101, 80], ⟨235, true, (15927/125000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (15927/125000)⟩, ⟨79, true, (116999/1000000)⟩, ⟨15, true, (113001/1000000)⟩, ⟨14, true, (185933/1000000)⟩, ⟨28, true, (26401/200000)⟩, ⟨189, true, (44521/100000)⟩, ⟨169, true, (164471/500000)⟩, ⟨156, true, (320551/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [113, 30, 27, 102, 81], ⟨239, true, (64871/500000)⟩⟩, ⟨.polynomial 10, [109, 91, 66, 92, 78], ⟨589, true, (108073/1000000)⟩⟩, ⟨.polynomial 84, [24, 86, 107, 9, 23], ⟨16, true, (149161/1000000)⟩⟩, ⟨.polynomial 85, [39, 100, 4, 15, 29], ⟨789, true, (37371/200000)⟩⟩, ⟨.polynomial 12, [114, 2, 108, 95, 80], ⟨489, true, (108037/1000000)⟩⟩, ⟨.polynomial 86, [110, 1, 109, 39, 55], ⟨689, true, (81773/500000)⟩⟩, ⟨.polynomial 15, [112, 4, 110, 92, 73], ⟨59, true, (21621/200000)⟩⟩, ⟨.polynomial 16, [23, 92, 104, 97, 38], ⟨259, true, (33207/250000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (33207/250000)⟩, ⟨59, true, (21621/200000)⟩, ⟨689, true, (81773/500000)⟩, ⟨489, true, (108037/1000000)⟩, ⟨789, true, (37371/200000)⟩, ⟨16, true, (149161/1000000)⟩, ⟨589, true, (108073/1000000)⟩, ⟨239, true, (64871/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [18, 93, 100, 98, 39], ⟨359, true, (15213/125000)⟩⟩, ⟨.polynomial 17, [110, 118, 98, 37, 26, 11, 86], ⟨127, true, (1351/8000)⟩⟩, ⟨.polynomial 18, [27, 3, 107, 34, 26, 119, 92], ⟨479, true, (162131/1000000)⟩⟩, ⟨.polynomial 19, [23, 4, 41, 120, 108, 119, 93], ⟨789, true, (194689/1000000)⟩⟩, ⟨.polynomial 20, [108, 121, 101, 37, 23, 14, 89], ⟨137, true, (33451/200000)⟩⟩, ⟨.polynomial 88, [65, 64, 22, 113, 107, 51, 48], ⟨268, true, (23543/250000)⟩⟩, ⟨.polynomial 23, [123, 44, 50, 6, 122, 111, 94], ⟨578, true, (255591/1000000)⟩⟩, ⟨.polynomial 24, [19, 108, 119, 66, 42, 60, 87], ⟨36, true, (140651/1000000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (140651/1000000)⟩, ⟨578, true, (255591/1000000)⟩, ⟨268, true, (23543/250000)⟩, ⟨137, true, (33451/200000)⟩, ⟨789, true, (194689/1000000)⟩, ⟨479, true, (162131/1000000)⟩, ⟨127, true, (1351/8000)⟩, ⟨359, true, (15213/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨36, true, (140651/1000000)⟩, ⟨578, true, (255591/1000000)⟩, ⟨268, true, (23543/250000)⟩, ⟨137, true, (33451/200000)⟩, ⟨789, true, (194689/1000000)⟩, ⟨479, true, (162131/1000000)⟩, ⟨127, true, (1351/8000)⟩, ⟨359, true, (15213/125000)⟩, ⟨259, true, (33207/250000)⟩, ⟨59, true, (21621/200000)⟩, ⟨689, true, (81773/500000)⟩, ⟨489, true, (108037/1000000)⟩, ⟨16, true, (149161/1000000)⟩, ⟨239, true, (64871/500000)⟩, ⟨235, true, (15927/125000)⟩, ⟨79, true, (116999/1000000)⟩, ⟨15, true, (113001/1000000)⟩, ⟨14, true, (185933/1000000)⟩, ⟨189, true, (44521/100000)⟩, ⟨169, true, (164471/500000)⟩, ⟨145, true, (7119/20000)⟩, ⟨378, true, (322151/1000000)⟩, ⟨349, true, (353011/1000000)⟩, ⟨347, true, (313661/1000000)⟩, ⟨129, true, (93251/250000)⟩, ⟨128, true, (345521/1000000)⟩, ⟨245, true, (84509/250000)⟩, ⟨69, true, (351107/1000000)⟩, ⟨18, true, (79991/250000)⟩, ⟨49, true, (97687/250000)⟩, ⟨27, false, (11643/31250)⟩, ⟨29, true, (189941/500000)⟩, ⟨25, true, (203037/500000)⟩, ⟨24, true, (65507/200000)⟩, ⟨479, false, (340817/1000000)⟩, ⟨37, true, (47777/250000)⟩, ⟨678, true, (4147/40000)⟩, ⟨78, true, (17623/50000)⟩, ⟨267, true, (118193/1000000)⟩, ⟨467, true, (124159/1000000)⟩, ⟨679, true, (102057/1000000)⟩, ⟨169, false, (16007/31250)⟩, ⟨368, true, (60987/500000)⟩, ⟨179, true, (63393/500000)⟩, ⟨236, true, (46591/500000)⟩, ⟨478, true, (33177/250000)⟩, ⟨567, true, (31863/250000)⟩, ⟨457, true, (3399/20000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 34, 35, 36, 39, 42, 43, 44, 45, 47, 49, 50, 52, 54, 58, 59, 60, 61, 64, 67, 68, 70, 71, 73, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 89, [25, 75, 18, 44, 24, 42, 55], ⟨136, true, (1359/10000)⟩⟩, ⟨.polynomial 27, [80, 18, 16, 83, 32, 72, 52], ⟨27, true, (5799/31250)⟩⟩, ⟨.polynomial 29, [70, 84, 81, 22, 10, 73, 53], ⟨257, true, (153977/1000000)⟩⟩, ⟨.polynomial 90, [71, 81, 77, 23, 10, 74, 54], ⟨357, true, (15037/100000)⟩⟩, ⟨.polynomial 30, [32, 9, 89, 75, 91, 49, 54], ⟨47, true, (11663/62500)⟩⟩, ⟨.polynomial 91, [33, 73, 23, 95, 92, 6, 63], ⟨157, true, (108307/1000000)⟩⟩, ⟨.polynomial 92, [97, 25, 17, 18, 35, 73, 64], ⟨146, true, (20569/125000)⟩⟩, ⟨.polynomial 31, [80, 95, 96, 78, 98, 1, 67], ⟨178, true, (149867/1000000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (149867/1000000)⟩, ⟨146, true, (20569/125000)⟩, ⟨157, true, (108307/1000000)⟩, ⟨47, true, (11663/62500)⟩, ⟨357, true, (15037/100000)⟩, ⟨257, true, (153977/1000000)⟩, ⟨27, true, (5799/31250)⟩, ⟨136, true, (1359/10000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [48, 36, 23, 75, 35, 0, 58], ⟨67, true, (69677/500000)⟩⟩, ⟨.polynomial 93, [41, 45, 6, 95, 99, 11, 39], ⟨568, true, (174937/1000000)⟩⟩, ⟨.polynomial 35, [8, 25, 89], ⟨29, true, (395567/1000000)⟩⟩, ⟨.polynomial 36, [11, 103, 88], ⟨34, true, (326651/1000000)⟩⟩, ⟨.polynomial 94, [47, 102, 8], ⟨35, true, (217239/500000)⟩⟩, ⟨.polynomial 37, [48, 28, 87], ⟨39, true, (401107/1000000)⟩⟩, ⟨.polynomial 38, [9, 104, 61], ⟨45, true, (224779/500000)⟩⟩, ⟨.polynomial 40, [105, 6, 61], ⟨56, true, (179903/500000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (179903/500000)⟩, ⟨45, true, (224779/500000)⟩, ⟨39, true, (401107/1000000)⟩, ⟨35, true, (217239/500000)⟩, ⟨34, true, (326651/1000000)⟩, ⟨29, true, (395567/1000000)⟩, ⟨568, true, (174937/1000000)⟩, ⟨67, true, (69677/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 41, [106, 75, 17], ⟨78, false, (16497/31250)⟩⟩, ⟨.polynomial 41, [107, 54, 18], ⟨58, true, (701051/1000000)⟩⟩, ⟨.polynomial 42, [30, 104, 85], ⟨18, true, (335161/1000000)⟩⟩, ⟨.polynomial 44, [10, 34, 59], ⟨69, true, (35841/100000)⟩⟩, ⟨.polynomial 45, [106, 78, 30], ⟨69, false, (619949/1000000)⟩⟩, ⟨.polynomial 95, [69, 100, 55], ⟨249, false, (844817/1000000)⟩⟩, ⟨.polynomial 48, [28, 101, 65], ⟨129, true, (388661/1000000)⟩⟩, ⟨.polynomial 96, [61, 25, 59], ⟨278, true, (7901/25000)⟩⟩]
def state20 : List Endpoint := [⟨278, true, (7901/25000)⟩, ⟨129, true, (388661/1000000)⟩, ⟨249, false, (844817/1000000)⟩, ⟨69, false, (619949/1000000)⟩, ⟨69, true, (35841/100000)⟩, ⟨18, true, (335161/1000000)⟩, ⟨58, true, (701051/1000000)⟩, ⟨78, false, (16497/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 97, [20, 27, 18], ⟨135, true, (106483/250000)⟩⟩, ⟨.polynomial 50, [72, 96, 19], ⟨145, true, (371257/1000000)⟩⟩, ⟨.polynomial 51, [97, 31, 69], ⟨149, true, (381917/1000000)⟩⟩, ⟨.polynomial 52, [19, 70, 31], ⟨189, true, (235671/500000)⟩⟩, ⟨.polynomial 53, [17, 7], ⟨26, true, (155849/1000000)⟩⟩, ⟨.polynomial 54, [9, 92], ⟨269, true, (156753/1000000)⟩⟩, ⟨.polynomial 55, [51, 13], ⟨38, true, (155909/1000000)⟩⟩, ⟨.polynomial 98, [8, 72], ⟨126, true, (38811/200000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (38811/200000)⟩, ⟨38, true, (155909/1000000)⟩, ⟨269, true, (156753/1000000)⟩, ⟨26, true, (155849/1000000)⟩, ⟨189, true, (235671/500000)⟩, ⟨149, true, (381917/1000000)⟩, ⟨145, true, (371257/1000000)⟩, ⟨135, true, (106483/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 99, [5, 73], ⟨469, true, (5959/31250)⟩⟩, ⟨.polynomial 56, [49], ⟨13, true, (113001/1000000)⟩⟩, ⟨.polynomial 57, [8], ⟨134, false, (628743/1000000)⟩⟩, ⟨.polynomial 100, [10], ⟨345, false, (143517/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [102, 117, 128, 7, 45, 44, 108], ⟨569, true, (25101/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [103, 118, 129, 8, 125, 43, 108], ⟨167, true, (51613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [101, 117, 53, 36, 25, 52, 45], ⟨357, true, (173401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [102, 118, 54, 37, 24, 65, 111], ⟨457, true, (200419/1000000)⟩⟩]
def state22 : List Endpoint := [⟨457, true, (200419/1000000)⟩, ⟨357, true, (173401/1000000)⟩, ⟨167, true, (51613/500000)⟩, ⟨569, true, (25101/250000)⟩, ⟨345, false, (143517/250000)⟩, ⟨134, false, (628743/1000000)⟩, ⟨13, true, (113001/1000000)⟩, ⟨469, true, (5959/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨457, true, (200419/1000000)⟩, ⟨357, true, (173401/1000000)⟩, ⟨167, true, (51613/500000)⟩, ⟨569, true, (25101/250000)⟩, ⟨345, false, (143517/250000)⟩, ⟨134, false, (628743/1000000)⟩, ⟨13, true, (113001/1000000)⟩, ⟨469, true, (5959/31250)⟩, ⟨126, true, (38811/200000)⟩, ⟨38, true, (155909/1000000)⟩, ⟨269, true, (156753/1000000)⟩, ⟨189, true, (235671/500000)⟩, ⟨149, true, (381917/1000000)⟩, ⟨278, true, (7901/25000)⟩, ⟨249, false, (844817/1000000)⟩, ⟨69, true, (35841/100000)⟩, ⟨18, true, (335161/1000000)⟩, ⟨58, true, (701051/1000000)⟩, ⟨78, false, (16497/31250)⟩, ⟨56, true, (179903/500000)⟩, ⟨45, true, (224779/500000)⟩, ⟨39, true, (401107/1000000)⟩, ⟨34, true, (326651/1000000)⟩, ⟨29, true, (395567/1000000)⟩, ⟨568, true, (174937/1000000)⟩, ⟨67, true, (69677/500000)⟩, ⟨178, true, (149867/1000000)⟩, ⟨146, true, (20569/125000)⟩, ⟨157, true, (108307/1000000)⟩, ⟨47, true, (11663/62500)⟩, ⟨257, true, (153977/1000000)⟩, ⟨27, true, (5799/31250)⟩, ⟨136, true, (1359/10000)⟩, ⟨578, true, (255591/1000000)⟩, ⟨268, true, (23543/250000)⟩, ⟨137, true, (33451/200000)⟩, ⟨789, true, (194689/1000000)⟩, ⟨479, true, (162131/1000000)⟩, ⟨127, true, (1351/8000)⟩, ⟨59, true, (21621/200000)⟩, ⟨489, true, (108037/1000000)⟩, ⟨239, true, (64871/500000)⟩, ⟨79, true, (116999/1000000)⟩, ⟨15, true, (113001/1000000)⟩, ⟨378, true, (322151/1000000)⟩, ⟨349, true, (353011/1000000)⟩, ⟨347, true, (313661/1000000)⟩, ⟨24, true, (65507/200000)⟩, ⟨678, true, (4147/40000)⟩, ⟨78, true, (17623/50000)⟩, ⟨267, true, (118193/1000000)⟩, ⟨467, true, (124159/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 49, 51, 53, 55, 56, 61, 62, 63, 73, 76, 77, 78, 79, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [67, 83, 42, 31, 19, 84, 3], ⟨567, true, (2164/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 0, 26, 93, 94, 78, 75], ⟨478, true, (136149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [65, 26, 91, 21, 45, 18], ⟨16, true, (5983/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [66, 36, 52, 95, 42, 91], ⟨79, true, (29277/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 37, 53, 96, 94, 77, 15], ⟨179, true, (133143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [23, 53, 94, 30, 25, 5, 82], ⟨456, true, (45487/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [24, 54, 95, 31, 23, 39], ⟨568, true, (91353/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [25, 55, 96, 32, 95, 43], ⟨689, true, (5331/31250)⟩⟩]
def state23 : List Endpoint := [⟨689, true, (5331/31250)⟩, ⟨568, true, (91353/500000)⟩, ⟨456, true, (45487/250000)⟩, ⟨179, true, (133143/1000000)⟩, ⟨79, true, (29277/250000)⟩, ⟨16, true, (5983/40000)⟩, ⟨478, true, (136149/1000000)⟩, ⟨567, true, (2164/15625)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [70, 0, 23, 97, 104, 94, 49], ⟨236, true, (48449/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [71, 45, 5, 58, 105, 95, 50], ⟨237, true, (53887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [62, 61, 60, 95, 96, 90, 54], ⟨368, true, (16087/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [25, 18, 21, 96, 71, 66], ⟨169, false, (509441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [73, 5, 46, 96, 95, 84, 48], ⟨679, true, (104267/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [73, 8, 96, 51, 4, 45, 92], ⟨367, true, (100833/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [72, 85, 3, 46, 60, 89, 12], ⟨467, true, (131239/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [73, 86, 4, 47, 60, 27, 55], ⟨469, true, (96069/500000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (96069/500000)⟩, ⟨467, true, (131239/1000000)⟩, ⟨367, true, (100833/1000000)⟩, ⟨679, true, (104267/1000000)⟩, ⟨169, false, (509441/1000000)⟩, ⟨368, true, (16087/125000)⟩, ⟨237, true, (53887/500000)⟩, ⟨236, true, (48449/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [73, 8, 95, 5, 6, 29, 99], ⟨267, true, (63357/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 45, 92, 17, 111, 36, 14], ⟨67, true, (2442/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [74, 46, 93, 18, 111, 35, 34], ⟨78, true, (183709/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [75, 47, 94, 19, 23, 24], ⟨347, false, (500629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [76, 48, 95, 20, 94, 13, 91], ⟨678, true, (26901/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [76, 16, 58, 96, 68, 116, 44], ⟨27, true, (39779/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [77, 17, 59, 97, 44, 28, 43], ⟨37, true, (211537/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [78, 18, 60, 98, 78], ⟨479, false, (16723/50000)⟩⟩]
def state25 : List Endpoint := [⟨479, false, (16723/50000)⟩, ⟨37, true, (211537/1000000)⟩, ⟨27, true, (39779/200000)⟩, ⟨678, true, (26901/250000)⟩, ⟨347, false, (500629/1000000)⟩, ⟨78, true, (183709/500000)⟩, ⟨67, true, (2442/15625)⟩, ⟨267, true, (63357/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨479, false, (16723/50000)⟩, ⟨37, true, (211537/1000000)⟩, ⟨27, true, (39779/200000)⟩, ⟨678, true, (26901/250000)⟩, ⟨347, false, (500629/1000000)⟩, ⟨78, true, (183709/500000)⟩, ⟨67, true, (2442/15625)⟩, ⟨267, true, (63357/500000)⟩, ⟨469, true, (96069/500000)⟩, ⟨467, true, (131239/1000000)⟩, ⟨367, true, (100833/1000000)⟩, ⟨679, true, (104267/1000000)⟩, ⟨169, false, (509441/1000000)⟩, ⟨368, true, (16087/125000)⟩, ⟨236, true, (48449/500000)⟩, ⟨689, true, (5331/31250)⟩, ⟨568, true, (91353/500000)⟩, ⟨456, true, (45487/250000)⟩, ⟨179, true, (133143/1000000)⟩, ⟨79, true, (29277/250000)⟩, ⟨16, true, (5983/40000)⟩, ⟨478, true, (136149/1000000)⟩, ⟨567, true, (2164/15625)⟩, ⟨457, true, (200419/1000000)⟩, ⟨357, true, (173401/1000000)⟩, ⟨167, true, (51613/500000)⟩, ⟨134, false, (628743/1000000)⟩, ⟨126, true, (38811/200000)⟩, ⟨38, true, (155909/1000000)⟩, ⟨269, true, (156753/1000000)⟩, ⟨178, true, (149867/1000000)⟩, ⟨146, true, (20569/125000)⟩, ⟨157, true, (108307/1000000)⟩, ⟨47, true, (11663/62500)⟩, ⟨257, true, (153977/1000000)⟩, ⟨578, true, (255591/1000000)⟩, ⟨268, true, (23543/250000)⟩, ⟨137, true, (33451/200000)⟩, ⟨789, true, (194689/1000000)⟩, ⟨479, true, (162131/1000000)⟩, ⟨127, true, (1351/8000)⟩, ⟨59, true, (21621/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 33, 34, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 60, [2, 81, 34], ⟨25, true, (27867/62500)⟩⟩, ⟨.polynomial 61, [3, 20, 73], ⟨29, true, (409003/1000000)⟩⟩, ⟨.polynomial 61, [58, 21, 74], ⟨27, false, (182737/500000)⟩⟩, ⟨.polynomial 62, [4, 84, 27], ⟨35, true, (238969/500000)⟩⟩, ⟨.polynomial 101, [5, 23, 71], ⟨39, true, (84329/200000)⟩⟩, ⟨.polynomial 63, [38, 86, 28], ⟨45, true, (480027/1000000)⟩⟩, ⟨.polynomial 65, [87, 12, 28], ⟨56, true, (48473/125000)⟩⟩, ⟨.polynomial 66, [59, 0, 85], ⟨568, false, (395711/1000000)⟩⟩]
def state26 : List Endpoint := [⟨568, false, (395711/1000000)⟩, ⟨56, true, (48473/125000)⟩, ⟨45, true, (480027/1000000)⟩, ⟨39, true, (84329/200000)⟩, ⟨35, true, (238969/500000)⟩, ⟨27, false, (182737/500000)⟩, ⟨29, true, (409003/1000000)⟩, ⟨25, true, (27867/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 102, [89, 13, 43], ⟨58, true, (716009/1000000)⟩⟩, ⟨.polynomial 102, [61, 90, 14], ⟨578, false, (416077/1000000)⟩⟩, ⟨.polynomial 67, [30, 88, 70], ⟨18, true, (13423/40000)⟩⟩, ⟨.polynomial 69, [85, 84, 28], ⟨245, true, (91987/250000)⟩⟩, ⟨.polynomial 103, [86, 39, 43], ⟨124, true, (451607/1000000)⟩⟩, ⟨.polynomial 70, [87, 20, 22], ⟨247, true, (350953/1000000)⟩⟩, ⟨.polynomial 71, [88, 43, 22], ⟨249, true, (441891/1000000)⟩⟩, ⟨.polynomial 72, [88, 51, 31], ⟨258, true, (184939/500000)⟩⟩]
def state27 : List Endpoint := [⟨258, true, (184939/500000)⟩, ⟨249, true, (441891/1000000)⟩, ⟨247, true, (350953/1000000)⟩, ⟨124, true, (451607/1000000)⟩, ⟨245, true, (91987/250000)⟩, ⟨18, true, (13423/40000)⟩, ⟨578, false, (416077/1000000)⟩, ⟨58, true, (716009/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 73, [43, 52, 76], ⟨128, true, (381227/1000000)⟩⟩, ⟨.polynomial 74, [57, 89, 35], ⟨129, true, (197509/500000)⟩⟩, ⟨.polynomial 75, [25, 54, 21], ⟨278, true, (32849/100000)⟩⟩, ⟨.polynomial 104, [55, 48, 34], ⟨289, true, (421517/1000000)⟩⟩, ⟨.polynomial 76, [90, 30, 29], ⟨347, true, (20317/62500)⟩⟩, ⟨.polynomial 77, [91, 89, 29], ⟨349, true, (189069/500000)⟩⟩, ⟨.polynomial 105, [59, 89, 40], ⟨139, true, (196699/500000)⟩⟩, ⟨.polynomial 78, [33, 36, 26], ⟨378, true, (337133/1000000)⟩⟩]
def state28 : List Endpoint := [⟨378, true, (337133/1000000)⟩, ⟨139, true, (196699/500000)⟩, ⟨349, true, (189069/500000)⟩, ⟨347, true, (20317/62500)⟩, ⟨289, true, (421517/1000000)⟩, ⟨278, true, (32849/100000)⟩, ⟨129, true, (197509/500000)⟩, ⟨128, true, (381227/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [47, 88, 56], ⟨145, true, (200863/500000)⟩⟩, ⟨.polynomial 0, [89, 64, 43], ⟨149, true, (194137/500000)⟩⟩, ⟨.polynomial 80, [58, 48, 51], ⟨156, true, (350029/1000000)⟩⟩, ⟨.polynomial 82, [57, 45, 65], ⟨189, true, (477699/1000000)⟩⟩, ⟨.polynomial 106, [113, 19, 27, 56, 83], ⟨28, true, (77641/500000)⟩⟩, ⟨.polynomial 4, [20, 108, 70, 18, 80], ⟨15, true, (1467/12500)⟩⟩, ⟨.polynomial 5, [111, 107, 71, 35, 82], ⟨79, true, (118953/1000000)⟩⟩, ⟨.polynomial 6, [116, 15, 30, 106, 88], ⟨235, true, (138467/1000000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (138467/1000000)⟩, ⟨79, true, (118953/1000000)⟩, ⟨15, true, (1467/12500)⟩, ⟨28, true, (77641/500000)⟩, ⟨189, true, (477699/1000000)⟩, ⟨156, true, (350029/1000000)⟩, ⟨149, true, (194137/500000)⟩, ⟨145, true, (200863/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 83, [117, 12, 30, 107, 89], ⟨239, true, (70487/500000)⟩⟩, ⟨.polynomial 10, [24, 98, 74, 99, 86], ⟨589, true, (27769/250000)⟩⟩, ⟨.polynomial 84, [27, 94, 112, 7, 26], ⟨16, true, (867/5000)⟩⟩, ⟨.polynomial 107, [116, 16, 40, 69, 25], ⟨27, true, (13087/62500)⟩⟩, ⟨.polynomial 85, [41, 108, 5, 17, 33], ⟨789, true, (20041/100000)⟩⟩, ⟨.polynomial 108, [118, 13, 42, 61, 27], ⟨37, true, (57119/250000)⟩⟩, ⟨.polynomial 109, [119, 1, 43, 99, 28], ⟨79, true, (63459/500000)⟩⟩, ⟨.polynomial 12, [121, 5, 116, 105, 91], ⟨489, true, (108993/1000000)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (108993/1000000)⟩, ⟨79, true, (63459/500000)⟩, ⟨37, true, (57119/250000)⟩, ⟨789, true, (20041/100000)⟩, ⟨27, true, (13087/62500)⟩, ⟨16, true, (867/5000)⟩, ⟨589, true, (27769/250000)⟩, ⟨239, true, (70487/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨489, true, (108993/1000000)⟩, ⟨79, true, (63459/500000)⟩, ⟨37, true, (57119/250000)⟩, ⟨27, true, (13087/62500)⟩, ⟨16, true, (867/5000)⟩, ⟨589, true, (27769/250000)⟩, ⟨239, true, (70487/500000)⟩, ⟨235, true, (138467/1000000)⟩, ⟨15, true, (1467/12500)⟩, ⟨28, true, (77641/500000)⟩, ⟨189, true, (477699/1000000)⟩, ⟨156, true, (350029/1000000)⟩, ⟨149, true, (194137/500000)⟩, ⟨145, true, (200863/500000)⟩, ⟨378, true, (337133/1000000)⟩, ⟨139, true, (196699/500000)⟩, ⟨349, true, (189069/500000)⟩, ⟨347, true, (20317/62500)⟩, ⟨289, true, (421517/1000000)⟩, ⟨129, true, (197509/500000)⟩, ⟨128, true, (381227/1000000)⟩, ⟨249, true, (441891/1000000)⟩, ⟨247, true, (350953/1000000)⟩, ⟨124, true, (451607/1000000)⟩, ⟨245, true, (91987/250000)⟩, ⟨18, true, (13423/40000)⟩, ⟨58, true, (716009/1000000)⟩, ⟨56, true, (48473/125000)⟩, ⟨45, true, (480027/1000000)⟩, ⟨39, true, (84329/200000)⟩, ⟨35, true, (238969/500000)⟩, ⟨27, false, (182737/500000)⟩, ⟨25, true, (27867/62500)⟩, ⟨479, false, (16723/50000)⟩, ⟨678, true, (26901/250000)⟩, ⟨347, false, (500629/1000000)⟩, ⟨78, true, (183709/500000)⟩, ⟨67, true, (2442/15625)⟩, ⟨267, true, (63357/500000)⟩, ⟨469, true, (96069/500000)⟩, ⟨467, true, (131239/1000000)⟩, ⟨679, true, (104267/1000000)⟩, ⟨169, false, (509441/1000000)⟩, ⟨368, true, (16087/125000)⟩, ⟨236, true, (48449/500000)⟩, ⟨179, true, (133143/1000000)⟩, ⟨478, true, (136149/1000000)⟩, ⟨457, true, (200419/1000000)⟩, ⟨357, true, (173401/1000000)⟩, ⟨134, false, (628743/1000000)⟩, ⟨146, true, (20569/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 39, 40, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 58, 61, 63, 64, 66, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 110, [29, 80, 1, 6, 65], ⟨379, true, (24803/250000)⟩⟩, ⟨.polynomial 111, [2, 19, 86, 81, 66], ⟨789, true, (205079/1000000)⟩⟩, ⟨.polynomial 15, [89, 7, 87, 73, 54], ⟨59, true, (10851/100000)⟩⟩, ⟨.polynomial 16, [24, 73, 83, 77, 36], ⟨259, true, (148731/1000000)⟩⟩, ⟨.polynomial 87, [20, 74, 3, 78, 37], ⟨359, true, (33183/250000)⟩⟩, ⟨.polynomial 17, [28, 94, 78, 37, 27, 13, 67], ⟨127, true, (180657/1000000)⟩⟩, ⟨.polynomial 18, [28, 3, 86, 34, 27, 95, 73], ⟨479, true, (179449/1000000)⟩⟩, ⟨.polynomial 20, [86, 96, 80, 37, 24, 15, 69], ⟨137, true, (177499/1000000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (177499/1000000)⟩, ⟨479, true, (179449/1000000)⟩, ⟨127, true, (180657/1000000)⟩, ⟨359, true, (33183/250000)⟩, ⟨259, true, (148731/1000000)⟩, ⟨59, true, (10851/100000)⟩, ⟨789, true, (205079/1000000)⟩, ⟨379, true, (24803/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 88, [54, 52, 22, 90, 85, 46, 43], ⟨268, true, (112519/1000000)⟩⟩, ⟨.polynomial 23, [98, 27, 45, 5, 35, 89, 74], ⟨578, true, (278737/1000000)⟩⟩, ⟨.polynomial 89, [30, 86, 20, 54, 29, 53, 67], ⟨136, true, (151261/1000000)⟩⟩, ⟨.polynomial 112, [55, 23, 87, 34, 17, 61, 60], ⟨269, true, (40883/250000)⟩⟩, ⟨.polynomial 29, [82, 35, 92, 25, 8, 85, 65], ⟨257, true, (33247/200000)⟩⟩, ⟨.polynomial 30, [38, 6, 98, 86, 100, 59, 65], ⟨47, true, (99581/500000)⟩⟩, ⟨.polynomial 91, [39, 84, 24, 103, 101, 4, 74], ⟨157, true, (115867/1000000)⟩⟩, ⟨.polynomial 113, [43, 84, 90, 19, 105, 26, 76], ⟨146, true, (723/4000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (723/4000)⟩, ⟨157, true, (115867/1000000)⟩, ⟨47, true, (99581/500000)⟩, ⟨257, true, (33247/200000)⟩, ⟨269, true, (40883/250000)⟩, ⟨136, true, (151261/1000000)⟩, ⟨578, true, (278737/1000000)⟩, ⟨268, true, (112519/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [91, 104, 42, 89, 106, 1, 78], ⟨178, true, (15589/100000)⟩⟩, ⟨.polynomial 93, [49, 51, 4, 103, 106, 8, 48], ⟨568, true, (202207/1000000)⟩⟩, ⟨.polynomial 114, [30, 61, 33, 90, 34, 87, 67], ⟨689, true, (48399/250000)⟩⟩, ⟨.polynomial 115, [112, 89, 26, 20, 49, 99, 86], ⟨379, true, (51211/500000)⟩⟩, ⟨.polynomial 116, [23, 109, 7], ⟨25, true, (468627/1000000)⟩⟩, ⟨.polynomial 35, [86, 22, 101], ⟨27, false, (22229/62500)⟩⟩, ⟨.polynomial 35, [25, 23, 102], ⟨29, true, (42931/100000)⟩⟩, ⟨.polynomial 94, [25, 112, 71], ⟨35, true, (494877/1000000)⟩⟩]
def state33 : List Endpoint := [⟨35, true, (494877/1000000)⟩, ⟨29, true, (42931/100000)⟩, ⟨27, false, (22229/62500)⟩, ⟨25, true, (468627/1000000)⟩, ⟨379, true, (51211/500000)⟩, ⟨689, true, (48399/250000)⟩, ⟨568, true, (202207/1000000)⟩, ⟨178, true, (15589/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [26, 25, 4], ⟨39, true, (57227/125000)⟩⟩, ⟨.polynomial 38, [11, 114, 72], ⟨45, true, (492581/1000000)⟩⟩, ⟨.polynomial 39, [12, 27, 19], ⟨49, true, (505529/1000000)⟩⟩, ⟨.polynomial 117, [88, 113, 9], ⟨56, false, (72661/125000)⟩⟩, ⟨.polynomial 41, [117, 89, 18], ⟨78, false, (252379/500000)⟩⟩, ⟨.polynomial 41, [118, 65, 19], ⟨58, true, (147831/200000)⟩⟩, ⟨.polynomial 42, [34, 116, 99], ⟨18, true, (1797/5000)⟩⟩, ⟨.polynomial 44, [68, 32, 72], ⟨69, true, (387473/1000000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (387473/1000000)⟩, ⟨18, true, (1797/5000)⟩, ⟨58, true, (147831/200000)⟩, ⟨78, false, (252379/500000)⟩, ⟨56, false, (72661/125000)⟩, ⟨49, true, (505529/1000000)⟩, ⟨45, true, (492581/1000000)⟩, ⟨39, true, (57227/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨69, true, (387473/1000000)⟩, ⟨18, true, (1797/5000)⟩, ⟨58, true, (147831/200000)⟩, ⟨78, false, (252379/500000)⟩, ⟨56, false, (72661/125000)⟩, ⟨49, true, (505529/1000000)⟩, ⟨45, true, (492581/1000000)⟩, ⟨39, true, (57227/125000)⟩, ⟨35, true, (494877/1000000)⟩, ⟨29, true, (42931/100000)⟩, ⟨27, false, (22229/62500)⟩, ⟨25, true, (468627/1000000)⟩, ⟨689, true, (48399/250000)⟩, ⟨178, true, (15589/100000)⟩, ⟨146, true, (723/4000)⟩, ⟨157, true, (115867/1000000)⟩, ⟨47, true, (99581/500000)⟩, ⟨257, true, (33247/200000)⟩, ⟨269, true, (40883/250000)⟩, ⟨136, true, (151261/1000000)⟩, ⟨578, true, (278737/1000000)⟩, ⟨268, true, (112519/1000000)⟩, ⟨137, true, (177499/1000000)⟩, ⟨127, true, (180657/1000000)⟩, ⟨359, true, (33183/250000)⟩, ⟨259, true, (148731/1000000)⟩, ⟨59, true, (10851/100000)⟩, ⟨789, true, (205079/1000000)⟩, ⟨489, true, (108993/1000000)⟩, ⟨79, true, (63459/500000)⟩, ⟨37, true, (57119/250000)⟩, ⟨27, true, (13087/62500)⟩, ⟨16, true, (867/5000)⟩, ⟨589, true, (27769/250000)⟩, ⟨239, true, (70487/500000)⟩, ⟨235, true, (138467/1000000)⟩, ⟨28, true, (77641/500000)⟩, ⟨378, true, (337133/1000000)⟩, ⟨347, true, (20317/62500)⟩, ⟨245, true, (91987/250000)⟩, ⟨56, true, (48473/125000)⟩, ⟨479, false, (16723/50000)⟩, ⟨678, true, (26901/250000)⟩, ⟨78, true, (183709/500000)⟩, ⟨67, true, (2442/15625)⟩, ⟨267, true, (63357/500000)⟩, ⟨469, true, (96069/500000)⟩, ⟨467, true, (131239/1000000)⟩, ⟨169, false, (509441/1000000)⟩, ⟨368, true, (16087/125000)⟩, ⟨179, true, (133143/1000000)⟩, ⟨457, true, (200419/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (15066923671/27500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 46, 49, 56, 59, 65, 66, 68, 69, 70, 71, 72, 74, 75, 77, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [86, 61, 12], ⟨69, false, (589899/1000000)⟩⟩, ⟨.polynomial 118, [44, 30, 28], ⟨89, true, (139883/200000)⟩⟩, ⟨.polynomial 119, [85, 20, 48], ⟨249, true, (44867/100000)⟩⟩, ⟨.polynomial 95, [55, 84, 44], ⟨249, false, (41923/50000)⟩⟩, ⟨.polynomial 48, [27, 85, 54], ⟨129, true, (1017/2500)⟩⟩, ⟨.polynomial 96, [50, 26, 47], ⟨278, true, (346837/1000000)⟩⟩, ⟨.polynomial 120, [27, 24, 18], ⟨289, true, (469647/1000000)⟩⟩, ⟨.polynomial 121, [56, 84, 19], ⟨389, true, (103823/250000)⟩⟩]
def state35 : List Endpoint := [⟨389, true, (103823/250000)⟩, ⟨289, true, (469647/1000000)⟩, ⟨278, true, (346837/1000000)⟩, ⟨129, true, (1017/2500)⟩, ⟨249, false, (41923/50000)⟩, ⟨249, true, (44867/100000)⟩, ⟨89, true, (139883/200000)⟩, ⟨69, false, (589899/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 50, [59, 82, 23], ⟨145, true, (204643/500000)⟩⟩, ⟨.polynomial 122, [24, 29, 22], ⟨158, true, (275247/500000)⟩⟩, ⟨.polynomial 52, [23, 60, 37], ⟨189, true, (15441/31250)⟩⟩, ⟨.polynomial 53, [20, 10], ⟨26, true, (90877/500000)⟩⟩, ⟨.polynomial 54, [12, 78], ⟨269, true, (21183/125000)⟩⟩, ⟨.polynomial 55, [50, 16], ⟨38, true, (42697/250000)⟩⟩, ⟨.polynomial 98, [9, 62], ⟨126, true, (102109/500000)⟩⟩, ⟨.polynomial 57, [6], ⟨134, false, (295357/500000)⟩⟩]
def state36 : List Endpoint := [⟨134, false, (295357/500000)⟩, ⟨126, true, (102109/500000)⟩, ⟨38, true, (42697/250000)⟩, ⟨269, true, (21183/125000)⟩, ⟨26, true, (90877/500000)⟩, ⟨189, true, (15441/31250)⟩, ⟨158, true, (275247/500000)⟩, ⟨145, true, (204643/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [85, 99, 107, 4, 42, 41, 91], ⟨569, true, (51301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [86, 100, 108, 5, 105, 40, 91], ⟨167, true, (52407/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [84, 99, 47, 49, 110, 77], ⟨127, false, (170319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [85, 100, 48, 50, 86, 77], ⟨278, false, (63013/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [86, 101, 49, 51, 28, 55, 44], ⟨357, true, (19251/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [87, 102, 50, 52, 28, 55], ⟨379, true, (105057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [88, 103, 51, 53, 28, 61, 97], ⟨457, true, (218189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [89, 104, 52, 54, 28, 20], ⟨479, true, (90307/500000)⟩⟩]
def state37 : List Endpoint := [⟨479, true, (90307/500000)⟩, ⟨457, true, (218189/1000000)⟩, ⟨379, true, (105057/1000000)⟩, ⟨357, true, (19251/100000)⟩, ⟨278, false, (63013/100000)⟩, ⟨127, false, (170319/500000)⟩, ⟨167, true, (52407/500000)⟩, ⟨569, true, (51301/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [90, 105, 53, 55, 64, 106, 7], ⟨567, true, (144123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [91, 106, 54, 56, 23, 18], ⟨789, true, (216567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [30, 1, 70, 115, 116, 102, 99], ⟨478, true, (34779/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [89, 47, 70, 116, 38, 63], ⟨27, true, (5323/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,9, true⟩, [90, 48, 71, 117, 92, 52, 20], ⟨379, false, (29873/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [91, 49, 72, 118, 116, 101, 18], ⟨179, true, (135559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [33, 72, 116, 74, 39, 111, 88], ⟨269, false, (209749/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [34, 73, 117, 75, 37, 8, 107], ⟨456, true, (6289/31250)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (6289/31250)⟩, ⟨269, false, (209749/500000)⟩, ⟨179, true, (135559/1000000)⟩, ⟨379, false, (29873/100000)⟩, ⟨27, true, (5323/25000)⟩, ⟨478, true, (34779/250000)⟩, ⟨789, true, (216567/1000000)⟩, ⟨567, true, (144123/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [35, 74, 118, 76, 37, 8, 60], ⟨469, true, (103361/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [36, 75, 119, 77, 35, 53], ⟨568, true, (6529/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [95, 46, 34, 120, 127, 118, 68], ⟨236, true, (9809/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [96, 9, 64, 78, 128, 119, 69], ⟨237, true, (11311/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [88, 83, 81, 119, 120, 114, 73], ⟨368, true, (13103/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [33, 4, 24, 120, 96, 91], ⟨169, false, (508713/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [98, 4, 59, 120, 119, 109, 12], ⟨679, true, (106691/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [98, 9, 120, 62, 4, 58, 116], ⟨367, true, (25903/250000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (25903/250000)⟩, ⟨679, true, (106691/1000000)⟩, ⟨169, false, (508713/1000000)⟩, ⟨368, true, (13103/100000)⟩, ⟨237, true, (11311/100000)⟩, ⟨236, true, (9809/100000)⟩, ⟨568, true, (6529/31250)⟩, ⟨469, true, (103361/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (25903/250000)⟩, ⟨679, true, (106691/1000000)⟩, ⟨169, false, (508713/1000000)⟩, ⟨368, true, (13103/100000)⟩, ⟨237, true, (11311/100000)⟩, ⟨236, true, (9809/100000)⟩, ⟨568, true, (6529/31250)⟩, ⟨469, true, (103361/500000)⟩, ⟨456, true, (6289/31250)⟩, ⟨269, false, (209749/500000)⟩, ⟨179, true, (135559/1000000)⟩, ⟨379, false, (29873/100000)⟩, ⟨27, true, (5323/25000)⟩, ⟨478, true, (34779/250000)⟩, ⟨789, true, (216567/1000000)⟩, ⟨567, true, (144123/1000000)⟩, ⟨479, true, (90307/500000)⟩, ⟨457, true, (218189/1000000)⟩, ⟨379, true, (105057/1000000)⟩, ⟨357, true, (19251/100000)⟩, ⟨278, false, (63013/100000)⟩, ⟨127, false, (170319/500000)⟩, ⟨167, true, (52407/500000)⟩, ⟨134, false, (295357/500000)⟩, ⟨126, true, (102109/500000)⟩, ⟨38, true, (42697/250000)⟩, ⟨269, true, (21183/125000)⟩, ⟨26, true, (90877/500000)⟩, ⟨158, true, (275247/500000)⟩, ⟨278, true, (346837/1000000)⟩, ⟨18, true, (1797/5000)⟩, ⟨58, true, (147831/200000)⟩, ⟨27, false, (22229/62500)⟩, ⟨689, true, (48399/250000)⟩, ⟨178, true, (15589/100000)⟩, ⟨146, true, (723/4000)⟩, ⟨157, true, (115867/1000000)⟩, ⟨47, true, (99581/500000)⟩, ⟨257, true, (33247/200000)⟩, ⟨136, true, (151261/1000000)⟩, ⟨578, true, (278737/1000000)⟩, ⟨268, true, (112519/1000000)⟩, ⟨137, true, (177499/1000000)⟩, ⟨127, true, (180657/1000000)⟩, ⟨259, true, (148731/1000000)⟩, ⟨59, true, (10851/100000)⟩, ⟨79, true, (63459/500000)⟩, ⟨37, true, (57119/250000)⟩, ⟨16, true, (867/5000)⟩, ⟨589, true, (27769/250000)⟩, ⟨347, true, (20317/62500)⟩, ⟨56, true, (48473/125000)⟩, ⟨678, true, (26901/250000)⟩, ⟨267, true, (63357/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 34, 41, 42, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 66, 69, 70, 72, 73, 78, 80, 82, 85, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 5,9, false⟩, [20, 52, 41, 53, 44, 69, 49], ⟨569, true, (106151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [24, 36, 40, 78, 24], ⟨136, false, (79241/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [61, 70, 5, 41, 52, 74, 15], ⟨467, true, (33597/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [61, 36, 78, 6, 7, 32, 82], ⟨267, true, (26571/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 40, 76, 21, 93, 55, 52], ⟨67, true, (171703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [62, 41, 77, 22, 93, 36, 35], ⟨78, true, (384627/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [63, 42, 78, 23, 77, 12, 74], ⟨678, true, (55937/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [63, 17, 23, 79, 63], ⟨479, false, (83011/250000)⟩⟩]
def state40 : List Endpoint := [⟨479, false, (83011/250000)⟩, ⟨678, true, (55937/500000)⟩, ⟨78, true, (384627/1000000)⟩, ⟨67, true, (171703/1000000)⟩, ⟨267, true, (26571/200000)⟩, ⟨467, true, (33597/250000)⟩, ⟨136, false, (79241/250000)⟩, ⟨569, true, (106151/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [35, 97, 89], ⟨24, true, (183877/500000)⟩⟩, ⟨.polynomial 60, [21, 96, 47], ⟨25, true, (94431/200000)⟩⟩, ⟨.polynomial 62, [57, 97, 29], ⟨35, true, (256993/500000)⟩⟩, ⟨.polynomial 101, [58, 57, 29], ⟨39, true, (460451/1000000)⟩⟩, ⟨.polynomial 63, [49, 99, 29], ⟨45, true, (510351/1000000)⟩⟩, ⟨.polynomial 64, [50, 59, 29], ⟨49, true, (253347/500000)⟩⟩, ⟨.polynomial 65, [101, 9, 29], ⟨56, true, (204413/500000)⟩⟩, ⟨.polynomial 66, [77, 0, 99], ⟨568, false, (374669/1000000)⟩⟩]
def state41 : List Endpoint := [⟨568, false, (374669/1000000)⟩, ⟨56, true, (204413/500000)⟩, ⟨49, true, (253347/500000)⟩, ⟨45, true, (510351/1000000)⟩, ⟨39, true, (460451/1000000)⟩, ⟨35, true, (256993/500000)⟩, ⟨25, true, (94431/200000)⟩, ⟨24, true, (183877/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 102, [103, 10, 56], ⟨58, true, (189091/250000)⟩⟩, ⟨.polynomial 102, [79, 104, 11], ⟨578, false, (99717/250000)⟩⟩, ⟨.polynomial 68, [13, 64, 19], ⟨69, true, (6333/15625)⟩⟩, ⟨.polynomial 123, [80, 103, 0], ⟨689, false, (378183/1000000)⟩⟩, ⟨.polynomial 124, [14, 66, 34], ⟨89, true, (45507/62500)⟩⟩, ⟨.polynomial 69, [102, 101, 29], ⟨245, true, (24203/62500)⟩⟩, ⟨.polynomial 103, [103, 46, 57], ⟨124, true, (29873/62500)⟩⟩, ⟨.polynomial 70, [104, 19, 20], ⟨247, true, (360243/1000000)⟩⟩]
def state42 : List Endpoint := [⟨247, true, (360243/1000000)⟩, ⟨124, true, (29873/62500)⟩, ⟨245, true, (24203/62500)⟩, ⟨89, true, (45507/62500)⟩, ⟨689, false, (378183/1000000)⟩, ⟨69, true, (6333/15625)⟩, ⟨578, false, (99717/250000)⟩, ⟨58, true, (189091/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 71, [105, 50, 31], ⟨249, true, (234593/500000)⟩⟩, ⟨.polynomial 73, [49, 66, 93], ⟨128, true, (409737/1000000)⟩⟩, ⟨.polynomial 74, [69, 105, 36], ⟨129, true, (6394/15625)⟩⟩, ⟨.polynomial 75, [23, 68, 20], ⟨278, true, (5582/15625)⟩⟩, ⟨.polynomial 104, [69, 54, 61], ⟨289, true, (475579/1000000)⟩⟩, ⟨.polynomial 76, [106, 29, 26], ⟨347, true, (331/1000)⟩⟩, ⟨.polynomial 77, [107, 105, 37], ⟨349, true, (196361/500000)⟩⟩, ⟨.polynomial 125, [70, 34, 99], ⟨138, true, (375291/1000000)⟩⟩]
def state43 : List Endpoint := [⟨138, true, (375291/1000000)⟩, ⟨349, true, (196361/500000)⟩, ⟨347, true, (331/1000)⟩, ⟨289, true, (475579/1000000)⟩, ⟨278, true, (5582/15625)⟩, ⟨129, true, (6394/15625)⟩, ⟨128, true, (409737/1000000)⟩, ⟨249, true, (234593/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 105, [74, 50, 42], ⟨139, true, (83623/200000)⟩⟩, ⟨.polynomial 78, [33, 36, 26], ⟨378, true, (86629/250000)⟩⟩, ⟨.polynomial 79, [51, 106, 70], ⟨145, true, (26691/62500)⟩⟩, ⟨.polynomial 0, [107, 51, 45], ⟨149, true, (409173/1000000)⟩⟩, ⟨.polynomial 80, [72, 51, 58], ⟨156, true, (91201/250000)⟩⟩, ⟨.polynomial 82, [71, 47, 51], ⟨189, true, (31751/62500)⟩⟩, ⟨.polynomial 106, [129, 21, 28, 63, 102], ⟨28, true, (86127/500000)⟩⟩, ⟨.polynomial 4, [22, 124, 84, 69, 100], ⟨15, true, (124747/1000000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (124747/1000000)⟩, ⟨28, true, (86127/500000)⟩, ⟨189, true, (31751/62500)⟩, ⟨156, true, (91201/250000)⟩, ⟨149, true, (409173/1000000)⟩, ⟨145, true, (26691/62500)⟩, ⟨378, true, (86629/250000)⟩, ⟨139, true, (83623/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨15, true, (124747/1000000)⟩, ⟨28, true, (86127/500000)⟩, ⟨189, true, (31751/62500)⟩, ⟨156, true, (91201/250000)⟩, ⟨149, true, (409173/1000000)⟩, ⟨145, true, (26691/62500)⟩, ⟨378, true, (86629/250000)⟩, ⟨139, true, (83623/200000)⟩, ⟨138, true, (375291/1000000)⟩, ⟨349, true, (196361/500000)⟩, ⟨347, true, (331/1000)⟩, ⟨289, true, (475579/1000000)⟩, ⟨278, true, (5582/15625)⟩, ⟨129, true, (6394/15625)⟩, ⟨128, true, (409737/1000000)⟩, ⟨249, true, (234593/500000)⟩, ⟨247, true, (360243/1000000)⟩, ⟨124, true, (29873/62500)⟩, ⟨245, true, (24203/62500)⟩, ⟨89, true, (45507/62500)⟩, ⟨689, false, (378183/1000000)⟩, ⟨69, true, (6333/15625)⟩, ⟨578, false, (99717/250000)⟩, ⟨58, true, (189091/250000)⟩, ⟨568, false, (374669/1000000)⟩, ⟨56, true, (204413/500000)⟩, ⟨49, true, (253347/500000)⟩, ⟨45, true, (510351/1000000)⟩, ⟨39, true, (460451/1000000)⟩, ⟨35, true, (256993/500000)⟩, ⟨25, true, (94431/200000)⟩, ⟨24, true, (183877/500000)⟩, ⟨479, false, (83011/250000)⟩, ⟨678, true, (55937/500000)⟩, ⟨78, true, (384627/1000000)⟩, ⟨467, true, (33597/250000)⟩, ⟨136, false, (79241/250000)⟩, ⟨569, true, (106151/1000000)⟩, ⟨367, true, (25903/250000)⟩, ⟨169, false, (508713/1000000)⟩, ⟨368, true, (13103/100000)⟩, ⟨237, true, (11311/100000)⟩, ⟨236, true, (9809/100000)⟩, ⟨469, true, (103361/500000)⟩, ⟨269, false, (209749/500000)⟩, ⟨179, true, (135559/1000000)⟩, ⟨379, false, (29873/100000)⟩, ⟨478, true, (34779/250000)⟩, ⟨567, true, (144123/1000000)⟩, ⟨457, true, (218189/1000000)⟩, ⟨357, true, (19251/100000)⟩, ⟨278, false, (63013/100000)⟩, ⟨127, false, (170319/500000)⟩, ⟨134, false, (295357/500000)⟩, ⟨126, true, (102109/500000)⟩, ⟨269, true, (21183/125000)⟩, ⟨158, true, (275247/500000)⟩, ⟨18, true, (1797/5000)⟩, ⟨27, false, (22229/62500)⟩, ⟨146, true, (723/4000)⟩, ⟨257, true, (33247/200000)⟩, ⟨59, true, (10851/100000)⟩, ⟨79, true, (63459/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 47, 49, 50, 51, 53, 55, 57, 59, 60, 61, 63, 64, 66, 68, 70, 72, 75, 78, 85, 86, 94, 95, 96, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 126, [89, 81, 42, 7, 36], ⟨239, true, (156679/1000000)⟩⟩, ⟨.polynomial 10, [24, 80, 62, 81, 71], ⟨589, true, (116569/1000000)⟩⟩, ⟨.polynomial 84, [27, 76, 92, 5, 26], ⟨16, true, (192029/1000000)⟩⟩, ⟨.polynomial 107, [96, 15, 37, 63, 25], ⟨27, true, (48719/200000)⟩⟩, ⟨.polynomial 85, [38, 89, 66, 16, 62], ⟨789, true, (28507/125000)⟩⟩, ⟨.polynomial 108, [98, 11, 39, 55, 27], ⟨37, true, (26643/100000)⟩⟩, ⟨.polynomial 109, [99, 1, 40, 81, 28], ⟨79, true, (142853/1000000)⟩⟩, ⟨.polynomial 127, [101, 63, 64, 87, 76], ⟨148, true, (213363/1000000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (213363/1000000)⟩, ⟨79, true, (142853/1000000)⟩, ⟨37, true, (26643/100000)⟩, ⟨789, true, (28507/125000)⟩, ⟨27, true, (48719/200000)⟩, ⟨16, true, (192029/1000000)⟩, ⟨589, true, (116569/1000000)⟩, ⟨239, true, (156679/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 12, [102, 6, 27, 88, 77], ⟨489, true, (114361/1000000)⟩⟩, ⟨.polynomial 110, [37, 94, 2, 8, 80], ⟨379, true, (113283/1000000)⟩⟩, ⟨.polynomial 128, [36, 95, 3, 25, 81], ⟨479, true, (49579/250000)⟩⟩, ⟨.polynomial 129, [32, 96, 4, 66, 82], ⟨679, true, (107547/1000000)⟩⟩, ⟨.polynomial 111, [5, 23, 31, 97, 83], ⟨789, true, (117839/500000)⟩⟩, ⟨.polynomial 15, [104, 11, 32, 89, 77], ⟨59, true, (14231/125000)⟩⟩, ⟨.polynomial 16, [29, 89, 99, 93, 46], ⟨259, true, (78729/500000)⟩⟩, ⟨.polynomial 17, [32, 108, 93, 45, 31, 15, 85], ⟨127, true, (193189/1000000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (193189/1000000)⟩, ⟨259, true, (78729/500000)⟩, ⟨59, true, (14231/125000)⟩, ⟨789, true, (117839/500000)⟩, ⟨679, true, (107547/1000000)⟩, ⟨479, true, (49579/250000)⟩, ⟨379, true, (113283/1000000)⟩, ⟨489, true, (114361/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 20, [100, 109, 94, 45, 26, 16, 86], ⟨137, true, (18691/100000)⟩⟩, ⟨.polynomial 130, [9, 59, 25, 104, 99, 71, 70], ⟨268, true, (25333/200000)⟩⟩, ⟨.polynomial 23, [111, 29, 52, 3, 41, 103, 89], ⟨578, true, (304271/1000000)⟩⟩, ⟨.polynomial 23, [112, 30, 53, 4, 42, 104, 41], ⟨29, true, (17563/40000)⟩⟩, ⟨.polynomial 24, [21, 101, 39, 62, 0, 60, 87], ⟨36, true, (827/5000)⟩⟩, ⟨.polynomial 89, [35, 102, 23, 63, 34, 61, 88], ⟨136, true, (80751/500000)⟩⟩, ⟨.polynomial 131, [64, 100, 60, 39, 63, 81, 75], ⟨267, true, (133889/1000000)⟩⟩, ⟨.polynomial 112, [65, 27, 104, 40, 22, 82, 76], ⟨269, true, (38227/200000)⟩⟩]
def state47 : List Endpoint := [⟨269, true, (38227/200000)⟩, ⟨267, true, (133889/1000000)⟩, ⟨136, true, (80751/500000)⟩, ⟨36, true, (827/5000)⟩, ⟨29, true, (17563/40000)⟩, ⟨578, true, (304271/1000000)⟩, ⟨268, true, (25333/200000)⟩, ⟨137, true, (18691/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨269, true, (38227/200000)⟩, ⟨267, true, (133889/1000000)⟩, ⟨136, true, (80751/500000)⟩, ⟨36, true, (827/5000)⟩, ⟨578, true, (304271/1000000)⟩, ⟨268, true, (25333/200000)⟩, ⟨137, true, (18691/100000)⟩, ⟨127, true, (193189/1000000)⟩, ⟨259, true, (78729/500000)⟩, ⟨59, true, (14231/125000)⟩, ⟨789, true, (117839/500000)⟩, ⟨679, true, (107547/1000000)⟩, ⟨479, true, (49579/250000)⟩, ⟨379, true, (113283/1000000)⟩, ⟨489, true, (114361/1000000)⟩, ⟨79, true, (142853/1000000)⟩, ⟨37, true, (26643/100000)⟩, ⟨27, true, (48719/200000)⟩, ⟨16, true, (192029/1000000)⟩, ⟨589, true, (116569/1000000)⟩, ⟨239, true, (156679/1000000)⟩, ⟨28, true, (86127/500000)⟩, ⟨189, true, (31751/62500)⟩, ⟨156, true, (91201/250000)⟩, ⟨149, true, (409173/1000000)⟩, ⟨145, true, (26691/62500)⟩, ⟨378, true, (86629/250000)⟩, ⟨139, true, (83623/200000)⟩, ⟨349, true, (196361/500000)⟩, ⟨124, true, (29873/62500)⟩, ⟨245, true, (24203/62500)⟩, ⟨89, true, (45507/62500)⟩, ⟨689, false, (378183/1000000)⟩, ⟨69, true, (6333/15625)⟩, ⟨578, false, (99717/250000)⟩, ⟨58, true, (189091/250000)⟩, ⟨45, true, (510351/1000000)⟩, ⟨25, true, (94431/200000)⟩, ⟨24, true, (183877/500000)⟩, ⟨678, true, (55937/500000)⟩, ⟨78, true, (384627/1000000)⟩, ⟨467, true, (33597/250000)⟩, ⟨569, true, (106151/1000000)⟩, ⟨169, false, (508713/1000000)⟩, ⟨368, true, (13103/100000)⟩, ⟨236, true, (9809/100000)⟩, ⟨469, true, (103361/500000)⟩, ⟨269, false, (209749/500000)⟩, ⟨179, true, (135559/1000000)⟩, ⟨379, false, (29873/100000)⟩, ⟨478, true, (34779/250000)⟩, ⟨567, true, (144123/1000000)⟩, ⟨457, true, (218189/1000000)⟩, ⟨278, false, (63013/100000)⟩, ⟨127, false, (170319/500000)⟩, ⟨134, false, (295357/500000)⟩, ⟨18, true, (1797/5000)⟩, ⟨27, false, (22229/62500)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 41, 42, 43, 44, 45, 46, 47, 51, 54, 55, 57, 58, 59, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 81, 82, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 29, [69, 29, 78, 25, 8, 72, 60], ⟨257, true, (88129/500000)⟩⟩, ⟨.polynomial 30, [57, 13, 32, 73, 84, 51, 60], ⟨47, true, (27523/125000)⟩⟩, ⟨.polynomial 91, [58, 71, 24, 87, 85, 6, 64], ⟨157, true, (124321/1000000)⟩⟩, ⟨.polynomial 113, [39, 71, 77, 21, 89, 26, 66], ⟨146, true, (190647/1000000)⟩⟩, ⟨.polynomial 31, [78, 88, 39, 76, 90, 1, 68], ⟨178, true, (41187/250000)⟩⟩, ⟨.polynomial 32, [16, 61, 20, 73, 38, 0, 64], ⟨67, true, (86023/500000)⟩⟩, ⟨.polynomial 93, [43, 45, 5, 88, 91, 11, 63], ⟨568, true, (9109/40000)⟩⟩, ⟨.polynomial 132, [55, 89, 22, 75, 90, 46, 39], ⟨17, true, (11997/125000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (11997/125000)⟩, ⟨568, true, (9109/40000)⟩, ⟨67, true, (86023/500000)⟩, ⟨178, true, (41187/250000)⟩, ⟨146, true, (190647/1000000)⟩, ⟨157, true, (124321/1000000)⟩, ⟨47, true, (27523/125000)⟩, ⟨257, true, (88129/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 114, [32, 52, 35, 79, 36, 76, 63], ⟨689, true, (13651/62500)⟩⟩, ⟨.polynomial 133, [98, 0, 90, 42, 30, 84, 56], ⟨38, true, (11029/62500)⟩⟩, ⟨.polynomial 134, [99, 20, 91, 25, 0, 88, 59], ⟨28, true, (172779/1000000)⟩⟩, ⟨.polynomial 135, [49, 80, 41, 26, 47, 89, 77], ⟨479, true, (99263/500000)⟩⟩, ⟨.polynomial 35, [77, 27, 90], ⟨27, false, (339729/1000000)⟩⟩, ⟨.polynomial 35, [30, 78, 91], ⟨79, false, (238987/1000000)⟩⟩, ⟨.polynomial 35, [31, 29, 92], ⟨29, true, (59931/125000)⟩⟩, ⟨.polynomial 37, [31, 30, 28], ⟨39, true, (261283/500000)⟩⟩]
def state49 : List Endpoint := [⟨39, true, (261283/500000)⟩, ⟨29, true, (59931/125000)⟩, ⟨79, false, (238987/1000000)⟩, ⟨27, false, (339729/1000000)⟩, ⟨479, true, (99263/500000)⟩, ⟨28, true, (172779/1000000)⟩, ⟨38, true, (11029/62500)⟩, ⟨689, true, (13651/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [14, 101, 68], ⟨45, true, (531373/1000000)⟩⟩, ⟨.polynomial 39, [15, 32, 5], ⟨49, true, (561563/1000000)⟩⟩, ⟨.polynomial 40, [103, 12, 69], ⟨56, true, (409169/1000000)⟩⟩, ⟨.polynomial 117, [82, 101, 12], ⟨56, false, (55577/100000)⟩⟩, ⟨.polynomial 41, [105, 60, 24], ⟨58, true, (390949/500000)⟩⟩, ⟨.polynomial 42, [39, 103, 89], ⟨18, true, (378029/1000000)⟩⟩, ⟨.polynomial 44, [16, 37, 33], ⟨69, true, (211223/500000)⟩⟩, ⟨.polynomial 45, [105, 85, 14], ⟨69, false, (565079/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, false, (565079/1000000)⟩, ⟨69, true, (211223/500000)⟩, ⟨18, true, (378029/1000000)⟩, ⟨58, true, (390949/500000)⟩, ⟨56, false, (55577/100000)⟩, ⟨56, true, (409169/1000000)⟩, ⟨49, true, (561563/1000000)⟩, ⟨45, true, (531373/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨69, false, (565079/1000000)⟩, ⟨69, true, (211223/500000)⟩, ⟨18, true, (378029/1000000)⟩, ⟨58, true, (390949/500000)⟩, ⟨56, false, (55577/100000)⟩, ⟨56, true, (409169/1000000)⟩, ⟨49, true, (561563/1000000)⟩, ⟨45, true, (531373/1000000)⟩, ⟨39, true, (261283/500000)⟩, ⟨29, true, (59931/125000)⟩, ⟨79, false, (238987/1000000)⟩, ⟨27, false, (339729/1000000)⟩, ⟨28, true, (172779/1000000)⟩, ⟨689, true, (13651/62500)⟩, ⟨17, true, (11997/125000)⟩, ⟨568, true, (9109/40000)⟩, ⟨67, true, (86023/500000)⟩, ⟨178, true, (41187/250000)⟩, ⟨146, true, (190647/1000000)⟩, ⟨157, true, (124321/1000000)⟩, ⟨47, true, (27523/125000)⟩, ⟨257, true, (88129/500000)⟩, ⟨269, true, (38227/200000)⟩, ⟨267, true, (133889/1000000)⟩, ⟨136, true, (80751/500000)⟩, ⟨36, true, (827/5000)⟩, ⟨268, true, (25333/200000)⟩, ⟨137, true, (18691/100000)⟩, ⟨127, true, (193189/1000000)⟩, ⟨59, true, (14231/125000)⟩, ⟨789, true, (117839/500000)⟩, ⟨489, true, (114361/1000000)⟩, ⟨79, true, (142853/1000000)⟩, ⟨27, true, (48719/200000)⟩, ⟨589, true, (116569/1000000)⟩, ⟨239, true, (156679/1000000)⟩, ⟨378, true, (86629/250000)⟩, ⟨245, true, (24203/62500)⟩, ⟨578, false, (99717/250000)⟩, ⟨678, true, (55937/500000)⟩, ⟨78, true, (384627/1000000)⟩, ⟨467, true, (33597/250000)⟩, ⟨569, true, (106151/1000000)⟩, ⟨169, false, (508713/1000000)⟩, ⟨236, true, (9809/100000)⟩, ⟨469, true, (103361/500000)⟩, ⟨179, true, (135559/1000000)⟩, ⟨457, true, (218189/1000000)⟩, ⟨278, false, (63013/100000)⟩, ⟨127, false, (170319/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨389, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 38, 39, 41, 43, 44, 50, 54, 58, 63, 64, 65, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 118, [40, 32, 30], ⟨89, true, (381579/500000)⟩⟩, ⟨.polynomial 136, [70, 24, 42], ⟨247, true, (361277/1000000)⟩⟩, ⟨.polynomial 119, [71, 24, 47], ⟨249, true, (490857/1000000)⟩⟩, ⟨.polynomial 46, [71, 29, 18], ⟨258, true, (44739/100000)⟩⟩, ⟨.polynomial 137, [53, 52, 21], ⟨128, false, (40301/50000)⟩⟩, ⟨.polynomial 48, [33, 72, 51], ⟨129, true, (105437/250000)⟩⟩, ⟨.polynomial 96, [29, 32, 45], ⟨278, true, (93107/250000)⟩⟩, ⟨.polynomial 120, [33, 29, 20], ⟨289, true, (67027/125000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (67027/125000)⟩, ⟨278, true, (93107/250000)⟩, ⟨129, true, (105437/250000)⟩, ⟨128, false, (40301/50000)⟩, ⟨258, true, (44739/100000)⟩, ⟨249, true, (490857/1000000)⟩, ⟨247, true, (361277/1000000)⟩, ⟨89, true, (381579/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 138, [74, 32, 26], ⟨134, true, (445149/1000000)⟩⟩, ⟨.polynomial 50, [56, 70, 28], ⟨145, true, (43551/100000)⟩⟩, ⟨.polynomial 52, [27, 56, 40], ⟨189, true, (107197/200000)⟩⟩, ⟨.polynomial 53, [20, 11], ⟨26, true, (214613/1000000)⟩⟩, ⟨.polynomial 98, [6, 55], ⟨126, true, (106011/500000)⟩⟩, ⟨.polynomial 57, [3], ⟨134, false, (56449/100000)⟩⟩, ⟨.polynomial 57, [5], ⟨145, false, (554851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [71, 84, 90, 3, 29, 43, 76], ⟨167, true, (13363/125000)⟩⟩]
def state52 : List Endpoint := [⟨167, true, (13363/125000)⟩, ⟨145, false, (554851/1000000)⟩, ⟨134, false, (56449/100000)⟩, ⟨126, true, (106011/500000)⟩, ⟨26, true, (214613/1000000)⟩, ⟨189, true, (107197/200000)⟩, ⟨145, true, (43551/100000)⟩, ⟨134, true, (445149/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [71, 83, 48, 49, 28, 68], ⟨78, false, (474457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [72, 84, 49, 50, 42, 61, 81], ⟨367, true, (105961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [73, 85, 50, 51, 26, 53], ⟨379, true, (123319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [74, 86, 51, 52, 26, 56, 81], ⟨457, true, (236859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [75, 87, 52, 53, 26, 17], ⟨479, true, (2657/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [76, 88, 53, 54, 26, 89, 63], ⟨567, true, (2993/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [77, 89, 54, 55, 25, 18, 56], ⟨578, true, (4784/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [78, 90, 55, 56, 24, 45], ⟨679, true, (57847/500000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (57847/500000)⟩, ⟨578, true, (4784/15625)⟩, ⟨567, true, (2993/20000)⟩, ⟨479, true, (2657/12500)⟩, ⟨457, true, (236859/1000000)⟩, ⟨379, true, (123319/1000000)⟩, ⟨367, true, (105961/1000000)⟩, ⟨78, false, (474457/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [79, 91, 56, 57, 23, 16], ⟨789, true, (25639/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [29, 3, 41, 98, 99, 88, 85], ⟨478, true, (143083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 3, 66, 99, 98, 85, 15], ⟨179, true, (70001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [10, 66, 98, 43, 37, 79], ⟨69, false, (544863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [11, 67, 99, 44, 102, 2], ⟨468, true, (11729/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [12, 68, 100, 45, 35, 8, 60], ⟨469, true, (14941/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [13, 69, 101, 46, 103, 68], ⟨567, false, (102353/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [14, 70, 102, 47, 34, 8], ⟨568, true, (244381/1000000)⟩⟩]
def state54 : List Endpoint := [⟨568, true, (244381/1000000)⟩, ⟨567, false, (102353/500000)⟩, ⟨469, true, (14941/62500)⟩, ⟨468, true, (11729/125000)⟩, ⟨69, false, (544863/1000000)⟩, ⟨179, true, (70001/500000)⟩, ⟨478, true, (143083/1000000)⟩, ⟨789, true, (25639/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨568, true, (244381/1000000)⟩, ⟨567, false, (102353/500000)⟩, ⟨469, true, (14941/62500)⟩, ⟨468, true, (11729/125000)⟩, ⟨69, false, (544863/1000000)⟩, ⟨179, true, (70001/500000)⟩, ⟨478, true, (143083/1000000)⟩, ⟨789, true, (25639/100000)⟩, ⟨679, true, (57847/500000)⟩, ⟨578, true, (4784/15625)⟩, ⟨479, true, (2657/12500)⟩, ⟨457, true, (236859/1000000)⟩, ⟨379, true, (123319/1000000)⟩, ⟨367, true, (105961/1000000)⟩, ⟨78, false, (474457/1000000)⟩, ⟨167, true, (13363/125000)⟩, ⟨145, false, (554851/1000000)⟩, ⟨134, false, (56449/100000)⟩, ⟨126, true, (106011/500000)⟩, ⟨26, true, (214613/1000000)⟩, ⟨278, true, (93107/250000)⟩, ⟨128, false, (40301/50000)⟩, ⟨247, true, (361277/1000000)⟩, ⟨89, true, (381579/500000)⟩, ⟨69, true, (211223/500000)⟩, ⟨18, true, (378029/1000000)⟩, ⟨58, true, (390949/500000)⟩, ⟨56, true, (409169/1000000)⟩, ⟨27, false, (339729/1000000)⟩, ⟨67, true, (86023/500000)⟩, ⟨178, true, (41187/250000)⟩, ⟨146, true, (190647/1000000)⟩, ⟨157, true, (124321/1000000)⟩, ⟨47, true, (27523/125000)⟩, ⟨257, true, (88129/500000)⟩, ⟨269, true, (38227/200000)⟩, ⟨267, true, (133889/1000000)⟩, ⟨136, true, (80751/500000)⟩, ⟨268, true, (25333/200000)⟩, ⟨137, true, (18691/100000)⟩, ⟨127, true, (193189/1000000)⟩, ⟨59, true, (14231/125000)⟩, ⟨79, true, (142853/1000000)⟩, ⟨239, true, (156679/1000000)⟩, ⟨378, true, (86629/250000)⟩, ⟨678, true, (55937/500000)⟩, ⟨78, true, (384627/1000000)⟩, ⟨467, true, (33597/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨389, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 27, 30, 31, 33, 34, 35, 37, 43, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 64, 67, 68, 71, 72, 73, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [14, 45, 66, 29, 23, 7], ⟨689, true, (230203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [51, 0, 25, 67, 26, 68], ⟨16, true, (192067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 1, 26, 68, 74, 67, 45], ⟨236, true, (24939/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 10, 45, 49, 75, 68, 46], ⟨237, true, (120943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 51, 40, 68, 69, 65, 48], ⟨368, true, (33123/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [26, 59, 43, 23, 27, 62, 11], ⟨467, true, (17141/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [23, 37, 43, 68, 23], ⟨136, false, (280843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [56, 6, 67, 2, 3, 27, 70], ⟨267, true, (8749/62500)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (8749/62500)⟩, ⟨136, false, (280843/1000000)⟩, ⟨467, true, (17141/125000)⟩, ⟨368, true, (33123/250000)⟩, ⟨237, true, (120943/1000000)⟩, ⟨236, true, (24939/250000)⟩, ⟨16, true, (192067/1000000)⟩, ⟨689, true, (230203/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 40, 65, 19, 78, 35, 6], ⟨67, true, (47071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [25, 41, 66, 20, 78, 35, 34], ⟨78, true, (202783/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [26, 42, 67, 21, 13, 10, 64], ⟨678, true, (118559/1000000)⟩⟩, ⟨.polynomial 63, [44, 79, 22], ⟨45, true, (550043/1000000)⟩⟩, ⟨.polynomial 139, [82, 78, 15], ⟨48, true, (34979/125000)⟩⟩, ⟨.polynomial 64, [46, 55, 23], ⟨49, true, (575597/1000000)⟩⟩, ⟨.polynomial 102, [82, 4, 23], ⟨58, true, (402371/500000)⟩⟩, ⟨.polynomial 102, [66, 83, 5], ⟨578, false, (377929/1000000)⟩⟩]
def state56 : List Endpoint := [⟨578, false, (377929/1000000)⟩, ⟨58, true, (402371/500000)⟩, ⟨49, true, (575597/1000000)⟩, ⟨48, true, (34979/125000)⟩, ⟨45, true, (550043/1000000)⟩, ⟨678, true, (118559/1000000)⟩, ⟨78, true, (202783/500000)⟩, ⟨67, true, (47071/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 67, [14, 82, 70], ⟨18, true, (378067/1000000)⟩⟩, ⟨.polynomial 68, [8, 59, 25], ⟨69, true, (446831/1000000)⟩⟩, ⟨.polynomial 140, [32, 84, 7], ⟨67, false, (131449/500000)⟩⟩, ⟨.polynomial 124, [9, 61, 26], ⟨89, true, (804809/1000000)⟩⟩, ⟨.polynomial 124, [70, 10, 62], ⟨789, false, (82019/250000)⟩⟩, ⟨.polynomial 70, [85, 13, 15], ⟨247, true, (5783/15625)⟩⟩, ⟨.polynomial 71, [86, 57, 24], ⟨249, true, (523191/1000000)⟩⟩, ⟨.polynomial 73, [41, 61, 77], ⟨128, true, (431687/1000000)⟩⟩]
def state57 : List Endpoint := [⟨128, true, (431687/1000000)⟩, ⟨249, true, (523191/1000000)⟩, ⟨247, true, (5783/15625)⟩, ⟨789, false, (82019/250000)⟩, ⟨89, true, (804809/1000000)⟩, ⟨67, false, (131449/500000)⟩, ⟨69, true, (446831/1000000)⟩, ⟨18, true, (378067/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨128, true, (431687/1000000)⟩, ⟨249, true, (523191/1000000)⟩, ⟨247, true, (5783/15625)⟩, ⟨789, false, (82019/250000)⟩, ⟨89, true, (804809/1000000)⟩, ⟨67, false, (131449/500000)⟩, ⟨69, true, (446831/1000000)⟩, ⟨18, true, (378067/1000000)⟩, ⟨578, false, (377929/1000000)⟩, ⟨58, true, (402371/500000)⟩, ⟨49, true, (575597/1000000)⟩, ⟨48, true, (34979/125000)⟩, ⟨45, true, (550043/1000000)⟩, ⟨678, true, (118559/1000000)⟩, ⟨78, true, (202783/500000)⟩, ⟨267, true, (8749/62500)⟩, ⟨136, false, (280843/1000000)⟩, ⟨368, true, (33123/250000)⟩, ⟨236, true, (24939/250000)⟩, ⟨689, true, (230203/1000000)⟩, ⟨567, false, (102353/500000)⟩, ⟨69, false, (544863/1000000)⟩, ⟨179, true, (70001/500000)⟩, ⟨789, true, (25639/100000)⟩, ⟨679, true, (57847/500000)⟩, ⟨379, true, (123319/1000000)⟩, ⟨367, true, (105961/1000000)⟩, ⟨78, false, (474457/1000000)⟩, ⟨167, true, (13363/125000)⟩, ⟨145, false, (554851/1000000)⟩, ⟨134, false, (56449/100000)⟩, ⟨26, true, (214613/1000000)⟩, ⟨27, false, (339729/1000000)⟩, ⟨178, true, (41187/250000)⟩, ⟨257, true, (88129/500000)⟩, ⟨269, true, (38227/200000)⟩, ⟨268, true, (25333/200000)⟩, ⟨137, true, (18691/100000)⟩, ⟨127, true, (193189/1000000)⟩, ⟨59, true, (14231/125000)⟩, ⟨79, true, (142853/1000000)⟩, ⟨239, true, (156679/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 28, 29, 31, 32, 36, 37, 38, 39, 40, 41, 43, 52, 54, 58, 59, 62, 63, 64, 65, 66, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 89, 90, 91, 92, 95, 96] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 74, [38, 53, 22], ⟨129, true, (426191/1000000)⟩⟩, ⟨.polynomial 75, [16, 37, 14], ⟨278, true, (48151/125000)⟩⟩, ⟨.polynomial 104, [38, 37, 21], ⟨289, true, (548003/1000000)⟩⟩, ⟨.polynomial 105, [40, 28, 25], ⟨139, true, (450231/1000000)⟩⟩, ⟨.polynomial 78, [30, 21, 17], ⟨378, true, (89253/250000)⟩⟩, ⟨.polynomial 141, [22, 57, 24], ⟨389, true, (91139/200000)⟩⟩, ⟨.polynomial 81, [34, 28, 30], ⟨169, true, (1813/5000)⟩⟩, ⟨.polynomial 82, [40, 29, 30], ⟨189, true, (28057/50000)⟩⟩]
def state58 : List Endpoint := [⟨189, true, (28057/50000)⟩, ⟨169, true, (1813/5000)⟩, ⟨389, true, (91139/200000)⟩, ⟨378, true, (89253/250000)⟩, ⟨139, true, (450231/1000000)⟩, ⟨289, true, (548003/1000000)⟩, ⟨278, true, (48151/125000)⟩, ⟨129, true, (426191/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 4, [17, 64, 47, 15, 50], ⟨15, true, (134493/1000000)⟩⟩, ⟨.polynomial 142, [16, 15, 65, 64, 51], ⟨16, true, (202603/1000000)⟩⟩, ⟨.polynomial 143, [17, 50, 66, 24, 52], ⟨17, true, (2093/20000)⟩⟩, ⟨.polynomial 144, [70, 10, 69, 52, 56], ⟨123, true, (94177/1000000)⟩⟩, ⟨.polynomial 126, [0, 64, 30, 8, 28], ⟨239, true, (191109/1000000)⟩⟩, ⟨.polynomial 145, [25, 61, 4, 63, 42], ⟨59, true, (7171/62500)⟩⟩, ⟨.polynomial 10, [23, 64, 0, 65, 58], ⟨589, true, (123929/1000000)⟩⟩, ⟨.polynomial 146, [46, 8, 5, 50, 36], ⟨126, true, (106947/500000)⟩⟩]
def state59 : List Endpoint := [⟨126, true, (106947/500000)⟩, ⟨589, true, (123929/1000000)⟩, ⟨59, true, (7171/62500)⟩, ⟨239, true, (191109/1000000)⟩, ⟨123, true, (94177/1000000)⟩, ⟨17, true, (2093/20000)⟩, ⟨16, true, (202603/1000000)⟩, ⟨15, true, (134493/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 147, [47, 29, 71, 31, 21], ⟨268, true, (146303/1000000)⟩⟩, ⟨.polynomial 148, [35, 10, 1, 69, 33], ⟨269, true, (99813/500000)⟩⟩, ⟨.polynomial 107, [75, 16, 32, 52, 26], ⟨27, true, (141969/500000)⟩⟩, ⟨.polynomial 107, [51, 27, 76, 17, 33], ⟨257, false, (228247/1000000)⟩⟩, ⟨.polynomial 149, [1, 67, 77, 73, 0], ⟨79, true, (9599/62500)⟩⟩, ⟨.polynomial 85, [35, 74, 0, 19, 53], ⟨789, true, (142583/500000)⟩⟩, ⟨.polynomial 85, [54, 25, 36, 75, 20], ⟨79, false, (47857/250000)⟩⟩, ⟨.polynomial 109, [80, 1, 37, 70, 31], ⟨79, true, (169973/1000000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (169973/1000000)⟩, ⟨79, false, (47857/250000)⟩, ⟨789, true, (142583/500000)⟩, ⟨79, true, (9599/62500)⟩, ⟨257, false, (228247/1000000)⟩, ⟨27, true, (141969/500000)⟩, ⟨269, true, (99813/500000)⟩, ⟨268, true, (146303/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨79, true, (169973/1000000)⟩, ⟨79, false, (47857/250000)⟩, ⟨789, true, (142583/500000)⟩, ⟨257, false, (228247/1000000)⟩, ⟨269, true, (99813/500000)⟩, ⟨268, true, (146303/1000000)⟩, ⟨589, true, (123929/1000000)⟩, ⟨239, true, (191109/1000000)⟩, ⟨17, true, (2093/20000)⟩, ⟨15, true, (134493/1000000)⟩, ⟨189, true, (28057/50000)⟩, ⟨389, true, (91139/200000)⟩, ⟨378, true, (89253/250000)⟩, ⟨289, true, (548003/1000000)⟩, ⟨278, true, (48151/125000)⟩, ⟨129, true, (426191/1000000)⟩, ⟨128, true, (431687/1000000)⟩, ⟨249, true, (523191/1000000)⟩, ⟨247, true, (5783/15625)⟩, ⟨789, false, (82019/250000)⟩, ⟨89, true, (804809/1000000)⟩, ⟨67, false, (131449/500000)⟩, ⟨18, true, (378067/1000000)⟩, ⟨578, false, (377929/1000000)⟩, ⟨58, true, (402371/500000)⟩, ⟨49, true, (575597/1000000)⟩, ⟨48, true, (34979/125000)⟩, ⟨678, true, (118559/1000000)⟩, ⟨78, true, (202783/500000)⟩, ⟨236, true, (24939/250000)⟩, ⟨567, false, (102353/500000)⟩, ⟨78, false, (474457/1000000)⟩, ⟨134, false, (56449/100000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 4, 6, 7, 9, 11, 13, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 42, 44, 51, 54, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 109, [46, 2, 28, 38, 1], ⟨578, true, (335573/1000000)⟩⟩, ⟨.polynomial 150, [15, 39, 43, 0, 4], ⟨789, true, (73421/250000)⟩⟩, ⟨.polynomial 150, [5, 21, 44, 1, 40], ⟨278, false, (234807/500000)⟩⟩, ⟨.polynomial 151, [29, 2, 31, 43, 37], ⟨478, true, (18771/125000)⟩⟩, ⟨.polynomial 12, [30, 10, 24, 44, 38], ⟨489, true, (124959/1000000)⟩⟩, ⟨.polynomial 152, [31, 15, 27, 0, 38], ⟨148, true, (4661/20000)⟩⟩, ⟨.polynomial 153, [32, 33, 50, 2, 37], ⟨468, true, (621/6250)⟩⟩, ⟨.polynomial 154, [33, 5, 35, 2, 40], ⟨478, true, (75791/500000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (75791/500000)⟩, ⟨468, true, (621/6250)⟩, ⟨148, true, (4661/20000)⟩, ⟨489, true, (124959/1000000)⟩, ⟨478, true, (18771/125000)⟩, ⟨278, false, (234807/500000)⟩, ⟨789, true, (73421/250000)⟩, ⟨578, true, (335573/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 155, [32, 35, 52, 7, 39], ⟨568, true, (66717/250000)⟩⟩, ⟨.polynomial 156, [52, 36, 14, 21, 6], ⟨368, true, (134701/1000000)⟩⟩, ⟨.polynomial 128, [35, 52, 10, 27, 46], ⟨479, true, (15469/62500)⟩⟩, ⟨.polynomial 157, [56, 53, 11, 26, 47], ⟨179, true, (140883/1000000)⟩⟩, ⟨.polynomial 111, [12, 25, 32, 54, 31], ⟨29, true, (256027/500000)⟩⟩, ⟨.polynomial 111, [49, 32, 33, 55, 13], ⟨289, false, (670621/1000000)⟩⟩, ⟨.polynomial 158, [21, 12, 56, 25, 0], ⟨379, true, (73443/500000)⟩⟩, ⟨.polynomial 159, [57, 21, 28, 53, 34], ⟨259, true, (190473/1000000)⟩⟩]
def state62 : List Endpoint := [⟨259, true, (190473/1000000)⟩, ⟨379, true, (73443/500000)⟩, ⟨289, false, (670621/1000000)⟩, ⟨29, true, (256027/500000)⟩, ⟨179, true, (140883/1000000)⟩, ⟨479, true, (15469/62500)⟩, ⟨368, true, (134701/1000000)⟩, ⟨568, true, (66717/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 160, [1, 22, 27, 54, 35], ⟨359, true, (184661/1000000)⟩⟩, ⟨.polynomial 161, [56, 41, 9, 26, 11, 63, 52], ⟨178, true, (84711/500000)⟩⟩, ⟨.polynomial 162, [0, 5, 32, 63, 34, 18, 51], ⟨127, true, (55891/250000)⟩⟩, ⟨.polynomial 23, [65, 32, 47, 3, 43, 61, 55], ⟨578, true, (352781/1000000)⟩⟩, ⟨.polynomial 23, [66, 33, 48, 4, 44, 62, 43], ⟨29, true, (268641/500000)⟩⟩, ⟨.polynomial 163, [48, 0, 49, 25, 65, 63, 7], ⟨67, true, (228609/1000000)⟩⟩, ⟨.polynomial 164, [49, 39, 14, 26, 15, 64, 8], ⟨467, true, (30279/200000)⟩⟩, ⟨.polynomial 165, [53, 9, 50, 7, 14, 65, 3], ⟨269, false, (127387/500000)⟩⟩]
def state63 : List Endpoint := [⟨269, false, (127387/500000)⟩, ⟨467, true, (30279/200000)⟩, ⟨67, true, (228609/1000000)⟩, ⟨29, true, (268641/500000)⟩, ⟨578, true, (352781/1000000)⟩, ⟨127, true, (55891/250000)⟩, ⟨178, true, (84711/500000)⟩, ⟨359, true, (184661/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨269, false, (127387/500000)⟩, ⟨467, true, (30279/200000)⟩, ⟨67, true, (228609/1000000)⟩, ⟨578, true, (352781/1000000)⟩, ⟨127, true, (55891/250000)⟩, ⟨359, true, (184661/1000000)⟩, ⟨379, true, (73443/500000)⟩, ⟨289, false, (670621/1000000)⟩, ⟨179, true, (140883/1000000)⟩, ⟨479, true, (15469/62500)⟩, ⟨368, true, (134701/1000000)⟩, ⟨468, true, (621/6250)⟩, ⟨239, true, (191109/1000000)⟩, ⟨17, true, (2093/20000)⟩, ⟨189, true, (28057/50000)⟩, ⟨389, true, (91139/200000)⟩, ⟨247, true, (5783/15625)⟩, ⟨67, false, (131449/500000)⟩, ⟨18, true, (378067/1000000)⟩, ⟨578, false, (377929/1000000)⟩, ⟨58, true, (402371/500000)⟩, ⟨48, true, (34979/125000)⟩, ⟨678, true, (118559/1000000)⟩, ⟨78, true, (202783/500000)⟩, ⟨236, true, (24939/250000)⟩, ⟨134, false, (56449/100000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 4, 5, 7, 9, 10, 12, 13, 14, 17, 31, 32, 34, 35, 42, 45, 46, 47, 48, 50, 51, 52, 53, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 166, [37, 15, 23, 5, 20, 6, 19], ⟨39, true, (19471/31250)⟩⟩, ⟨.polynomial 167, [23, 0, 24, 34, 36, 7, 18], ⟨389, true, (7444/15625)⟩⟩, ⟨.polynomial 168, [26, 11, 35, 18, 14, 3, 2], ⟨347, true, (172787/500000)⟩⟩, ⟨.polynomial 91, [21, 33, 17, 40, 39, 6, 29], ⟨157, true, (27417/200000)⟩⟩, ⟨.polynomial 31, [36, 17, 24, 35, 25, 0, 32], ⟨178, true, (35633/200000)⟩⟩, ⟨.polynomial 169, [39, 13, 3, 9, 17, 0, 12], ⟨137, true, (229131/1000000)⟩⟩, ⟨.polynomial 170, [37, 16, 0, 17, 3, 35, 31], ⟨678, true, (3733/31250)⟩⟩, ⟨.polynomial 41, [44, 34, 10], ⟨78, false, (215357/500000)⟩⟩]
def state64 : List Endpoint := [⟨78, false, (215357/500000)⟩, ⟨678, true, (3733/31250)⟩, ⟨137, true, (229131/1000000)⟩, ⟨178, true, (35633/200000)⟩, ⟨157, true, (27417/200000)⟩, ⟨347, true, (172787/500000)⟩, ⟨389, true, (7444/15625)⟩, ⟨39, true, (19471/31250)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨78, false, (215357/500000)⟩, ⟨678, true, (3733/31250)⟩, ⟨67, true, (228609/1000000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 10, 43] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 43, [3, 0, 1], ⟨67, false, (109129/500000)⟩⟩]
def state65 : List Endpoint := [⟨67, false, (109129/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 3) (u := 0) (low := (228609/1000000)) (high := (109129/500000))
    hstate65 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmpmm
