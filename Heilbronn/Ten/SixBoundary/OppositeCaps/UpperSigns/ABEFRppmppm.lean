module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRppmpp

/-! The scalar contradiction of the AB/EF route Rppmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmppm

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

open UpperSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (2,9,7) false, Bracket.fact (8,0,7) false, Bracket.fact (2,5,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9112739317/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((365700271381/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-157658853/1953125000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((14914212993/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-371057947751/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((45930891499/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (6,0,3) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (1,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb9 := (Bracket.fact (7,0,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb10 := (Bracket.fact (6,9,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb12 := (Bracket.fact (6,2,1) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb13 := (Bracket.fact (6,8,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb14 := (Bracket.fact (7,8,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb15 := (Bracket.fact (7,9,4) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb16 := (Bracket.fact (4,0,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb17 := (Bracket.fact (2,5,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 8 true
          [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((382120634579/687500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (8,0,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    apply Bracket.fact_intro (2,9,7) false
    change sarea (W 2) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,9,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,9,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,2,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 9 true
          [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((197060927227/343750000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (2,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (1,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (9,3,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨148, false, (43498632461/62500000000)⟩, ⟨145, false, (479303/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (866453/1000000)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨134, false, (3401395509/3906250000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨245, false, (669556094911/1000000000000)⟩, ⟨14, false, (150119/200000)⟩, ⟨45, false, (669112260333/1000000000000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨34, false, (821458478307/1000000000000)⟩, ⟨29, false, (197060927227/343750000000)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32328928279/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133547/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (330443905089/1000000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨34, true, (20475919297/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (43498632461/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((43498632461/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (479303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((479303/1000000))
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
    cap_seed hs (3,5,1) true (866453/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((866453/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12880219069/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12880219069/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (3401395509/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((3401395509/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (96652887859/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((96652887859/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (35935529551/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((35935529551/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (829562491709/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((829562491709/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (10953/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((10953/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (170739931/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((170739931/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (669556094911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((669556094911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (150119/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((150119/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (669112260333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((669112260333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (3131877486139/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3131877486139/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (821458478307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((821458478307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (197060927227/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((197060927227/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (382120634579/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((382120634579/687500000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32328928279/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32328928279/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (103347112141/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-103347112141/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (133547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-133547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (330443905089/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-330443905089/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (51346252979/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-51346252979/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (20475919297/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-20475919297/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (-1,[146, 239]), (-1,[136, 249]), (1,[346, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(1,[246, 139]), (-1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 8 0 2 4 6
def clause : Clause := [[(1,[24, 368]), (-1,[246, 38]), (-1,[46, 238]), (-1,[26, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (1,[235, 246]), (-1,[236, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [[(-1,[234, 269]), (-1,[236, 249]), (1,[239, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (-1,[46, 269]), (1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(1,[256, 139]), (-1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (4,5,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(1,[456, 167]), (-1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (-1,[168, 239]), (1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [[(1,[267, 139]), (-1,[679, 123]), (-1,[279, 136]), (-1,[269, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(-1,[145, 369]), (-1,[159, 346]), (1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 7 2 1 6 9
def clause : Clause := [[(-1,[126, 479]), (1,[169, 247]), (-1,[269, 147]), (-1,[129, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(1,[125, 267]), (-1,[256, 127]), (-1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (1,[256, 129]), (-1,[259, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(-1,[145, 467]), (-1,[456, 147]), (1,[457, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,6,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C75.terms (by
      have h := p.upper_area.2
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 50, 68, 55, 20], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [0, 40, 54, 41, 4], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 2, [68, 32, 62, 42, 15], ⟨347, true, (126579/1000000)⟩⟩, ⟨.polynomial 3, [54, 26, 51, 35, 4], ⟨259, true, (118251/1000000)⟩⟩, ⟨.polynomial 4, [45, 27, 42, 36, 5], ⟨359, true, (5047/40000)⟩⟩, ⟨.polynomial 5, [73, 45, 67, 4, 16], ⟨13, true, (26921/250000)⟩⟩, ⟨.polynomial 6, [5, 37, 56, 43, 12], ⟨126, true, (27027/250000)⟩⟩, ⟨.polynomial 7, [57, 30, 52, 41, 16], ⟨149, true, (60647/500000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (60647/500000)⟩, ⟨126, true, (27027/250000)⟩, ⟨13, true, (26921/250000)⟩, ⟨359, true, (5047/40000)⟩, ⟨259, true, (118251/1000000)⟩, ⟨347, true, (126579/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 67, 50, 70, 53, 69, 28], ⟨169, true, (118921/1000000)⟩⟩, ⟨.polynomial 9, [49, 65, 38, 73, 48, 66, 12], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 10, [72, 56, 40, 79, 70, 58, 22], ⟨17, true, (123403/1000000)⟩⟩, ⟨.polynomial 11, [42, 57, 39, 59, 41, 58, 23], ⟨167, true, (3049/31250)⟩⟩, ⟨.polynomial 12, [50, 54, 35, 66, 7, 5, 14], ⟨256, true, (2039/20000)⟩⟩, ⟨.polynomial 13, [53, 55, 44, 65, 50, 62, 21], ⟨346, true, (50627/250000)⟩⟩, ⟨.polynomial 14, [4, 50, 40, 8, 73, 51, 20], ⟨69, true, (110337/1000000)⟩⟩, ⟨.polynomial 15, [41, 14, 57, 55, 64, 52, 17], ⟨246, true, (174033/1000000)⟩⟩]
def state1 : List Endpoint := [⟨246, true, (174033/1000000)⟩, ⟨69, true, (110337/1000000)⟩, ⟨346, true, (50627/250000)⟩, ⟨256, true, (2039/20000)⟩, ⟨167, true, (3049/31250)⟩, ⟨17, true, (123403/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨169, true, (118921/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 79, 6, 69, 83, 55, 36], ⟨368, true, (102269/1000000)⟩⟩, ⟨.polynomial 17, [67, 39, 9, 63, 62, 50, 27], ⟨157, true, (116143/1000000)⟩⟩, ⟨.polynomial 18, [16, 6, 58, 62, 17, 46, 29], ⟨367, true, (1943/20000)⟩⟩, ⟨.polynomial 19, [69, 75, 81, 62, 87, 46, 39], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 20, [18, 11, 60, 62, 19, 46, 31], ⟨369, true, (122353/1000000)⟩⟩, ⟨.polynomial 21, [88, 11, 5], ⟨24, true, (410711/1000000)⟩⟩, ⟨.polynomial 22, [86, 12, 8], ⟨34, true, (219593/500000)⟩⟩, ⟨.polynomial 23, [87, 79, 6], ⟨38, true, (288269/1000000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (288269/1000000)⟩, ⟨34, true, (219593/500000)⟩, ⟨24, true, (410711/1000000)⟩, ⟨369, true, (122353/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨367, true, (1943/20000)⟩, ⟨157, true, (116143/1000000)⟩, ⟨368, true, (102269/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 13, 54], ⟨14, true, (309403/1000000)⟩⟩, ⟨.polynomial 25, [18, 69, 13], ⟨127, true, (74669/250000)⟩⟩, ⟨.polynomial 26, [19, 68, 17], ⟨129, true, (320029/1000000)⟩⟩, ⟨.polynomial 27, [24, 62, 51], ⟨349, true, (312579/1000000)⟩⟩, ⟨.polynomial 28, [65, 9, 16], ⟨137, true, (143859/500000)⟩⟩, ⟨.polynomial 29, [66, 8, 20], ⟨139, true, (167137/500000)⟩⟩, ⟨.polynomial 30, [5, 44], ⟨15, true, (13379/125000)⟩⟩, ⟨.polynomial 31, [29], ⟨123, true, (21567/200000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (21567/200000)⟩, ⟨15, true, (13379/125000)⟩, ⟨139, true, (167137/500000)⟩, ⟨137, true, (143859/500000)⟩, ⟨349, true, (312579/1000000)⟩, ⟨129, true, (320029/1000000)⟩, ⟨127, true, (74669/250000)⟩, ⟨14, true, (309403/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66], ⟨134, false, (174137/200000)⟩⟩, ⟨.polynomial 32, [73], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 18, 24, 101, 10, 87, 73], ⟨368, true, (142251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [53, 78, 91, 102, 24, 9, 56], ⟨167, true, (132501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [52, 22, 26, 100, 94, 31, 68], ⟨569, true, (49401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 2, 93, 101, 12, 77, 66], ⟨146, true, (354373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 3, 94, 102, 98, 35, 63], ⟨467, true, (24621/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [52, 69, 28, 99, 109, 37, 7], ⟨237, true, (97277/1000000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (97277/1000000)⟩, ⟨467, true, (24621/250000)⟩, ⟨146, true, (354373/1000000)⟩, ⟨569, true, (49401/500000)⟩, ⟨167, true, (132501/1000000)⟩, ⟨368, true, (142251/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (174137/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, true, (97277/1000000)⟩, ⟨467, true, (24621/250000)⟩, ⟨146, true, (354373/1000000)⟩, ⟨569, true, (49401/500000)⟩, ⟨167, true, (132501/1000000)⟩, ⟨368, true, (142251/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (174137/200000)⟩, ⟨123, true, (21567/200000)⟩, ⟨15, true, (13379/125000)⟩, ⟨139, true, (167137/500000)⟩, ⟨137, true, (143859/500000)⟩, ⟨349, true, (312579/1000000)⟩, ⟨129, true, (320029/1000000)⟩, ⟨127, true, (74669/250000)⟩, ⟨14, true, (309403/1000000)⟩, ⟨34, true, (219593/500000)⟩, ⟨24, true, (410711/1000000)⟩, ⟨369, true, (122353/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨157, true, (116143/1000000)⟩, ⟨246, true, (174033/1000000)⟩, ⟨69, true, (110337/1000000)⟩, ⟨256, true, (2039/20000)⟩, ⟨17, true, (123403/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨149, true, (60647/500000)⟩, ⟨126, true, (27027/250000)⟩, ⟨359, true, (5047/40000)⟩, ⟨259, true, (118251/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨148, false, (43498632461/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (866453/1000000)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨245, false, (669556094911/1000000000000)⟩, ⟨14, false, (150119/200000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨29, false, (197060927227/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32328928279/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133547/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 27, 29, 30, 32, 33, 35, 36, 38, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 60, 61, 63, 64, 65, 66, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 86, 90, 93, 94, 96, 97, 98, 100, 104, 105, 108, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [42, 53, 24, 71, 17, 65], ⟨247, true, (219/1600)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [43, 54, 25, 72, 17, 62], ⟨347, true, (140403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [43, 57, 66, 1, 65, 53, 5], ⟨679, true, (120021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [43, 5, 30, 24, 16, 29], ⟨169, true, (144731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [44, 57, 18, 3, 12, 11], ⟨137, false, (31513/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 58, 19, 4, 34, 59, 53], ⟨579, true, (47843/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [43, 2, 69, 33, 51, 15, 76], ⟨56, false, (413859/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 3, 70, 34, 37, 68, 19], ⟨346, true, (120571/500000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (120571/500000)⟩, ⟨56, false, (413859/1000000)⟩, ⟨579, true, (47843/500000)⟩, ⟨137, false, (31513/50000)⟩, ⟨169, true, (144731/1000000)⟩, ⟨679, true, (120021/1000000)⟩, ⟨347, true, (140403/1000000)⟩, ⟨247, true, (219/1600)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [45, 4, 71, 35, 8, 19, 65], ⟨367, true, (125571/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 5, 72, 36, 73, 29, 3], ⟨567, true, (3039/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 12, 68, 2, 85, 27, 84], ⟨26, true, (25387/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [18, 13, 69, 3, 41, 51], ⟨246, false, (190563/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [19, 14, 70, 4, 20, 77], ⟨126, true, (118017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [20, 15, 71, 5, 20], ⟨346, false, (26457/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [21, 16, 72, 6, 76, 48], ⟨356, false, (40699/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [22, 17, 73, 7, 51, 21], ⟨456, false, (47819/125000)⟩⟩]
def state6 : List Endpoint := [⟨456, false, (47819/125000)⟩, ⟨356, false, (40699/100000)⟩, ⟨346, false, (26457/62500)⟩, ⟨126, true, (118017/1000000)⟩, ⟨246, false, (190563/500000)⟩, ⟨26, true, (25387/200000)⟩, ⟨567, true, (3039/31250)⟩, ⟨367, true, (125571/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [23, 18, 74, 8, 23], ⟨146, false, (536543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [24, 19, 75, 9, 76, 73], ⟨156, true, (112063/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [25, 20, 76, 10, 28, 44], ⟨169, true, (74503/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [26, 72, 30, 17, 47, 73, 67], ⟨579, true, (96543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [55, 69, 77, 18, 87, 41, 83], ⟨267, true, (51071/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [16, 25, 12, 79, 81, 73, 71], ⟨468, true, (65029/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 12, 23, 77, 37, 31, 91], ⟨17, true, (151623/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [7, 13, 24, 78, 59, 9], ⟨347, false, (4323/12500)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (4323/12500)⟩, ⟨17, true, (151623/1000000)⟩, ⟨468, true, (65029/500000)⟩, ⟨267, true, (51071/500000)⟩, ⟨579, true, (96543/1000000)⟩, ⟨169, true, (74503/500000)⟩, ⟨156, true, (112063/500000)⟩, ⟨146, false, (536543/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [8, 14, 25, 79, 26, 6], ⟨167, true, (147783/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 0, 26, 78, 55, 33, 92], ⟨237, true, (99809/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 1, 27, 79, 91, 47], ⟨247, true, (157551/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [10, 2, 28, 80, 88, 19], ⟨347, true, (169183/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [59, 75, 78, 81, 53, 97, 96], ⟨67, true, (99771/1000000)⟩⟩, ⟨.polynomial 33, [94, 66], ⟨249, true, (192397/500000)⟩⟩, ⟨.polynomial 34, [19, 55, 51], ⟨24, true, (222323/500000)⟩⟩, ⟨.polynomial 35, [20, 2, 10], ⟨27, true, (20553/62500)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (20553/62500)⟩, ⟨24, true, (222323/500000)⟩, ⟨249, true, (192397/500000)⟩, ⟨67, true, (99771/1000000)⟩, ⟨347, true, (169183/1000000)⟩, ⟨247, true, (157551/1000000)⟩, ⟨237, true, (99809/1000000)⟩, ⟨167, true, (147783/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨27, true, (20553/62500)⟩, ⟨24, true, (222323/500000)⟩, ⟨249, true, (192397/500000)⟩, ⟨67, true, (99771/1000000)⟩, ⟨347, true, (169183/1000000)⟩, ⟨247, true, (157551/1000000)⟩, ⟨237, true, (99809/1000000)⟩, ⟨167, true, (147783/1000000)⟩, ⟨347, false, (4323/12500)⟩, ⟨17, true, (151623/1000000)⟩, ⟨468, true, (65029/500000)⟩, ⟨267, true, (51071/500000)⟩, ⟨579, true, (96543/1000000)⟩, ⟨169, true, (74503/500000)⟩, ⟨156, true, (112063/500000)⟩, ⟨146, false, (536543/1000000)⟩, ⟨456, false, (47819/125000)⟩, ⟨356, false, (40699/100000)⟩, ⟨346, false, (26457/62500)⟩, ⟨126, true, (118017/1000000)⟩, ⟨246, false, (190563/500000)⟩, ⟨26, true, (25387/200000)⟩, ⟨567, true, (3039/31250)⟩, ⟨367, true, (125571/1000000)⟩, ⟨56, false, (413859/1000000)⟩, ⟨679, true, (120021/1000000)⟩, ⟨467, true, (24621/250000)⟩, ⟨146, true, (354373/1000000)⟩, ⟨368, true, (142251/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (174137/200000)⟩, ⟨369, true, (122353/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨69, true, (110337/1000000)⟩, ⟨256, true, (2039/20000)⟩, ⟨46, true, (71839/500000)⟩, ⟨234, true, (21567/200000)⟩, ⟨148, false, (43498632461/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨29, false, (197060927227/343750000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32328928279/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133547/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 33, 34, 37, 38, 39, 50, 51, 54, 55, 57, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 36, [21, 33, 64], ⟨29, true, (10321/31250)⟩⟩, ⟨.polynomial 37, [72, 4, 24], ⟨37, true, (159171/500000)⟩⟩, ⟨.polynomial 38, [72, 11, 56], ⟨14, true, (337623/1000000)⟩⟩, ⟨.polynomial 39, [8, 68, 59], ⟨245, true, (343551/1000000)⟩⟩, ⟨.polynomial 40, [38, 23, 18], ⟨125, true, (444093/1000000)⟩⟩, ⟨.polynomial 41, [24, 16, 12], ⟨127, true, (183971/500000)⟩⟩, ⟨.polynomial 42, [25, 70, 19], ⟨129, true, (360023/1000000)⟩⟩, ⟨.polynomial 42, [49, 26, 71], ⟨169, false, (22747/62500)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (22747/62500)⟩, ⟨129, true, (360023/1000000)⟩, ⟨127, true, (183971/500000)⟩, ⟨125, true, (444093/1000000)⟩, ⟨245, true, (343551/1000000)⟩, ⟨14, true, (337623/1000000)⟩, ⟨37, true, (159171/500000)⟩, ⟨29, true, (10321/31250)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [12, 66, 59], ⟨349, true, (355183/1000000)⟩⟩, ⟨.polynomial 44, [68, 32, 16], ⟨137, true, (183177/500000)⟩⟩, ⟨.polynomial 45, [69, 38, 42], ⟨138, true, (378929/1000000)⟩⟩, ⟨.polynomial 46, [70, 42, 24], ⟨139, true, (364359/1000000)⟩⟩, ⟨.polynomial 47, [68, 38, 34], ⟨456, true, (72183/250000)⟩⟩, ⟨.polynomial 48, [39, 64, 38], ⟨469, true, (62301/200000)⟩⟩, ⟨.polynomial 0, [88, 80, 87, 50, 62], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 49, [51, 49, 83, 11, 35], ⟨235, true, (28169/250000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (28169/250000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨469, true, (62301/200000)⟩, ⟨456, true, (72183/250000)⟩, ⟨139, true, (364359/1000000)⟩, ⟨138, true, (378929/1000000)⟩, ⟨137, true, (183177/500000)⟩, ⟨349, true, (355183/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [52, 80, 84, 18, 36], ⟨239, true, (7513/62500)⟩⟩, ⟨.polynomial 51, [83, 81, 19, 36, 59], ⟨246, true, (38247/200000)⟩⟩, ⟨.polynomial 1, [3, 79, 85, 80, 57], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 52, [80, 7, 10, 8, 49], ⟨389, true, (24187/125000)⟩⟩, ⟨.polynomial 53, [86, 46, 2, 74, 35], ⟨247, true, (40133/250000)⟩⟩, ⟨.polynomial 3, [17, 71, 16, 76, 50], ⟨259, true, (119691/500000)⟩⟩, ⟨.polynomial 4, [85, 72, 82, 77, 51], ⟨359, true, (98817/500000)⟩⟩, ⟨.polynomial 54, [10, 73, 78, 37, 52], ⟨569, true, (38967/250000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (38967/250000)⟩, ⟨359, true, (98817/500000)⟩, ⟨259, true, (119691/500000)⟩, ⟨247, true, (40133/250000)⟩, ⟨389, true, (24187/125000)⟩, ⟨234, true, (21621/200000)⟩, ⟨246, true, (38247/200000)⟩, ⟨239, true, (7513/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [90, 74, 17, 81, 67], ⟨149, true, (33481/250000)⟩⟩, ⟨.polynomial 55, [46, 11, 60, 89, 45], ⟨69, true, (69403/500000)⟩⟩, ⟨.polynomial 56, [94, 53, 8, 85, 44], ⟨126, true, (119867/1000000)⟩⟩, ⟨.polynomial 57, [0, 13, 91, 54, 19], ⟨246, true, (38629/200000)⟩⟩, ⟨.polynomial 57, [1, 14, 92, 55, 48], ⟨169, true, (92221/500000)⟩⟩, ⟨.polynomial 58, [27, 83, 99, 19, 37], ⟨17, true, (184121/1000000)⟩⟩, ⟨.polynomial 59, [83, 98, 19, 2, 91, 3, 60], ⟨268, true, (63331/500000)⟩⟩, ⟨.polynomial 60, [81, 10, 6, 96, 86, 25, 60], ⟨279, true, (201317/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (201317/1000000)⟩, ⟨268, true, (63331/500000)⟩, ⟨17, true, (184121/1000000)⟩, ⟨169, true, (92221/500000)⟩, ⟨246, true, (38629/200000)⟩, ⟨126, true, (119867/1000000)⟩, ⟨69, true, (69403/500000)⟩, ⟨149, true, (33481/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [94, 96, 59, 15, 91, 34, 74], ⟨346, true, (248581/1000000)⟩⟩, ⟨.polynomial 15, [19, 18, 97, 95, 35, 92, 71], ⟨246, true, (12137/62500)⟩⟩, ⟨.polynomial 61, [10, 19, 98, 94, 12, 93, 72], ⟨256, true, (31581/250000)⟩⟩, ⟨.polynomial 62, [36, 94, 32, 103, 108, 2, 80], ⟨36, true, (54833/500000)⟩⟩, ⟨.polynomial 63, [36, 11, 4, 33, 35, 90, 81], ⟨79, true, (32653/200000)⟩⟩, ⟨.polynomial 17, [103, 49, 12, 102, 30, 93, 81], ⟨157, true, (128889/1000000)⟩⟩, ⟨.polynomial 19, [104, 107, 35, 7, 111, 48, 86], ⟨168, true, (34609/200000)⟩⟩, ⟨.polynomial 21, [60, 74, 5], ⟨24, true, (92961/200000)⟩⟩]
def state13 : List Endpoint := [⟨24, true, (92961/200000)⟩, ⟨168, true, (34609/200000)⟩, ⟨157, true, (128889/1000000)⟩, ⟨79, true, (32653/200000)⟩, ⟨36, true, (54833/500000)⟩, ⟨256, true, (31581/250000)⟩, ⟨246, true, (12137/62500)⟩, ⟨346, true, (248581/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨24, true, (92961/200000)⟩, ⟨168, true, (34609/200000)⟩, ⟨157, true, (128889/1000000)⟩, ⟨79, true, (32653/200000)⟩, ⟨36, true, (54833/500000)⟩, ⟨256, true, (31581/250000)⟩, ⟨246, true, (12137/62500)⟩, ⟨346, true, (248581/1000000)⟩, ⟨279, true, (201317/1000000)⟩, ⟨17, true, (184121/1000000)⟩, ⟨169, true, (92221/500000)⟩, ⟨126, true, (119867/1000000)⟩, ⟨69, true, (69403/500000)⟩, ⟨149, true, (33481/250000)⟩, ⟨569, true, (38967/250000)⟩, ⟨359, true, (98817/500000)⟩, ⟨259, true, (119691/500000)⟩, ⟨247, true, (40133/250000)⟩, ⟨389, true, (24187/125000)⟩, ⟨234, true, (21621/200000)⟩, ⟨235, true, (28169/250000)⟩, ⟨469, true, (62301/200000)⟩, ⟨456, true, (72183/250000)⟩, ⟨137, true, (183177/500000)⟩, ⟨349, true, (355183/1000000)⟩, ⟨347, true, (169183/1000000)⟩, ⟨237, true, (99809/1000000)⟩, ⟨167, true, (147783/1000000)⟩, ⟨267, true, (51071/500000)⟩, ⟨456, false, (47819/125000)⟩, ⟨356, false, (40699/100000)⟩, ⟨246, false, (190563/500000)⟩, ⟨26, true, (25387/200000)⟩, ⟨56, false, (413859/1000000)⟩, ⟨146, true, (354373/1000000)⟩, ⟨368, true, (142251/1000000)⟩, ⟨134, false, (174137/200000)⟩, ⟨46, true, (71839/500000)⟩, ⟨148, false, (43498632461/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨29, false, (197060927227/343750000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 30, 31, 44, 46, 47, 51, 56, 57, 60, 61, 64, 67, 68, 70, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 64, [32, 12, 62], ⟨29, true, (358741/1000000)⟩⟩, ⟨.polynomial 23, [5, 68, 36], ⟨38, true, (344917/1000000)⟩⟩, ⟨.polynomial 65, [39, 35, 31], ⟨45, false, (652733/1000000)⟩⟩, ⟨.polynomial 24, [71, 12, 58], ⟨14, true, (370121/1000000)⟩⟩, ⟨.polynomial 66, [72, 7, 56], ⟨49, true, (69853/200000)⟩⟩, ⟨.polynomial 67, [22, 68, 62], ⟨245, true, (86633/250000)⟩⟩, ⟨.polynomial 68, [23, 14, 58], ⟨249, true, (454849/1000000)⟩⟩, ⟨.polynomial 25, [18, 35, 34], ⟨127, true, (5778/15625)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (5778/15625)⟩, ⟨249, true, (454849/1000000)⟩, ⟨245, true, (86633/250000)⟩, ⟨49, true, (69853/200000)⟩, ⟨14, true, (370121/1000000)⟩, ⟨45, false, (652733/1000000)⟩, ⟨38, true, (344917/1000000)⟩, ⟨29, true, (358741/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [19, 70, 18], ⟨129, true, (397309/1000000)⟩⟩, ⟨.polynomial 69, [16, 68, 43], ⟨134, true, (347977/500000)⟩⟩, ⟨.polynomial 69, [46, 17, 69], ⟨146, false, (33069/62500)⟩⟩, ⟨.polynomial 70, [70, 46, 12], ⟨138, true, (51037/125000)⟩⟩, ⟨.polynomial 30, [8, 9], ⟨15, true, (66981/500000)⟩⟩, ⟨.polynomial 71, [42, 44], ⟨245, false, (609701/1000000)⟩⟩, ⟨.polynomial 72, [36, 44], ⟨345, true, (86931/500000)⟩⟩, ⟨.polynomial 73, [37, 4], ⟨145, true, (139397/1000000)⟩⟩]
def state15 : List Endpoint := [⟨145, true, (139397/1000000)⟩, ⟨345, true, (86931/500000)⟩, ⟨245, false, (609701/1000000)⟩, ⟨15, true, (66981/500000)⟩, ⟨138, true, (51037/125000)⟩, ⟨146, false, (33069/62500)⟩, ⟨134, true, (347977/500000)⟩, ⟨129, true, (397309/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [35], ⟨123, true, (21621/200000)⟩⟩, ⟨.polynomial 74, [4], ⟨13, true, (66981/500000)⟩⟩, ⟨.polynomial 32, [2], ⟨134, false, (860603/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨145, false, (152023/500000)⟩⟩, ⟨.polynomial 75, [5], ⟨135, false, (413069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [70, 27, 58, 53, 20, 16], ⟨69, true, (17369/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [71, 28, 59, 54, 20, 87, 83], ⟨368, true, (81949/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 85, 1, 55, 92, 43, 38], ⟨356, true, (98253/500000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (98253/500000)⟩, ⟨368, true, (81949/500000)⟩, ⟨69, true, (17369/125000)⟩, ⟨135, false, (413069/500000)⟩, ⟨145, false, (152023/500000)⟩, ⟨134, false, (860603/1000000)⟩, ⟨13, true, (66981/500000)⟩, ⟨123, true, (21621/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 1, 91, 28, 20, 14, 78], ⟨146, true, (93331/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 2, 92, 29, 93, 50, 78], ⟨467, true, (52721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [12, 83, 89, 43, 88, 47, 40], ⟨679, true, (71441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [73, 2, 38, 33, 18, 40], ⟨169, true, (37607/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [74, 83, 20, 45, 44, 84, 79], ⟨579, true, (27143/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [72, 1, 91, 40, 93, 22], ⟨246, true, (103539/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,1, false⟩, [73, 2, 92, 41, 73], ⟨126, false, (146967/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [74, 3, 93, 42, 50, 21, 55], ⟨346, true, (127349/500000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (127349/500000)⟩, ⟨126, false, (146967/500000)⟩, ⟨246, true, (103539/500000)⟩, ⟨579, true, (27143/250000)⟩, ⟨169, true, (37607/200000)⟩, ⟨679, true, (71441/500000)⟩, ⟨467, true, (52721/500000)⟩, ⟨146, true, (93331/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (127349/500000)⟩, ⟨126, false, (146967/500000)⟩, ⟨246, true, (103539/500000)⟩, ⟨579, true, (27143/250000)⟩, ⟨169, true, (37607/200000)⟩, ⟨679, true, (71441/500000)⟩, ⟨467, true, (52721/500000)⟩, ⟨146, true, (93331/250000)⟩, ⟨356, true, (98253/500000)⟩, ⟨135, false, (413069/500000)⟩, ⟨145, false, (152023/500000)⟩, ⟨134, false, (860603/1000000)⟩, ⟨13, true, (66981/500000)⟩, ⟨123, true, (21621/200000)⟩, ⟨145, true, (139397/1000000)⟩, ⟨345, true, (86931/500000)⟩, ⟨138, true, (51037/125000)⟩, ⟨129, true, (397309/1000000)⟩, ⟨245, true, (86633/250000)⟩, ⟨14, true, (370121/1000000)⟩, ⟨24, true, (92961/200000)⟩, ⟨168, true, (34609/200000)⟩, ⟨157, true, (128889/1000000)⟩, ⟨36, true, (54833/500000)⟩, ⟨256, true, (31581/250000)⟩, ⟨279, true, (201317/1000000)⟩, ⟨126, true, (119867/1000000)⟩, ⟨389, true, (24187/125000)⟩, ⟨234, true, (21621/200000)⟩, ⟨235, true, (28169/250000)⟩, ⟨137, true, (183177/500000)⟩, ⟨347, true, (169183/1000000)⟩, ⟨237, true, (99809/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨148, false, (43498632461/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 20, 23, 26, 28, 32, 33, 34, 36, 37, 40, 43, 50, 51, 52, 55, 57, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [39, 4, 57, 26, 32, 30, 53], ⟨367, true, (139441/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [40, 5, 58, 27, 61, 17, 28], ⟨368, true, (164949/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [41, 6, 59, 28, 42, 48], ⟨156, false, (503051/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [42, 7, 60, 29, 61, 25, 6], ⟨567, true, (102051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 11, 58, 4, 69, 24, 68], ⟨26, true, (66589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [16, 12, 59, 5, 17, 24], ⟨16, true, (24527/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [17, 13, 60, 6, 34, 48], ⟨246, false, (44201/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, true⟩, [18, 14, 61, 7, 36, 25, 47], ⟨256, false, (293733/1000000)⟩⟩]
def state18 : List Endpoint := [⟨256, false, (293733/1000000)⟩, ⟨246, false, (44201/125000)⟩, ⟨16, true, (24527/250000)⟩, ⟨26, true, (66589/500000)⟩, ⟨567, true, (102051/1000000)⟩, ⟨156, false, (503051/1000000)⟩, ⟨368, true, (164949/1000000)⟩, ⟨367, true, (139441/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [19, 15, 62, 8, 21, 67], ⟨126, true, (121891/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [20, 16, 63, 9, 20], ⟨346, false, (394279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [21, 17, 64, 10, 25, 19], ⟨356, false, (359701/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [22, 18, 65, 11, 49, 21], ⟨456, false, (378001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [23, 19, 66, 12, 23], ⟨146, false, (102581/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [24, 20, 67, 13, 68, 27], ⟨156, true, (11961/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [51, 61, 67, 45, 75, 16, 71], ⟨267, true, (10587/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [3, 11, 21, 67, 53, 5], ⟨347, false, (165451/500000)⟩⟩]
def state19 : List Endpoint := [⟨347, false, (165451/500000)⟩, ⟨267, true, (10587/100000)⟩, ⟨156, true, (11961/50000)⟩, ⟨146, false, (102581/200000)⟩, ⟨456, false, (378001/1000000)⟩, ⟨356, false, (359701/1000000)⟩, ⟨346, false, (394279/1000000)⟩, ⟨126, true, (121891/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [4, 12, 22, 68, 26, 13], ⟨157, false, (309001/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [5, 13, 23, 69, 24, 3], ⟨167, true, (167517/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 0, 24, 68, 77, 20], ⟨247, true, (90109/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [6, 1, 25, 69, 61, 20], ⟨127, false, (589263/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 2, 26, 70, 61, 37, 77], ⟨279, false, (109671/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [55, 66, 69, 71, 54, 15, 83], ⟨67, true, (50227/500000)⟩⟩, ⟨.polynomial 34, [17, 55, 24], ⟨24, true, (241967/500000)⟩⟩, ⟨.polynomial 37, [46, 1, 22], ⟨37, true, (349561/1000000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (349561/1000000)⟩, ⟨24, true, (241967/500000)⟩, ⟨67, true, (50227/500000)⟩, ⟨279, false, (109671/250000)⟩, ⟨127, false, (589263/1000000)⟩, ⟨247, true, (90109/500000)⟩, ⟨167, true, (167517/1000000)⟩, ⟨157, false, (309001/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [5, 82, 76], ⟨245, true, (183109/500000)⟩⟩, ⟨.polynomial 76, [27, 16, 32], ⟨124, true, (702293/1000000)⟩⟩, ⟨.polynomial 77, [7, 51, 73], ⟨249, true, (94907/200000)⟩⟩, ⟨.polynomial 40, [51, 18, 13], ⟨125, true, (97487/200000)⟩⟩, ⟨.polynomial 41, [19, 13, 10], ⟨127, true, (197639/500000)⟩⟩, ⟨.polynomial 42, [68, 20, 86], ⟨169, false, (180039/500000)⟩⟩, ⟨.polynomial 78, [30, 84, 37], ⟨134, true, (360511/500000)⟩⟩, ⟨.polynomial 79, [39, 85, 17], ⟨135, true, (264363/500000)⟩⟩]
def state21 : List Endpoint := [⟨135, true, (264363/500000)⟩, ⟨134, true, (360511/500000)⟩, ⟨169, false, (180039/500000)⟩, ⟨127, true, (197639/500000)⟩, ⟨125, true, (97487/200000)⟩, ⟨249, true, (94907/200000)⟩, ⟨124, true, (702293/1000000)⟩, ⟨245, true, (183109/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [86, 31, 14], ⟨137, true, (199979/500000)⟩⟩, ⟨.polynomial 45, [87, 31, 54], ⟨138, true, (215497/500000)⟩⟩, ⟨.polynomial 47, [86, 40, 30], ⟨456, true, (300493/1000000)⟩⟩, ⟨.polynomial 48, [41, 82, 40], ⟨469, true, (85331/250000)⟩⟩, ⟨.polynomial 0, [101, 10, 100, 64, 80], ⟨123, true, (109227/1000000)⟩⟩, ⟨.polynomial 50, [65, 94, 98, 10, 30], ⟨239, true, (38309/250000)⟩⟩, ⟨.polynomial 51, [12, 95, 11, 29, 77], ⟨246, true, (214193/1000000)⟩⟩, ⟨.polynomial 1, [2, 95, 99, 8, 75], ⟨234, true, (111903/1000000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (111903/1000000)⟩, ⟨246, true, (214193/1000000)⟩, ⟨239, true, (38309/250000)⟩, ⟨123, true, (109227/1000000)⟩, ⟨469, true, (85331/250000)⟩, ⟨456, true, (300493/1000000)⟩, ⟨138, true, (215497/500000)⟩, ⟨137, true, (199979/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨234, true, (111903/1000000)⟩, ⟨246, true, (214193/1000000)⟩, ⟨239, true, (38309/250000)⟩, ⟨123, true, (109227/1000000)⟩, ⟨469, true, (85331/250000)⟩, ⟨456, true, (300493/1000000)⟩, ⟨138, true, (215497/500000)⟩, ⟨137, true, (199979/500000)⟩, ⟨135, true, (264363/500000)⟩, ⟨134, true, (360511/500000)⟩, ⟨169, false, (180039/500000)⟩, ⟨127, true, (197639/500000)⟩, ⟨125, true, (97487/200000)⟩, ⟨249, true, (94907/200000)⟩, ⟨124, true, (702293/1000000)⟩, ⟨245, true, (183109/500000)⟩, ⟨37, true, (349561/1000000)⟩, ⟨24, true, (241967/500000)⟩, ⟨279, false, (109671/250000)⟩, ⟨127, false, (589263/1000000)⟩, ⟨157, false, (309001/1000000)⟩, ⟨347, false, (165451/500000)⟩, ⟨156, true, (11961/50000)⟩, ⟨146, false, (102581/200000)⟩, ⟨456, false, (378001/1000000)⟩, ⟨356, false, (359701/1000000)⟩, ⟨346, false, (394279/1000000)⟩, ⟨256, false, (293733/1000000)⟩, ⟨246, false, (44201/125000)⟩, ⟨16, true, (24527/250000)⟩, ⟨26, true, (66589/500000)⟩, ⟨567, true, (102051/1000000)⟩, ⟨346, true, (127349/500000)⟩, ⟨579, true, (27143/250000)⟩, ⟨679, true, (71441/500000)⟩, ⟨467, true, (52721/500000)⟩, ⟨146, true, (93331/250000)⟩, ⟨356, true, (98253/500000)⟩, ⟨145, false, (152023/500000)⟩, ⟨134, false, (860603/1000000)⟩, ⟨13, true, (66981/500000)⟩, ⟨145, true, (139397/1000000)⟩, ⟨14, true, (370121/1000000)⟩, ⟨36, true, (54833/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 40, 43, 45, 46, 47, 48, 50, 51, 52, 54, 59, 63, 75, 76, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 94, 96, 97, 98, 100, 101, 102, 103, 104] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 80, [0, 54, 14, 59, 39], ⟨248, true, (11217/100000)⟩⟩, ⟨.polynomial 53, [15, 36, 2, 56, 24], ⟨247, true, (183213/1000000)⟩⟩, ⟨.polynomial 81, [11, 37, 34, 57, 25], ⟨347, true, (24301/125000)⟩⟩, ⟨.polynomial 3, [18, 55, 15, 59, 41], ⟨259, true, (26111/100000)⟩⟩, ⟨.polynomial 54, [9, 56, 60, 26, 42], ⟨569, true, (41271/250000)⟩⟩, ⟨.polynomial 82, [45, 59, 47, 11, 44], ⟨18, true, (228787/1000000)⟩⟩, ⟨.polynomial 56, [69, 42, 7, 64, 32], ⟨126, true, (138579/1000000)⟩⟩, ⟨.polynomial 83, [70, 11, 67, 39, 35], ⟨369, true, (31351/200000)⟩⟩]
def state23 : List Endpoint := [⟨369, true, (31351/200000)⟩, ⟨126, true, (138579/1000000)⟩, ⟨18, true, (228787/1000000)⟩, ⟨569, true, (41271/250000)⟩, ⟨259, true, (26111/100000)⟩, ⟨347, true, (24301/125000)⟩, ⟨247, true, (183213/1000000)⟩, ⟨248, true, (11217/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [1, 12, 68, 44, 18], ⟨246, true, (113891/500000)⟩⟩, ⟨.polynomial 57, [2, 13, 69, 45, 37], ⟨169, true, (4639/20000)⟩⟩, ⟨.polynomial 84, [47, 46, 68, 15, 36], ⟨156, true, (12847/50000)⟩⟩, ⟨.polynomial 85, [47, 42, 46, 0, 35], ⟨167, true, (8623/50000)⟩⟩, ⟨.polynomial 58, [28, 67, 77, 19, 33], ⟨17, true, (52663/250000)⟩⟩, ⟨.polynomial 9, [22, 77, 67, 56, 72, 42, 58], ⟨46, true, (154747/1000000)⟩⟩, ⟨.polynomial 86, [43, 13, 78, 28, 8, 5, 65], ⟨168, true, (46533/250000)⟩⟩, ⟨.polynomial 87, [56, 75, 67, 6, 71, 8, 42], ⟨149, true, (16013/100000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (16013/100000)⟩, ⟨168, true, (46533/250000)⟩, ⟨46, true, (154747/1000000)⟩, ⟨17, true, (52663/250000)⟩, ⟨167, true, (8623/50000)⟩, ⟨156, true, (12847/50000)⟩, ⟨169, true, (4639/20000)⟩, ⟨246, true, (113891/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 60, [68, 14, 0, 77, 72, 27, 34], ⟨145, true, (31317/200000)⟩⟩, ⟨.polynomial 60, [69, 15, 1, 78, 73, 28, 55], ⟨279, true, (9037/40000)⟩⟩, ⟨.polynomial 13, [27, 78, 54, 20, 76, 31, 64], ⟨346, true, (146437/500000)⟩⟩, ⟨.polynomial 13, [28, 79, 55, 21, 77, 32, 45], ⟨129, true, (106773/250000)⟩⟩, ⟨.polynomial 88, [74, 22, 26, 33, 79, 0, 59], ⟨289, true, (8337/25000)⟩⟩, ⟨.polynomial 89, [79, 0, 6, 23, 27, 81, 67], ⟨368, true, (86629/500000)⟩⟩, ⟨.polynomial 61, [17, 25, 82, 30, 18, 80, 66], ⟨256, true, (33147/250000)⟩⟩, ⟨.polynomial 90, [57, 26, 5, 81, 83, 30, 67], ⟨267, true, (3343/31250)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (3343/31250)⟩, ⟨256, true, (33147/250000)⟩, ⟨368, true, (86629/500000)⟩, ⟨289, true, (8337/25000)⟩, ⟨129, true, (106773/250000)⟩, ⟨346, true, (146437/500000)⟩, ⟨279, true, (9037/40000)⟩, ⟨145, true, (31317/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨267, true, (3343/31250)⟩, ⟨256, true, (33147/250000)⟩, ⟨368, true, (86629/500000)⟩, ⟨129, true, (106773/250000)⟩, ⟨346, true, (146437/500000)⟩, ⟨279, true, (9037/40000)⟩, ⟨145, true, (31317/200000)⟩, ⟨46, true, (154747/1000000)⟩, ⟨17, true, (52663/250000)⟩, ⟨167, true, (8623/50000)⟩, ⟨156, true, (12847/50000)⟩, ⟨169, true, (4639/20000)⟩, ⟨246, true, (113891/500000)⟩, ⟨369, true, (31351/200000)⟩, ⟨126, true, (138579/1000000)⟩, ⟨259, true, (26111/100000)⟩, ⟨347, true, (24301/125000)⟩, ⟨247, true, (183213/1000000)⟩, ⟨234, true, (111903/1000000)⟩, ⟨456, true, (300493/1000000)⟩, ⟨169, false, (180039/500000)⟩, ⟨124, true, (702293/1000000)⟩, ⟨24, true, (241967/500000)⟩, ⟨127, false, (589263/1000000)⟩, ⟨157, false, (309001/1000000)⟩, ⟨356, false, (359701/1000000)⟩, ⟨26, true, (66589/500000)⟩, ⟨579, true, (27143/250000)⟩, ⟨467, true, (52721/500000)⟩, ⟨146, true, (93331/250000)⟩, ⟨356, true, (98253/500000)⟩, ⟨134, false, (860603/1000000)⟩, ⟨14, true, (370121/1000000)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 29, 34, 38, 41, 43, 44, 49, 54, 57, 59, 60, 61, 63, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [22, 45, 32, 50, 53, 4, 36], ⟨36, true, (24403/200000)⟩⟩, ⟨.polynomial 91, [7, 14, 40, 5, 44, 46, 26], ⟨149, true, (33601/200000)⟩⟩, ⟨.polynomial 92, [41, 19, 5, 46, 17, 44, 36], ⟨479, true, (97691/1000000)⟩⟩, ⟨.polynomial 93, [17, 0, 50, 45, 6, 31, 23], ⟨247, true, (93341/500000)⟩⟩, ⟨.polynomial 17, [25, 31, 2, 52, 7, 48, 39], ⟨157, true, (150179/1000000)⟩⟩, ⟨.polynomial 23, [4, 56, 7], ⟨38, true, (388273/1000000)⟩⟩, ⟨.polynomial 24, [58, 14, 48], ⟨14, true, (99163/250000)⟩⟩, ⟨.polynomial 94, [19, 21, 36], ⟨124, true, (147937/200000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (147937/200000)⟩, ⟨14, true, (99163/250000)⟩, ⟨38, true, (388273/1000000)⟩, ⟨157, true, (150179/1000000)⟩, ⟨247, true, (93341/500000)⟩, ⟨479, true, (97691/1000000)⟩, ⟨149, true, (33601/200000)⟩, ⟨36, true, (24403/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 68, [4, 13, 5], ⟨249, true, (255149/500000)⟩⟩, ⟨.polynomial 95, [10, 23, 19], ⟨125, true, (528107/1000000)⟩⟩, ⟨.polynomial 96, [58, 33, 34], ⟨125, false, (50329/62500)⟩⟩, ⟨.polynomial 25, [25, 11, 20], ⟨127, true, (83603/200000)⟩⟩, ⟨.polynomial 26, [26, 59, 23], ⟨129, true, (463529/1000000)⟩⟩, ⟨.polynomial 69, [17, 58, 42], ⟨134, true, (379599/500000)⟩⟩, ⟨.polynomial 69, [45, 18, 59], ⟨146, false, (474729/1000000)⟩⟩, ⟨.polynomial 97, [45, 60, 25], ⟨135, true, (273223/500000)⟩⟩]
def state27 : List Endpoint := [⟨135, true, (273223/500000)⟩, ⟨146, false, (474729/1000000)⟩, ⟨134, true, (379599/500000)⟩, ⟨129, true, (463529/1000000)⟩, ⟨127, true, (83603/200000)⟩, ⟨125, false, (50329/62500)⟩, ⟨125, true, (528107/1000000)⟩, ⟨249, true, (255149/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 73, [35, 1], ⟨145, true, (161047/1000000)⟩⟩, ⟨.polynomial 32, [0], ⟨134, false, (838953/1000000)⟩⟩, ⟨.polynomial 32, [4], ⟨145, false, (120401/500000)⟩⟩, ⟨.polynomial 75, [3], ⟨345, false, (226777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 32, 27, 46, 14, 69, 66], ⟨368, true, (7619/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [58, 0, 72, 20, 14, 7, 62], ⟨146, true, (19839/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [59, 1, 73, 21, 74, 38, 62], ⟨467, true, (54781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [59, 1, 37, 35, 10, 21], ⟨169, true, (11851/50000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (11851/50000)⟩, ⟨467, true, (54781/500000)⟩, ⟨146, true, (19839/50000)⟩, ⟨368, true, (7619/40000)⟩, ⟨345, false, (226777/500000)⟩, ⟨145, false, (120401/500000)⟩, ⟨134, false, (838953/1000000)⟩, ⟨145, true, (161047/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨169, true, (11851/50000)⟩, ⟨467, true, (54781/500000)⟩, ⟨146, true, (19839/50000)⟩, ⟨345, false, (226777/500000)⟩, ⟨145, false, (120401/500000)⟩, ⟨134, false, (838953/1000000)⟩, ⟨145, true, (161047/1000000)⟩, ⟨135, true, (273223/500000)⟩, ⟨127, true, (83603/200000)⟩, ⟨125, false, (50329/62500)⟩, ⟨125, true, (528107/1000000)⟩, ⟨249, true, (255149/500000)⟩, ⟨124, true, (147937/200000)⟩, ⟨157, true, (150179/1000000)⟩, ⟨247, true, (93341/500000)⟩, ⟨346, true, (146437/500000)⟩, ⟨126, true, (138579/1000000)⟩, ⟨259, true, (26111/100000)⟩, ⟨234, true, (111903/1000000)⟩, ⟨456, true, (300493/1000000)⟩, ⟨129, false, (35935529551/62500000000)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 19, 20, 28, 38, 39, 42, 43, 57, 60, 63, 66, 67, 68, 69, 71, 72] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [21, 23, 8, 14, 17, 24, 22], ⟨579, true, (27721/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [21, 1, 28, 17, 13, 12], ⟨246, true, (121317/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [22, 2, 29, 18, 12, 19], ⟨256, true, (148353/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [23, 3, 30, 19, 31, 16, 2], ⟨567, true, (53279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [9, 6, 30, 19, 22, 25], ⟨246, false, (155457/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 7, 31, 20, 8, 9], ⟨456, false, (164503/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [11, 8, 32, 21, 11], ⟨146, false, (453079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [12, 9, 33, 22, 14, 13], ⟨156, true, (69073/250000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (69073/250000)⟩, ⟨146, false, (453079/1000000)⟩, ⟨456, false, (164503/500000)⟩, ⟨246, false, (155457/500000)⟩, ⟨567, true, (53279/500000)⟩, ⟨256, true, (148353/1000000)⟩, ⟨246, true, (121317/500000)⟩, ⟨579, true, (27721/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,6, true⟩, [2, 4, 9, 33, 6, 5], ⟨267, true, (63993/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,5, true⟩, [3, 5, 10, 34, 3], ⟨457, false, (56443/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [4, 6, 11, 35, 12, 2], ⟨167, true, (55129/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 0, 12, 34, 23, 9], ⟨247, true, (228671/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [5, 1, 13, 35, 7, 28], ⟨267, false, (138401/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [6, 2, 14, 36, 19, 32], ⟨457, true, (100623/1000000)⟩⟩, ⟨.polynomial 39, [2, 42, 0], ⟨245, true, (211147/500000)⟩⟩, ⟨.polynomial 41, [31, 6, 4], ⟨127, true, (487081/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (487081/1000000)⟩, ⟨245, true, (211147/500000)⟩, ⟨457, true, (100623/1000000)⟩, ⟨267, false, (138401/1000000)⟩, ⟨247, true, (228671/1000000)⟩, ⟨167, true, (55129/250000)⟩, ⟨457, false, (56443/500000)⟩, ⟨267, true, (63993/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [2, 17, 12], ⟨456, true, (316743/1000000)⟩⟩, ⟨.polynomial 98, [14, 1, 45, 33, 4], ⟨125, true, (24609/40000)⟩⟩, ⟨.polynomial 98, [27, 5, 46, 34, 2], ⟨256, false, (12647/62500)⟩⟩, ⟨.polynomial 99, [0, 39, 1, 46, 35], ⟨259, false, (426689/1000000)⟩⟩, ⟨.polynomial 100, [10, 13, 3, 43, 21], ⟨145, false, (197963/1000000)⟩⟩, ⟨.polynomial 3, [6, 43, 3, 45, 0], ⟨259, true, (48741/100000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (48741/100000)⟩, ⟨145, false, (197963/1000000)⟩, ⟨259, false, (426689/1000000)⟩, ⟨256, false, (12647/62500)⟩, ⟨125, true, (24609/40000)⟩, ⟨456, true, (316743/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  exact false_of_endpoints (index := areaIndex (2,5,9))
    (l := 0) (u := 2) (low := (48741/100000)) (high := (426689/1000000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc  hEHP hEHQ hAEP hAPR hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmppm
