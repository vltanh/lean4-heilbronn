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

/-! The scalar contradiction of the AB/EF route Rppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmpppm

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (8,0,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  have hf10 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb11 := (Bracket.fact (6,2,1) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb12 := (Bracket.fact (7,2,5) false) :: tb11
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
  have hf14 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,2) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,9,3) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb17 := (Bracket.fact (7,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb18 := (Bracket.fact (4,0,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,2,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 8 true
          [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((382120634579/687500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (8,0,7) false) :: tb18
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
  exact ht20

def seeds : List Endpoint := [⟨148, false, (43498632461/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (866453/1000000)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨134, false, (3401395509/3906250000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨259, false, (742693/1000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨14, false, (150119/200000)⟩, ⟨45, false, (669112260333/1000000000000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2687213706399/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (32328928279/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨34, true, (20475919297/62500000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,5,9) true (742693/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((742693/1000000))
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
    cap_seed hs (0,2,8) true (382120634579/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((382120634579/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (2687213706399/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-2687213706399/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32328928279/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32328928279/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (103347112141/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-103347112141/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [[(-1,[134, 267]), (-1,[146, 237]), (-1,[136, 247]), (1,[346, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 2 5 6 9
def clause : Clause := [[(-1,[256, 479]), (1,[569, 247]), (-1,[269, 457]), (-1,[259, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (1,[235, 346]), (-1,[236, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (1,[235, 246]), (-1,[236, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (1,[356, 124]), (-1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 7 2 3 5 6
def clause : Clause := [[(-1,[235, 467]), (1,[356, 247]), (-1,[256, 347]), (-1,[236, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 48, 26], ⟨127, false, (688189/1000000)⟩⟩, ⟨.polynomial 1, [6, 38, 31], ⟨347, false, (59453/200000)⟩⟩, ⟨.polynomial 2, [71, 51, 69, 56, 16], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [72, 50, 68, 57, 17], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [72, 48, 71, 51, 13], ⟨29, true, (12939/125000)⟩⟩, ⟨.polynomial 5, [74, 41, 68, 56, 17], ⟨235, true, (99047/1000000)⟩⟩, ⟨.polynomial 6, [3, 45, 57, 46, 7], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 7, [75, 33, 66, 56, 17], ⟨247, true, (30139/250000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (30139/250000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (99047/1000000)⟩, ⟨29, true, (12939/125000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨347, false, (59453/200000)⟩, ⟨127, false, (688189/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 34, 67, 48, 6], ⟨14, true, (159807/500000)⟩⟩, ⟨.polynomial 8, [73, 35, 68, 49, 19], ⟨347, true, (126579/1000000)⟩⟩, ⟨.polynomial 9, [19, 8, 3, 36, 50], ⟨247, false, (89999/250000)⟩⟩, ⟨.polynomial 10, [74, 41, 71, 48, 16], ⟨57, true, (76251/500000)⟩⟩, ⟨.polynomial 11, [79, 52, 3, 9, 21], ⟨13, true, (28153/250000)⟩⟩, ⟨.polynomial 12, [80, 37, 69, 62, 23], ⟨129, true, (9751/100000)⟩⟩, ⟨.polynomial 13, [11, 41, 63, 49, 18], ⟨126, true, (27027/250000)⟩⟩, ⟨.polynomial 14, [62, 33, 1, 43, 21], ⟨149, true, (12389/125000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (12389/125000)⟩, ⟨126, true, (27027/250000)⟩, ⟨129, true, (9751/100000)⟩, ⟨13, true, (28153/250000)⟩, ⟨57, true, (76251/500000)⟩, ⟨247, false, (89999/250000)⟩, ⟨347, true, (126579/1000000)⟩, ⟨14, true, (159807/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [41, 79, 50, 76, 55, 74, 20], ⟨58, true, (131923/500000)⟩⟩, ⟨.polynomial 16, [57, 72, 42, 79, 56, 74, 18], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 17, [12, 73, 64, 79, 71, 1, 31], ⟨356, true, (107403/1000000)⟩⟩, ⟨.polynomial 18, [59, 62, 46, 71, 54, 11, 18], ⟨346, true, (7389/50000)⟩⟩, ⟨.polynomial 19, [11, 57, 46, 83, 79, 58, 25], ⟨17, true, (259759/1000000)⟩⟩, ⟨.polynomial 20, [48, 58, 44, 59, 47, 2, 26], ⟨167, true, (173801/1000000)⟩⟩, ⟨.polynomial 21, [82, 57, 53, 9, 4, 60, 26], ⟨56, true, (151143/1000000)⟩⟩, ⟨.polynomial 22, [73, 58, 54, 20, 69, 63, 25], ⟨246, true, (138591/1000000)⟩⟩]
def state2 : List Endpoint := [⟨246, true, (138591/1000000)⟩, ⟨56, true, (151143/1000000)⟩, ⟨167, true, (173801/1000000)⟩, ⟨17, true, (259759/1000000)⟩, ⟨346, true, (7389/50000)⟩, ⟨356, true, (107403/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨58, true, (131923/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [70, 44, 65, 54, 69, 47, 13], ⟨569, true, (60063/500000)⟩⟩, ⟨.polynomial 24, [18, 41, 72, 62, 21, 55, 28], ⟨257, true, (25607/250000)⟩⟩, ⟨.polynomial 25, [19, 4, 66, 69, 23, 49, 35], ⟨367, true, (53277/500000)⟩⟩, ⟨.polynomial 26, [76, 82, 18, 69, 94, 49, 41], ⟨168, true, (4661/31250)⟩⟩, ⟨.polynomial 27, [94, 10, 4], ⟨24, true, (375269/1000000)⟩⟩, ⟨.polynomial 28, [95, 6, 75], ⟨25, true, (337143/1000000)⟩⟩, ⟨.polynomial 29, [92, 12, 10], ⟨34, true, (192229/500000)⟩⟩, ⟨.polynomial 30, [90, 19, 61], ⟨45, true, (169251/500000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (169251/500000)⟩, ⟨34, true, (192229/500000)⟩, ⟨25, true, (337143/1000000)⟩, ⟨24, true, (375269/1000000)⟩, ⟨168, true, (4661/31250)⟩, ⟨367, true, (53277/500000)⟩, ⟨257, true, (25607/250000)⟩, ⟨569, true, (60063/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨45, true, (169251/500000)⟩, ⟨34, true, (192229/500000)⟩, ⟨25, true, (337143/1000000)⟩, ⟨24, true, (375269/1000000)⟩, ⟨168, true, (4661/31250)⟩, ⟨367, true, (53277/500000)⟩, ⟨257, true, (25607/250000)⟩, ⟨569, true, (60063/500000)⟩, ⟨246, true, (138591/1000000)⟩, ⟨167, true, (173801/1000000)⟩, ⟨17, true, (259759/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨149, true, (12389/125000)⟩, ⟨126, true, (27027/250000)⟩, ⟨129, true, (9751/100000)⟩, ⟨347, true, (126579/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (12939/125000)⟩, ⟨148, false, (43498632461/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨125, false, (829562491709/1000000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨14, false, (150119/200000)⟩, ⟨45, false, (669112260333/1000000000000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2687213706399/11000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (32328928279/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 18, 22, 25, 27, 32, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 57, 58, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 75, 78, 79, 81, 83, 85, 87, 88, 91, 93, 94, 95, 98, 99, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [57, 10, 36], ⟨14, true, (445759/1000000)⟩⟩, ⟨.polynomial 32, [51, 49, 8], ⟨259, true, (153063/500000)⟩⟩, ⟨.polynomial 33, [15, 51, 11], ⟨127, true, (374909/1000000)⟩⟩, ⟨.polynomial 34, [18, 47, 42], ⟨345, true, (312579/1000000)⟩⟩, ⟨.polynomial 35, [47, 9, 13], ⟨137, true, (74671/200000)⟩⟩, ⟨.polynomial 36, [48, 47, 9], ⟨138, true, (20947/62500)⟩⟩, ⟨.polynomial 37, [5, 32], ⟨15, true, (154201/1000000)⟩⟩, ⟨.polynomial 38, [47, 28], ⟨356, true, (92/625)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (92/625)⟩, ⟨15, true, (154201/1000000)⟩, ⟨138, true, (20947/62500)⟩, ⟨137, true, (74671/200000)⟩, ⟨345, true, (312579/1000000)⟩, ⟨127, true, (374909/1000000)⟩, ⟨259, true, (153063/500000)⟩, ⟨14, true, (445759/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [24], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 40, [2], ⟨13, true, (154201/1000000)⟩⟩, ⟨.polynomial 41, [51], ⟨134, false, (174137/200000)⟩⟩, ⟨.polynomial 41, [58], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 42, [8], ⟨135, false, (687421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [42, 21, 24, 74, 71, 66, 59], ⟨368, true, (130359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [41, 0, 69, 73, 13, 61, 49], ⟨146, true, (384953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [42, 1, 70, 74, 72, 30, 49], ⟨467, true, (24621/250000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (24621/250000)⟩, ⟨146, true, (384953/1000000)⟩, ⟨368, true, (130359/1000000)⟩, ⟨135, false, (687421/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (174137/200000)⟩, ⟨13, true, (154201/1000000)⟩, ⟨123, true, (21567/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [43, 2, 71, 75, 9, 61, 49], ⟨156, true, (57031/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [44, 3, 72, 76, 27, 12, 47], ⟨167, true, (176963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [43, 54, 28, 75, 21, 70], ⟨247, true, (33121/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [44, 55, 29, 76, 81, 43], ⟨127, false, (646039/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [45, 56, 30, 77, 21, 67], ⟨347, true, (66811/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [46, 57, 31, 78, 79, 67, 15], ⟨378, true, (2282/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [46, 7, 35, 30, 46], ⟨126, false, (70129/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [47, 8, 36, 31, 46, 37], ⟨269, false, (336009/1000000)⟩⟩]
def state6 : List Endpoint := [⟨269, false, (336009/1000000)⟩, ⟨126, false, (70129/200000)⟩, ⟨378, true, (2282/15625)⟩, ⟨347, true, (66811/500000)⟩, ⟨127, false, (646039/1000000)⟩, ⟨247, true, (33121/250000)⟩, ⟨167, true, (176963/1000000)⟩, ⟨156, true, (57031/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [48, 9, 37, 32, 75, 36], ⟨469, true, (321319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 10, 38, 33, 23, 62, 57], ⟨569, true, (186851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 62, 23, 7, 24, 63, 58], ⟨579, true, (115673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 2, 75, 35, 89, 26, 83], ⟨16, true, (3261/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [50, 11, 41, 78, 44, 24, 75], ⟨346, true, (20023/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [9, 11, 78, 42, 82, 23, 7], ⟨368, true, (27347/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [51, 69, 74, 9, 90, 30], ⟨57, true, (163953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 70, 75, 10, 85, 39, 81], ⟨267, true, (101773/1000000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (101773/1000000)⟩, ⟨57, true, (163953/1000000)⟩, ⟨368, true, (27347/200000)⟩, ⟨346, true, (20023/100000)⟩, ⟨16, true, (3261/25000)⟩, ⟨579, true, (115673/1000000)⟩, ⟨569, true, (186851/1000000)⟩, ⟨469, true, (321319/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [21, 17, 75, 3, 23, 84], ⟨126, true, (30451/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [22, 18, 76, 4, 22], ⟨346, false, (98183/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [23, 19, 77, 5, 30, 21], ⟨356, false, (138341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [24, 20, 78, 6, 80, 76], ⟨156, true, (9691/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [23, 0, 79, 28, 99, 38, 98], ⟨26, true, (126029/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [24, 1, 80, 29, 97, 27], ⟨36, true, (20497/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [25, 2, 81, 30, 59, 26], ⟨456, false, (379927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [26, 3, 82, 31, 28, 80], ⟨146, false, (274477/500000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (274477/500000)⟩, ⟨456, false, (379927/1000000)⟩, ⟨36, true, (20497/200000)⟩, ⟨26, true, (126029/1000000)⟩, ⟨156, true, (9691/40000)⟩, ⟨356, false, (138341/500000)⟩, ⟨346, false, (98183/250000)⟩, ⟨126, true, (30451/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [27, 4, 83, 32, 86, 78, 75], ⟨468, true, (33207/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [28, 5, 84, 33, 28], ⟨156, false, (447221/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 24, 26, 78, 94, 50], ⟨247, true, (9249/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [3, 25, 27, 79, 67, 20], ⟨127, false, (314331/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [4, 26, 28, 80, 67, 58, 20], ⟨279, false, (24401/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 27, 29, 81, 92, 16], ⟨347, true, (158427/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [64, 76, 80, 82, 57, 18, 101], ⟨67, true, (52387/500000)⟩⟩, ⟨.polynomial 43, [10, 58, 55], ⟨24, true, (204149/500000)⟩⟩]
def state9 : List Endpoint := [⟨24, true, (204149/500000)⟩, ⟨67, true, (52387/500000)⟩, ⟨347, true, (158427/1000000)⟩, ⟨279, false, (24401/40000)⟩, ⟨127, false, (314331/500000)⟩, ⟨247, true, (9249/62500)⟩, ⟨156, false, (447221/1000000)⟩, ⟨468, true, (33207/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨24, true, (204149/500000)⟩, ⟨67, true, (52387/500000)⟩, ⟨347, true, (158427/1000000)⟩, ⟨279, false, (24401/40000)⟩, ⟨127, false, (314331/500000)⟩, ⟨247, true, (9249/62500)⟩, ⟨156, false, (447221/1000000)⟩, ⟨468, true, (33207/250000)⟩, ⟨146, false, (274477/500000)⟩, ⟨456, false, (379927/1000000)⟩, ⟨36, true, (20497/200000)⟩, ⟨26, true, (126029/1000000)⟩, ⟨356, false, (138341/500000)⟩, ⟨346, false, (98183/250000)⟩, ⟨126, true, (30451/250000)⟩, ⟨267, true, (101773/1000000)⟩, ⟨57, true, (163953/1000000)⟩, ⟨368, true, (27347/200000)⟩, ⟨346, true, (20023/100000)⟩, ⟨16, true, (3261/25000)⟩, ⟨579, true, (115673/1000000)⟩, ⟨569, true, (186851/1000000)⟩, ⟨467, true, (24621/250000)⟩, ⟨146, true, (384953/1000000)⟩, ⟨135, false, (687421/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (174137/200000)⟩, ⟨13, true, (154201/1000000)⟩, ⟨356, true, (92/625)⟩, ⟨14, true, (445759/1000000)⟩, ⟨168, true, (4661/31250)⟩, ⟨257, true, (25607/250000)⟩, ⟨149, true, (12389/125000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (12939/125000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨14, false, (150119/200000)⟩, ⟨45, false, (669112260333/1000000000000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2687213706399/11000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32328928279/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 32, 33, 35, 36, 37, 38, 40, 47, 52, 54, 60, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 108, 110, 111] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 44, [11, 1, 15], ⟨27, true, (10393/31250)⟩⟩, ⟨.polynomial 45, [69, 17, 54], ⟨45, true, (349953/1000000)⟩⟩, ⟨.polynomial 46, [7, 33, 55], ⟨245, true, (85853/250000)⟩⟩, ⟨.polynomial 47, [64, 63, 24], ⟨259, true, (372851/1000000)⟩⟩, ⟨.polynomial 1, [6, 60, 57], ⟨345, true, (344427/1000000)⟩⟩, ⟨.polynomial 48, [60, 22, 35], ⟨138, true, (378887/1000000)⟩⟩, ⟨.polynomial 49, [59, 28, 51], ⟨456, true, (71121/250000)⟩⟩, ⟨.polynomial 2, [78, 70, 77, 40, 51], ⟨123, true, (108073/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (108073/1000000)⟩, ⟨456, true, (71121/250000)⟩, ⟨138, true, (378887/1000000)⟩, ⟨345, true, (344427/1000000)⟩, ⟨259, true, (372851/1000000)⟩, ⟨245, true, (85853/250000)⟩, ⟨45, true, (349953/1000000)⟩, ⟨27, true, (10393/31250)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [79, 70, 42, 41, 52], ⟨239, true, (27429/250000)⟩⟩, ⟨.polynomial 50, [72, 24, 14, 23, 13], ⟨246, true, (70511/500000)⟩⟩, ⟨.polynomial 51, [43, 38, 75, 5, 23], ⟨235, true, (60989/500000)⟩⟩, ⟨.polynomial 6, [3, 69, 75, 70, 46], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 52, [7, 6, 70, 69, 38], ⟨358, true, (102537/500000)⟩⟩, ⟨.polynomial 53, [76, 35, 3, 63, 21], ⟨247, true, (37099/250000)⟩⟩, ⟨.polynomial 10, [83, 67, 12, 70, 51], ⟨57, true, (41539/250000)⟩⟩, ⟨.polynomial 54, [42, 47, 82, 74, 55], ⟨139, true, (106349/1000000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (106349/1000000)⟩, ⟨57, true, (41539/250000)⟩, ⟨247, true, (37099/250000)⟩, ⟨358, true, (102537/500000)⟩, ⟨234, true, (21621/200000)⟩, ⟨235, true, (60989/500000)⟩, ⟨246, true, (70511/500000)⟩, ⟨239, true, (27429/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 55, [75, 62, 0, 70, 40], ⟨149, true, (14237/125000)⟩⟩, ⟨.polynomial 56, [82, 10, 78, 35, 29], ⟨246, true, (40731/250000)⟩⟩, ⟨.polynomial 57, [83, 41, 0, 73, 31], ⟨126, true, (64869/500000)⟩⟩, ⟨.polynomial 16, [78, 85, 68, 29, 77, 38, 54], ⟨46, true, (152559/1000000)⟩⟩, ⟨.polynomial 58, [67, 85, 14, 81, 7, 1, 44], ⟨268, true, (30753/250000)⟩⟩, ⟨.polynomial 19, [50, 77, 71, 90, 89, 78, 58], ⟨17, true, (142017/500000)⟩⟩, ⟨.polynomial 20, [45, 78, 44, 79, 72, 50, 59], ⟨167, true, (207713/1000000)⟩⟩, ⟨.polynomial 21, [21, 78, 16, 50, 3, 80, 49], ⟨56, true, (178303/1000000)⟩⟩]
def state12 : List Endpoint := [⟨56, true, (178303/1000000)⟩, ⟨167, true, (207713/1000000)⟩, ⟨17, true, (142017/500000)⟩, ⟨268, true, (30753/250000)⟩, ⟨46, true, (152559/1000000)⟩, ⟨126, true, (64869/500000)⟩, ⟨246, true, (40731/250000)⟩, ⟨149, true, (14237/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [21, 79, 17, 16, 85, 83, 48], ⟨246, true, (92537/500000)⟩⟩, ⟨.polynomial 59, [25, 80, 54, 90, 95, 43, 64], ⟨36, true, (112159/1000000)⟩⟩, ⟨.polynomial 60, [83, 48, 81, 79, 54, 76, 32], ⟨347, true, (163741/1000000)⟩⟩, ⟨.polynomial 24, [15, 47, 89, 83, 18, 80, 63], ⟨257, true, (105843/1000000)⟩⟩, ⟨.polynomial 61, [51, 24, 9, 79, 3, 74, 67], ⟨569, true, (197677/1000000)⟩⟩, ⟨.polynomial 26, [92, 95, 58, 8, 99, 36, 73], ⟨168, true, (190911/1000000)⟩⟩, ⟨.polynomial 28, [41, 6, 91], ⟨25, true, (99333/250000)⟩⟩, ⟨.polynomial 62, [5, 97, 48], ⟨38, true, (170947/500000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (170947/500000)⟩, ⟨25, true, (99333/250000)⟩, ⟨168, true, (190911/1000000)⟩, ⟨569, true, (197677/1000000)⟩, ⟨257, true, (105843/1000000)⟩, ⟨347, true, (163741/1000000)⟩, ⟨36, true, (112159/1000000)⟩, ⟨246, true, (92537/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨38, true, (170947/500000)⟩, ⟨25, true, (99333/250000)⟩, ⟨168, true, (190911/1000000)⟩, ⟨569, true, (197677/1000000)⟩, ⟨257, true, (105843/1000000)⟩, ⟨347, true, (163741/1000000)⟩, ⟨36, true, (112159/1000000)⟩, ⟨246, true, (92537/500000)⟩, ⟨167, true, (207713/1000000)⟩, ⟨17, true, (142017/500000)⟩, ⟨46, true, (152559/1000000)⟩, ⟨126, true, (64869/500000)⟩, ⟨149, true, (14237/125000)⟩, ⟨57, true, (41539/250000)⟩, ⟨247, true, (37099/250000)⟩, ⟨234, true, (21621/200000)⟩, ⟨235, true, (60989/500000)⟩, ⟨456, true, (71121/250000)⟩, ⟨27, true, (10393/31250)⟩, ⟨279, false, (24401/40000)⟩, ⟨146, false, (274477/500000)⟩, ⟨456, false, (379927/1000000)⟩, ⟨26, true, (126029/1000000)⟩, ⟨267, true, (101773/1000000)⟩, ⟨368, true, (27347/200000)⟩, ⟨146, true, (384953/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨249, false, (10953/12500)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨14, false, (150119/200000)⟩, ⟨45, false, (669112260333/1000000000000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2687213706399/11000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 17, 18, 20, 21, 25, 31, 35, 40, 41, 43, 47, 49, 55, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [58, 13, 45], ⟨45, true, (88039/250000)⟩⟩, ⟨.polynomial 31, [59, 10, 43], ⟨14, true, (235017/500000)⟩⟩, ⟨.polynomial 63, [9, 13, 27], ⟨124, true, (139953/200000)⟩⟩, ⟨.polynomial 32, [55, 54, 6], ⟨259, true, (383677/1000000)⟩⟩, ⟨.polynomial 33, [15, 27, 12], ⟨127, true, (54903/125000)⟩⟩, ⟨.polynomial 34, [10, 52, 50], ⟨345, true, (349741/1000000)⟩⟩, ⟨.polynomial 36, [52, 30, 8], ⟨138, true, (210323/500000)⟩⟩, ⟨.polynomial 64, [25, 26], ⟨29, true, (134257/1000000)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (134257/1000000)⟩, ⟨138, true, (210323/500000)⟩, ⟨345, true, (349741/1000000)⟩, ⟨127, true, (54903/125000)⟩, ⟨259, true, (383677/1000000)⟩, ⟨124, true, (139953/200000)⟩, ⟨14, true, (235017/500000)⟩, ⟨45, true, (88039/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [6, 41], ⟨15, true, (162599/1000000)⟩⟩, ⟨.polynomial 38, [26, 38], ⟨356, true, (150093/1000000)⟩⟩, ⟨.polynomial 65, [4, 31], ⟨346, true, (54963/250000)⟩⟩, ⟨.polynomial 66, [28, 31], ⟨145, true, (65913/500000)⟩⟩, ⟨.polynomial 40, [3], ⟨13, true, (162599/1000000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (434087/500000)⟩⟩, ⟨.polynomial 42, [8], ⟨135, false, (650259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 22, 25, 37, 15, 69, 64], ⟨368, true, (159759/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (159759/1000000)⟩, ⟨135, false, (650259/1000000)⟩, ⟨134, false, (434087/500000)⟩, ⟨13, true, (162599/1000000)⟩, ⟨145, true, (65913/500000)⟩, ⟨346, true, (54963/250000)⟩, ⟨356, true, (150093/1000000)⟩, ⟨15, true, (162599/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 0, 72, 22, 14, 66, 57], ⟨146, true, (200187/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 1, 73, 23, 75, 22, 57], ⟨467, true, (104553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [49, 1, 29, 25, 49], ⟨126, false, (288741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 2, 30, 26, 73, 68, 12], ⟨368, true, (32473/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [51, 3, 31, 27, 73, 32], ⟨469, true, (341961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 63, 16, 35, 17, 64, 59], ⟨579, true, (123923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [52, 1, 73, 29, 82, 20, 79], ⟨16, true, (16627/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [52, 68, 70, 28, 82, 22], ⟨57, true, (8329/50000)⟩⟩]
def state16 : List Endpoint := [⟨57, true, (8329/50000)⟩, ⟨16, true, (16627/125000)⟩, ⟨579, true, (123923/1000000)⟩, ⟨469, true, (341961/1000000)⟩, ⟨368, true, (32473/200000)⟩, ⟨126, false, (288741/1000000)⟩, ⟨467, true, (104553/1000000)⟩, ⟨146, true, (200187/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [53, 69, 71, 29, 79, 31, 76], ⟨267, true, (55359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [11, 8, 71, 14, 40, 56], ⟨246, false, (163771/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 9, 72, 15, 12], ⟨346, false, (937/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [13, 10, 73, 16, 21, 12], ⟨356, false, (12163/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [14, 11, 74, 17, 76, 16], ⟨156, true, (252423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 0, 75, 19, 90, 30, 89], ⟨26, true, (5461/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 1, 76, 20, 59, 56], ⟨456, false, (23327/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 2, 77, 21, 17, 19], ⟨146, false, (262381/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, false, (262381/500000)⟩, ⟨456, false, (23327/62500)⟩, ⟨26, true, (5461/40000)⟩, ⟨156, true, (252423/1000000)⟩, ⟨356, false, (12163/50000)⟩, ⟨346, false, (937/2500)⟩, ⟨246, false, (163771/500000)⟩, ⟨267, true, (55359/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 3, 78, 22, 81, 76, 73], ⟨468, true, (33983/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 4, 79, 23, 18], ⟨156, false, (203583/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 71, 16, 79, 49, 50, 89], ⟨237, true, (104881/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 43, 17, 77, 32, 42], ⟨247, true, (172219/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [4, 44, 18, 78, 67, 17], ⟨127, false, (298131/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 45, 19, 79, 87, 26], ⟨347, true, (88617/500000)⟩⟩, ⟨.polynomial 43, [8, 48, 45], ⟨24, true, (237079/500000)⟩⟩, ⟨.polynomial 45, [97, 15, 84], ⟨45, true, (17629/50000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (17629/50000)⟩, ⟨24, true, (237079/500000)⟩, ⟨347, true, (88617/500000)⟩, ⟨127, false, (298131/500000)⟩, ⟨247, true, (172219/1000000)⟩, ⟨237, true, (104881/1000000)⟩, ⟨156, false, (203583/500000)⟩, ⟨468, true, (33983/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨45, true, (17629/50000)⟩, ⟨24, true, (237079/500000)⟩, ⟨347, true, (88617/500000)⟩, ⟨127, false, (298131/500000)⟩, ⟨247, true, (172219/1000000)⟩, ⟨237, true, (104881/1000000)⟩, ⟨156, false, (203583/500000)⟩, ⟨468, true, (33983/250000)⟩, ⟨146, false, (262381/500000)⟩, ⟨26, true, (5461/40000)⟩, ⟨356, false, (12163/50000)⟩, ⟨346, false, (937/2500)⟩, ⟨246, false, (163771/500000)⟩, ⟨267, true, (55359/500000)⟩, ⟨16, true, (16627/125000)⟩, ⟨579, true, (123923/1000000)⟩, ⟨368, true, (32473/200000)⟩, ⟨467, true, (104553/1000000)⟩, ⟨146, true, (200187/500000)⟩, ⟨135, false, (650259/1000000)⟩, ⟨134, false, (434087/500000)⟩, ⟨13, true, (162599/1000000)⟩, ⟨145, true, (65913/500000)⟩, ⟨346, true, (54963/250000)⟩, ⟨356, true, (150093/1000000)⟩, ⟨29, true, (134257/1000000)⟩, ⟨14, true, (235017/500000)⟩, ⟨168, true, (190911/1000000)⟩, ⟨257, true, (105843/1000000)⟩, ⟨36, true, (112159/1000000)⟩, ⟨246, true, (92537/500000)⟩, ⟨167, true, (207713/1000000)⟩, ⟨126, true, (64869/500000)⟩, ⟨149, true, (14237/125000)⟩, ⟨234, true, (21621/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨14, false, (150119/200000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2687213706399/11000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 20, 22, 23, 25, 26, 27, 28, 29, 30, 32, 38, 42, 44, 46, 47, 48, 51, 52, 55, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [4, 28, 50], ⟨245, true, (185531/500000)⟩⟩, ⟨.polynomial 67, [31, 33, 19], ⟨124, true, (357593/500000)⟩⟩, ⟨.polynomial 1, [4, 54, 52], ⟨345, true, (181617/500000)⟩⟩, ⟨.polynomial 68, [26, 54, 21], ⟨134, true, (356613/500000)⟩⟩, ⟨.polynomial 48, [55, 20, 31], ⟨138, true, (111569/250000)⟩⟩, ⟨.polynomial 49, [55, 22, 48], ⟨456, true, (290553/1000000)⟩⟩, ⟨.polynomial 69, [54, 23, 37], ⟨146, true, (202633/500000)⟩⟩, ⟨.polynomial 2, [71, 5, 70, 41, 49], ⟨123, true, (22193/200000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (22193/200000)⟩, ⟨146, true, (202633/500000)⟩, ⟨456, true, (290553/1000000)⟩, ⟨138, true, (111569/250000)⟩, ⟨134, true, (356613/500000)⟩, ⟨345, true, (181617/500000)⟩, ⟨124, true, (357593/500000)⟩, ⟨245, true, (185531/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 3, [72, 64, 33, 42, 50], ⟨239, true, (114573/1000000)⟩⟩, ⟨.polynomial 70, [43, 64, 67, 8, 21], ⟨235, true, (136051/1000000)⟩⟩, ⟨.polynomial 6, [2, 64, 67, 6, 45], ⟨234, true, (55543/500000)⟩⟩, ⟨.polynomial 52, [8, 6, 65, 64, 31], ⟨358, true, (24207/100000)⟩⟩, ⟨.polynomial 53, [10, 29, 42, 60, 20], ⟨247, true, (43823/250000)⟩⟩, ⟨.polynomial 54, [34, 46, 73, 9, 52], ⟨139, true, (56521/500000)⟩⟩, ⟨.polynomial 55, [10, 58, 0, 36, 33], ⟨149, true, (62461/500000)⟩⟩, ⟨.polynomial 56, [73, 9, 70, 38, 25], ⟨246, true, (195131/1000000)⟩⟩]
def state20 : List Endpoint := [⟨246, true, (195131/1000000)⟩, ⟨149, true, (62461/500000)⟩, ⟨139, true, (56521/500000)⟩, ⟨247, true, (43823/250000)⟩, ⟨358, true, (24207/100000)⟩, ⟨234, true, (55543/500000)⟩, ⟨235, true, (136051/1000000)⟩, ⟨239, true, (114573/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [74, 9, 0, 67, 27], ⟨126, true, (148977/1000000)⟩⟩, ⟨.polynomial 16, [13, 76, 64, 46, 71, 31, 52], ⟨46, true, (159409/1000000)⟩⟩, ⟨.polynomial 58, [63, 76, 13, 73, 6, 1, 37], ⟨268, true, (9639/62500)⟩⟩, ⟨.polynomial 18, [15, 32, 12, 24, 70, 6, 22], ⟨346, true, (115531/500000)⟩⟩, ⟨.polynomial 19, [46, 72, 68, 82, 81, 73, 57], ⟨17, true, (144353/500000)⟩⟩, ⟨.polynomial 20, [14, 73, 38, 74, 69, 45, 58], ⟨167, true, (54667/250000)⟩⟩, ⟨.polynomial 21, [22, 73, 16, 43, 4, 75, 42], ⟨56, true, (93533/500000)⟩⟩, ⟨.polynomial 22, [22, 74, 17, 15, 78, 19, 42], ⟨246, true, (12791/62500)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (12791/62500)⟩, ⟨56, true, (93533/500000)⟩, ⟨167, true, (54667/250000)⟩, ⟨17, true, (144353/500000)⟩, ⟨346, true, (115531/500000)⟩, ⟨268, true, (9639/62500)⟩, ⟨46, true, (159409/1000000)⟩, ⟨126, true, (148977/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨246, true, (12791/62500)⟩, ⟨56, true, (93533/500000)⟩, ⟨167, true, (54667/250000)⟩, ⟨17, true, (144353/500000)⟩, ⟨346, true, (115531/500000)⟩, ⟨268, true, (9639/62500)⟩, ⟨46, true, (159409/1000000)⟩, ⟨126, true, (148977/1000000)⟩, ⟨149, true, (62461/500000)⟩, ⟨234, true, (55543/500000)⟩, ⟨235, true, (136051/1000000)⟩, ⟨239, true, (114573/1000000)⟩, ⟨146, true, (202633/500000)⟩, ⟨456, true, (290553/1000000)⟩, ⟨138, true, (111569/250000)⟩, ⟨134, true, (356613/500000)⟩, ⟨124, true, (357593/500000)⟩, ⟨24, true, (237079/500000)⟩, ⟨127, false, (298131/500000)⟩, ⟨156, false, (203583/500000)⟩, ⟨468, true, (33983/250000)⟩, ⟨26, true, (5461/40000)⟩, ⟨267, true, (55359/500000)⟩, ⟨579, true, (123923/1000000)⟩, ⟨467, true, (104553/1000000)⟩, ⟨145, true, (65913/500000)⟩, ⟨14, true, (235017/500000)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨14, false, (150119/200000)⟩, ⟨38, false, (3131877486139/5500000000000)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 17, 18, 19, 20, 22, 25, 27, 30, 31, 33, 37, 39, 41, 46, 50, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [17, 40, 26, 47, 51, 4, 29], ⟨36, true, (31257/250000)⟩⟩, ⟨.polynomial 71, [13, 47, 8, 44, 1, 15, 30], ⟨368, true, (2043/12500)⟩⟩, ⟨.polynomial 72, [12, 14, 46, 17, 49, 27, 31], ⟨356, true, (38243/250000)⟩⟩, ⟨.polynomial 60, [45, 27, 43, 42, 0, 40, 22], ⟨347, true, (18887/100000)⟩⟩, ⟨.polynomial 24, [13, 27, 49, 45, 15, 43, 31], ⟨257, true, (107921/1000000)⟩⟩, ⟨.polynomial 26, [21, 53, 31, 10, 56, 25, 38], ⟨168, true, (109887/500000)⟩⟩, ⟨.polynomial 28, [27, 7, 50], ⟨25, true, (416591/1000000)⟩⟩, ⟨.polynomial 62, [6, 55, 5], ⟨38, true, (95367/250000)⟩⟩]
def state22 : List Endpoint := [⟨38, true, (95367/250000)⟩, ⟨25, true, (416591/1000000)⟩, ⟨168, true, (109887/500000)⟩, ⟨257, true, (107921/1000000)⟩, ⟨347, true, (18887/100000)⟩, ⟨356, true, (38243/250000)⟩, ⟨368, true, (2043/12500)⟩, ⟨36, true, (31257/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [57, 11, 45], ⟨14, true, (237353/500000)⟩⟩, ⟨.polynomial 63, [9, 16, 21], ⟨124, true, (758899/1000000)⟩⟩, ⟨.polynomial 63, [39, 10, 17], ⟨146, false, (130139/250000)⟩⟩, ⟨.polynomial 34, [7, 52, 50], ⟨345, true, (37487/100000)⟩⟩, ⟨.polynomial 73, [16, 52, 24], ⟨134, true, (45583/62500)⟩⟩, ⟨.polynomial 36, [53, 11, 7], ⟨138, true, (238107/500000)⟩⟩, ⟨.polynomial 74, [51, 38, 16], ⟨146, true, (416221/1000000)⟩⟩, ⟨.polynomial 38, [28, 43], ⟨356, true, (30659/200000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (30659/200000)⟩, ⟨146, true, (416221/1000000)⟩, ⟨138, true, (238107/500000)⟩, ⟨134, true, (45583/62500)⟩, ⟨345, true, (37487/100000)⟩, ⟨146, false, (130139/250000)⟩, ⟨124, true, (758899/1000000)⟩, ⟨14, true, (237353/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [29, 5], ⟨145, true, (8919/62500)⟩⟩, ⟨.polynomial 41, [0], ⟨134, false, (53581/62500)⟩⟩, ⟨.polynomial 42, [6], ⟨135, false, (62513/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [52, 19, 25, 40, 11, 65, 62], ⟨368, true, (558/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 0, 68, 19, 69, 16, 55], ⟨467, true, (108657/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [51, 58, 24, 70, 13, 64, 7], ⟨378, true, (88111/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [40, 24, 44, 29, 31, 9, 18], ⟨346, true, (245319/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [41, 25, 45, 30, 69, 9, 1], ⟨368, true, (3699/20000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (3699/20000)⟩, ⟨346, true, (245319/1000000)⟩, ⟨378, true, (88111/500000)⟩, ⟨467, true, (108657/1000000)⟩, ⟨368, true, (558/3125)⟩, ⟨135, false, (62513/100000)⟩, ⟨134, false, (53581/62500)⟩, ⟨145, true, (8919/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨368, true, (3699/20000)⟩, ⟨346, true, (245319/1000000)⟩, ⟨467, true, (108657/1000000)⟩, ⟨135, false, (62513/100000)⟩, ⟨134, false, (53581/62500)⟩, ⟨145, true, (8919/62500)⟩, ⟨356, true, (30659/200000)⟩, ⟨146, true, (416221/1000000)⟩, ⟨134, true, (45583/62500)⟩, ⟨345, true, (37487/100000)⟩, ⟨124, true, (758899/1000000)⟩, ⟨14, true, (237353/500000)⟩, ⟨25, true, (416591/1000000)⟩, ⟨168, true, (109887/500000)⟩, ⟨257, true, (107921/1000000)⟩, ⟨347, true, (18887/100000)⟩, ⟨246, true, (12791/62500)⟩, ⟨167, true, (54667/250000)⟩, ⟨149, true, (62461/500000)⟩, ⟨234, true, (55543/500000)⟩, ⟨349, false, (12880219069/15625000000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨567, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 3, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 20, 24, 26, 32, 33, 51, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [21, 29, 31, 15, 35, 16, 34], ⟨267, true, (114487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [5, 8, 31, 2, 20, 23], ⟨246, false, (301001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [6, 9, 32, 3, 6], ⟨346, false, (13923/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 10, 33, 4, 12, 6], ⟨356, false, (213147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [8, 11, 34, 5, 36, 9], ⟨156, true, (133179/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [8, 0, 35, 11, 45, 17, 44], ⟨26, true, (7057/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [9, 1, 36, 12, 10, 11], ⟨146, false, (4983/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 24, 9, 34, 17, 23], ⟨247, true, (203677/1000000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (203677/1000000)⟩, ⟨146, false, (4983/10000)⟩, ⟨26, true, (7057/50000)⟩, ⟨156, true, (133179/500000)⟩, ⟨356, false, (213147/1000000)⟩, ⟨346, false, (13923/40000)⟩, ⟨246, false, (301001/1000000)⟩, ⟨267, true, (114487/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 25, 10, 35, 16, 9], ⟨347, true, (102409/500000)⟩⟩, ⟨.polynomial 46, [1, 23, 38], ⟨245, true, (202299/500000)⟩⟩, ⟨.polynomial 1, [1, 41, 39], ⟨345, true, (195409/500000)⟩⟩, ⟨.polynomial 68, [12, 41, 18], ⟨134, true, (37727/50000)⟩⟩, ⟨.polynomial 48, [42, 12, 25], ⟨138, true, (124431/250000)⟩⟩, ⟨.polynomial 49, [42, 15, 37], ⟨456, true, (294657/1000000)⟩⟩, ⟨.polynomial 69, [41, 16, 31], ⟨146, true, (16813/40000)⟩⟩, ⟨.polynomial 70, [34, 49, 50, 5, 13], ⟨235, true, (15933/100000)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (15933/100000)⟩, ⟨146, true, (16813/40000)⟩, ⟨456, true, (294657/1000000)⟩, ⟨138, true, (124431/250000)⟩, ⟨134, true, (37727/50000)⟩, ⟨345, true, (195409/500000)⟩, ⟨245, true, (202299/500000)⟩, ⟨347, true, (102409/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [5, 3, 49, 48, 20], ⟨358, true, (141477/500000)⟩⟩, ⟨.polynomial 75, [6, 35, 5, 45, 37], ⟨145, true, (144351/1000000)⟩⟩, ⟨.polynomial 76, [6, 20, 19, 45, 11], ⟨347, true, (52579/250000)⟩⟩, ⟨.polynomial 77, [51, 45, 6, 1, 23], ⟨158, true, (251973/1000000)⟩⟩, ⟨.polynomial 56, [55, 6, 54, 21, 16], ⟨246, true, (235601/1000000)⟩⟩, ⟨.polynomial 57, [56, 6, 0, 51, 18], ⟨126, true, (43813/250000)⟩⟩, ⟨.polynomial 78, [11, 0, 4, 57, 10, 56, 25], ⟨246, true, (24329/100000)⟩⟩, ⟨.polynomial 58, [3, 58, 10, 57, 6, 1, 26], ⟨268, true, (23857/125000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (23857/125000)⟩, ⟨246, true, (24329/100000)⟩, ⟨126, true, (43813/250000)⟩, ⟨246, true, (235601/1000000)⟩, ⟨158, true, (251973/1000000)⟩, ⟨347, true, (52579/250000)⟩, ⟨145, true, (144351/1000000)⟩, ⟨358, true, (141477/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨268, true, (23857/125000)⟩, ⟨246, true, (24329/100000)⟩, ⟨126, true, (43813/250000)⟩, ⟨347, true, (52579/250000)⟩, ⟨235, true, (15933/100000)⟩, ⟨146, true, (16813/40000)⟩, ⟨26, true, (7057/50000)⟩, ⟨356, false, (213147/1000000)⟩, ⟨267, true, (114487/1000000)⟩, ⟨467, true, (108657/1000000)⟩, ⟨14, true, (237353/500000)⟩, ⟨345, false, (96652887859/200000000000)⟩, ⟨124, false, (170739931/195312500)⟩, ⟨28, false, (382120634579/687500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (103347112141/200000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (51346252979/100000000000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 5, 8, 9, 18, 20, 23, 26, 35, 45, 46, 47, 49, 50, 51, 53, 55, 56, 58, 59, 60, 61, 62] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 19, [10, 18, 16, 24, 23, 19, 11], ⟨17, true, (57921/200000)⟩⟩, ⟨.polynomial 79, [5, 10, 21, 4, 22, 18, 8], ⟨247, true, (53391/250000)⟩⟩, ⟨.polynomial 31, [25, 1, 18], ⟨14, true, (95121/200000)⟩⟩, ⟨.polynomial 63, [4, 5, 8], ⟨124, true, (838867/1000000)⟩⟩, ⟨.polynomial 63, [16, 5, 6], ⟨146, false, (455647/1000000)⟩⟩, ⟨.polynomial 74, [0, 21, 14], ⟨167, false, (25399/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [19, 6, 28, 12, 3, 2, 21], ⟨146, true, (440189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [20, 7, 29, 13, 30, 5, 21], ⟨467, true, (113173/1000000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (113173/1000000)⟩, ⟨146, true, (440189/1000000)⟩, ⟨167, false, (25399/100000)⟩, ⟨146, false, (455647/1000000)⟩, ⟨124, true, (838867/1000000)⟩, ⟨14, true, (95121/200000)⟩, ⟨247, true, (53391/250000)⟩, ⟨17, true, (57921/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨124, false, (170739931/195312500)⟩, ⟨146, true, (440189/1000000)⟩, ⟨126, true, (43813/250000)⟩, ⟨246, true, (24329/100000)⟩, ⟨267, true, (114487/1000000)⟩, ⟨467, true, (113173/1000000)⟩, ⟨167, false, (25399/100000)⟩]
def zeroTest : BaryTest := ⟨(2,4,1),6,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-2819030404117/546367779200000) := by decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS hCFQ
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate28 (⟨124, false, (170739931/195312500)⟩) (by decide +kernel), hstate28 (⟨146, true, (440189/1000000)⟩) (by decide +kernel), hstate28 (⟨126, true, (43813/250000)⟩) (by decide +kernel), hstate28 (⟨246, true, (24329/100000)⟩) (by decide +kernel), hstate28 (⟨267, true, (114487/1000000)⟩) (by decide +kernel), hstate28 (⟨467, true, (113173/1000000)⟩) (by decide +kernel), hstate28 (⟨167, false, (25399/100000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc  hEHP hEHQ hAEP hAPR hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmpppm
