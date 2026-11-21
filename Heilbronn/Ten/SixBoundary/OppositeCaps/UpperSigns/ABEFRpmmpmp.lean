module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpm

/-! The scalar contradiction of the AB/EF route Rpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (0,4,6) false, Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,9) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2253708223121/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-75021436733/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((319901/5500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1642918863813/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (5,6,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (6,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,0,4) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb9 := (Bracket.fact (6,2,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,2,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,8,5) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb14 := (Bracket.fact (7,8,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb15 := (Bracket.fact (7,8,1) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,0) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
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
  have hf18 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 9 0 true
            [(1,[0, 12]), (-1,[0, 1]), (1,[1, 13])] ((31657/55000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 9) (W 0) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb19 := (Bracket.fact (2,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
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

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (1,6,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (279/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,9), true, (19290539353/94909375000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (19290539353/94909375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-19290539353/94909375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,2,3,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 5 7 3 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (3,7,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def terms : SignedPoly := earSupportTerms (3,5,9,6,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 0 6 3 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,6,2) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 5 9 6 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,6) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel false (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 63, 35], ⟨areaIndex (0,3,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [10, 50, 36], ⟨areaIndex (2,3,7), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [3, 31, 29], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [78, 67, 76, 73, 19], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [79, 66, 78, 73, 17], ⟨areaIndex (0,2,8), true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [78, 67, 0, 69, 21], ⟨areaIndex (0,1,8), true, (107453/1000000)⟩⟩, ⟨.polynomial 6, [81, 53, 77, 61, 22], ⟨areaIndex (2,3,9), true, (125347/1000000)⟩⟩, ⟨.polynomial 7, [82, 44, 3, 62, 20], ⟨areaIndex (2,3,1), true, (107401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,1), true, (107401/1000000)⟩, ⟨areaIndex (2,3,9), true, (125347/1000000)⟩, ⟨areaIndex (0,1,8), true, (107453/1000000)⟩, ⟨areaIndex (0,2,8), true, (103239/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩, ⟨areaIndex (2,3,7), false, (566989/1000000)⟩, ⟨areaIndex (0,3,7), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 42, 78, 61, 17], ⟨areaIndex (0,3,8), true, (243/2500)⟩⟩, ⟨.polynomial 9, [79, 41, 5, 45, 13], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 10, [2, 44, 63, 47, 19], ⟨areaIndex (3,1,8), true, (98979/1000000)⟩⟩, ⟨.polynomial 11, [52, 43, 51, 47, 15], ⟨areaIndex (3,4,6), true, (74101/500000)⟩⟩, ⟨.polynomial 12, [86, 47, 82, 61, 21], ⟨areaIndex (0,5,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [63, 48, 62, 50, 22], ⟨areaIndex (5,1,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 14, [10, 38, 73, 51, 16], ⟨areaIndex (0,5,1), true, (21567/200000)⟩⟩, ⟨.polynomial 15, [6, 43, 77, 54, 26], ⟨areaIndex (3,5,8), true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,8), true, (97719/1000000)⟩, ⟨areaIndex (0,5,1), true, (21567/200000)⟩, ⟨areaIndex (5,1,7), true, (120173/1000000)⟩, ⟨areaIndex (0,5,7), true, (120173/1000000)⟩, ⟨areaIndex (3,4,6), true, (74101/500000)⟩, ⟨areaIndex (3,1,8), true, (98979/1000000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (0,3,8), true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 40, 60, 49, 18], ⟨areaIndex (2,5,9), true, (129707/1000000)⟩⟩, ⟨.polynomial 17, [39, 92, 59, 87, 0, 7, 29], ⟨areaIndex (2,5,6), true, (103799/1000000)⟩⟩, ⟨.polynomial 18, [55, 76, 50, 5, 54, 78, 17], ⟨areaIndex (5,1,6), true, (29447/200000)⟩⟩, ⟨.polynomial 19, [85, 67, 76, 71, 84, 1, 35], ⟨areaIndex (4,6,8), true, (117179/1000000)⟩⟩, ⟨.polynomial 20, [57, 62, 44, 74, 53, 66, 22], ⟨areaIndex (2,5,6), true, (71839/500000)⟩⟩, ⟨.polynomial 21, [88, 57, 82, 62, 87, 58, 34], ⟨areaIndex (4,1,6), true, (14543/125000)⟩⟩, ⟨.polynomial 22, [73, 57, 49, 77, 67, 63, 26], ⟨areaIndex (2,4,7), true, (113949/1000000)⟩⟩, ⟨.polynomial 23, [91, 55, 53, 19, 89, 60, 28], ⟨areaIndex (0,5,6), true, (34251/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,5,6), true, (34251/250000)⟩, ⟨areaIndex (2,4,7), true, (113949/1000000)⟩, ⟨areaIndex (4,1,6), true, (14543/125000)⟩, ⟨areaIndex (2,5,6), true, (71839/500000)⟩, ⟨areaIndex (4,6,8), true, (117179/1000000)⟩, ⟨areaIndex (5,1,6), true, (29447/200000)⟩, ⟨areaIndex (2,5,6), true, (103799/1000000)⟩, ⟨areaIndex (2,5,9), true, (129707/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 56, 54, 16, 3, 64, 28], ⟨areaIndex (2,4,6), true, (66681/500000)⟩⟩, ⟨.polynomial 25, [80, 52, 60, 76, 74, 65, 26], ⟨areaIndex (2,3,7), true, (18223/100000)⟩⟩, ⟨.polynomial 26, [62, 53, 49, 66, 61, 4, 27], ⟨areaIndex (3,6,7), true, (132453/1000000)⟩⟩, ⟨.polynomial 27, [64, 93, 12, 15, 23, 57, 40], ⟨areaIndex (4,1,6), true, (62817/500000)⟩⟩, ⟨.polynomial 28, [13, 53, 22, 57, 90, 55, 28], ⟨areaIndex (0,4,7), true, (100751/1000000)⟩⟩, ⟨.polynomial 29, [69, 52, 1, 64, 61, 58, 26], ⟨areaIndex (3,4,6), true, (153507/1000000)⟩⟩, ⟨.polynomial 30, [67, 88, 15, 3, 26, 53, 43], ⟨areaIndex (1,6,7), true, (101187/1000000)⟩⟩, ⟨.polynomial 31, [106, 53, 86, 87, 101, 73, 47], ⟨areaIndex (3,6,9), true, (71839/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,6,9), true, (71839/500000)⟩, ⟨areaIndex (1,6,7), true, (101187/1000000)⟩, ⟨areaIndex (3,4,6), true, (153507/1000000)⟩, ⟨areaIndex (0,4,7), true, (100751/1000000)⟩, ⟨areaIndex (4,1,6), true, (62817/500000)⟩, ⟨areaIndex (3,6,7), true, (132453/1000000)⟩, ⟨areaIndex (2,3,7), true, (18223/100000)⟩, ⟨areaIndex (2,4,6), true, (66681/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [104, 98, 7], ⟨areaIndex (0,2,4), true, (159681/500000)⟩⟩, ⟨.polynomial 33, [23, 99, 3], ⟨areaIndex (0,3,4), true, (88477/250000)⟩⟩, ⟨.polynomial 34, [47, 21, 69], ⟨areaIndex (0,3,7), false, (331661/500000)⟩⟩, ⟨.polynomial 35, [25, 93, 8], ⟨areaIndex (0,3,7), true, (166427/500000)⟩⟩, ⟨.polynomial 36, [102, 93, 16], ⟨areaIndex (0,4,8), true, (303179/1000000)⟩⟩, ⟨.polynomial 37, [11, 86, 72], ⟨areaIndex (2,3,5), true, (36823/100000)⟩⟩, ⟨.polynomial 38, [15, 87, 67], ⟨areaIndex (2,4,5), true, (299949/1000000)⟩⟩, ⟨.polynomial 39, [18, 85, 20], ⟨areaIndex (2,5,1), true, (383913/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,1), true, (383913/1000000)⟩, ⟨areaIndex (2,4,5), true, (299949/1000000)⟩, ⟨areaIndex (2,3,5), true, (36823/100000)⟩, ⟨areaIndex (0,4,8), true, (303179/1000000)⟩, ⟨areaIndex (0,3,7), true, (166427/500000)⟩, ⟨areaIndex (0,3,7), false, (331661/500000)⟩, ⟨areaIndex (0,3,4), true, (88477/250000)⟩, ⟨areaIndex (0,2,4), true, (159681/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [86, 83, 9], ⟨areaIndex (2,1,7), true, (287187/1000000)⟩⟩, ⟨.polynomial 41, [73, 14, 10], ⟨areaIndex (3,1,7), true, (4083/12500)⟩⟩, ⟨.polynomial 42, [74, 10, 61], ⟨areaIndex (3,1,9), true, (164839/500000)⟩⟩, ⟨.polynomial 43, [72, 70, 29], ⟨areaIndex (4,5,1), true, (306173/1000000)⟩⟩, ⟨.polynomial 44, [6, 52], ⟨areaIndex (2,3,4), true, (119863/1000000)⟩⟩, ⟨.polynomial 45, [0], ⟨areaIndex (2,3,1), true, (119863/1000000)⟩⟩, ⟨.polynomial 46, [31], ⟨areaIndex (0,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 47, [3], ⟨areaIndex (3,4,1), false, (693827/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,1), false, (693827/1000000)⟩, ⟨areaIndex (0,3,1), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (119863/1000000)⟩, ⟨areaIndex (2,3,4), true, (119863/1000000)⟩, ⟨areaIndex (4,5,1), true, (306173/1000000)⟩, ⟨areaIndex (3,1,9), true, (164839/500000)⟩, ⟨areaIndex (3,1,7), true, (4083/12500)⟩, ⟨areaIndex (2,1,7), true, (287187/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [85], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 24, 115, 121, 109, 8, 76], ⟨areaIndex (1,6,7), true, (119173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [65, 92, 106, 122, 16, 5, 88], ⟨areaIndex (3,4,6), true, (10697/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 93, 107, 123, 121, 13, 84], ⟨areaIndex (3,5,6), true, (360471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 94, 108, 124, 16, 26, 83], ⟨areaIndex (3,6,7), true, (146171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [67, 2, 119, 43, 38, 90, 9], ⟨areaIndex (5,1,6), true, (198163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [67, 2, 30, 44, 45, 64], ⟨areaIndex (0,6,8), false, (181913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 3, 31, 45, 18, 94, 83], ⟨areaIndex (4,6,8), true, (179439/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,8), true, (179439/1000000)⟩, ⟨areaIndex (0,6,8), false, (181913/500000)⟩, ⟨areaIndex (5,1,6), true, (198163/1000000)⟩, ⟨areaIndex (3,6,7), true, (146171/1000000)⟩, ⟨areaIndex (3,5,6), true, (360471/1000000)⟩, ⟨areaIndex (3,4,6), true, (10697/62500)⟩, ⟨areaIndex (1,6,7), true, (119173/1000000)⟩, ⟨areaIndex (3,4,5), false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [69, 4, 32, 46, 118, 40], ⟨areaIndex (5,6,8), true, (75173/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 92, 44, 21, 20, 96, 85], ⟨areaIndex (4,7,8), true, (1153/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 93, 45, 22, 117, 15, 82], ⟨areaIndex (1,7,9), true, (2509/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [24, 6, 117, 49, 118, 16, 0], ⟨areaIndex (1,6,9), true, (131437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 3, 117, 36, 135, 22, 113], ⟨areaIndex (2,3,6), true, (122203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [70, 96, 110, 35, 79, 77], ⟨areaIndex (0,2,7), false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [71, 97, 111, 36, 22, 99], ⟨areaIndex (5,1,7), true, (13313/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [70, 9, 109, 42, 116, 47, 52], ⟨areaIndex (3,6,8), true, (47273/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,8), true, (47273/500000)⟩, ⟨areaIndex (5,1,7), true, (13313/100000)⟩, ⟨areaIndex (0,2,7), false, (573089/1000000)⟩, ⟨areaIndex (2,3,6), true, (122203/1000000)⟩, ⟨areaIndex (1,6,9), true, (131437/1000000)⟩, ⟨areaIndex (1,7,9), true, (2509/20000)⟩, ⟨areaIndex (4,7,8), true, (1153/10000)⟩, ⟨areaIndex (5,6,8), true, (75173/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [70, 4, 106, 110, 19, 104, 102], ⟨areaIndex (3,4,6), true, (36509/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [71, 5, 107, 111, 27, 102, 98], ⟨areaIndex (3,5,6), true, (36643/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [72, 6, 108, 112, 40, 24, 97], ⟨areaIndex (3,6,7), true, (75563/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [73, 7, 109, 113, 116, 4, 87], ⟨areaIndex (5,6,7), true, (24871/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [20, 40, 100, 3, 143, 35, 141], ⟨areaIndex (0,2,6), true, (123341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [21, 41, 101, 4, 110, 73], ⟨areaIndex (3,5,6), false, (116749/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [22, 42, 102, 5, 21, 71], ⟨areaIndex (4,5,6), false, (224809/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [75, 17, 103, 5, 84, 56], ⟨areaIndex (0,5,6), false, (371983/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,6), false, (371983/1000000)⟩, ⟨areaIndex (4,5,6), false, (224809/500000)⟩, ⟨areaIndex (3,5,6), false, (116749/200000)⟩, ⟨areaIndex (0,2,6), true, (123341/1000000)⟩, ⟨areaIndex (5,6,7), true, (24871/250000)⟩, ⟨areaIndex (3,6,7), true, (75563/500000)⟩, ⟨areaIndex (3,5,6), true, (36643/100000)⟩, ⟨areaIndex (3,4,6), true, (36509/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [76, 18, 104, 6, 76], ⟨areaIndex (3,1,6), false, (155951/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 5, 6, 108, 143, 49], ⟨areaIndex (0,5,7), true, (140101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 6, 7, 109, 27, 59, 135], ⟨areaIndex (0,1,7), true, (12421/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [5, 7, 8, 110, 66, 85, 20], ⟨areaIndex (0,7,8), false, (314439/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [6, 8, 9, 111, 80, 3], ⟨areaIndex (3,1,7), false, (637171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 9, 10, 112, 114, 23], ⟨areaIndex (5,1,7), true, (37461/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [81, 98, 109, 113, 17, 57, 120], ⟨areaIndex (2,6,7), true, (20573/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [2, 29, 12, 111, 112, 103, 99], ⟨areaIndex (5,6,9), true, (31947/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,6,9), true, (31947/250000)⟩, ⟨areaIndex (2,6,7), true, (20573/200000)⟩, ⟨areaIndex (5,1,7), true, (37461/250000)⟩, ⟨areaIndex (3,1,7), false, (637171/1000000)⟩, ⟨areaIndex (0,7,8), false, (314439/500000)⟩, ⟨areaIndex (0,1,7), true, (12421/125000)⟩, ⟨areaIndex (0,5,7), true, (140101/1000000)⟩, ⟨areaIndex (3,1,6), false, (155951/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [81, 2, 107, 109, 146, 56, 141], ⟨areaIndex (0,6,7), true, (100109/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [82, 3, 108, 110, 42, 132], ⟨areaIndex (2,4,7), true, (1463/12500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,8, false⟩, [11, 14, 108, 111, 26, 25], ⟨areaIndex (6,7,8), true, (101899/1000000)⟩⟩, ⟨.polynomial 49, [14, 59, 62], ⟨areaIndex (0,2,5), true, (404023/1000000)⟩⟩, ⟨.polynomial 50, [15, 3, 5], ⟨areaIndex (0,2,7), true, (65263/200000)⟩⟩, ⟨.polynomial 0, [98, 11, 120], ⟨areaIndex (0,3,7), false, (321697/500000)⟩⟩, ⟨.polynomial 51, [57, 12, 115], ⟨areaIndex (0,4,5), true, (83463/250000)⟩⟩, ⟨.polynomial 52, [153, 144, 31], ⟨areaIndex (0,4,8), true, (365439/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,8), true, (365439/1000000)⟩, ⟨areaIndex (0,4,5), true, (83463/250000)⟩, ⟨areaIndex (0,3,7), false, (321697/500000)⟩, ⟨areaIndex (0,2,7), true, (65263/200000)⟩, ⟨areaIndex (0,2,5), true, (404023/1000000)⟩, ⟨areaIndex (6,7,8), true, (101899/1000000)⟩, ⟨areaIndex (2,4,7), true, (1463/12500)⟩, ⟨areaIndex (0,6,7), true, (100109/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [7, 145, 5], ⟨areaIndex (0,7,8), true, (9219/31250)⟩⟩, ⟨.polynomial 54, [7, 138, 118], ⟨areaIndex (2,4,5), true, (947/3125)⟩⟩, ⟨.polynomial 55, [122, 58, 30], ⟨areaIndex (3,1,9), true, (73623/200000)⟩⟩, ⟨.polynomial 2, [120, 118, 13], ⟨areaIndex (4,5,1), true, (83961/250000)⟩⟩, ⟨.polynomial 56, [121, 118, 24], ⟨areaIndex (4,5,6), true, (71371/250000)⟩⟩, ⟨.polynomial 3, [168, 78, 166, 163, 109], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 4, [169, 156, 10, 85, 107], ⟨areaIndex (0,2,8), true, (118441/1000000)⟩⟩, ⟨.polynomial 5, [168, 157, 0, 80, 111], ⟨areaIndex (0,1,8), true, (112049/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,1,8), true, (112049/1000000)⟩, ⟨areaIndex (0,2,8), true, (118441/1000000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,5,6), true, (71371/250000)⟩, ⟨areaIndex (4,5,1), true, (83961/250000)⟩, ⟨areaIndex (3,1,9), true, (73623/200000)⟩, ⟨areaIndex (2,4,5), true, (947/3125)⟩, ⟨areaIndex (0,7,8), true, (9219/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [9, 157, 162, 81, 24], ⟨areaIndex (0,4,1), true, (55213/500000)⟩⟩, ⟨.polynomial 8, [172, 81, 167, 150, 106], ⟨areaIndex (0,3,8), true, (97783/1000000)⟩⟩, ⟨.polynomial 9, [168, 130, 4, 32, 102], ⟨areaIndex (0,3,6), true, (118817/1000000)⟩⟩, ⟨.polynomial 10, [53, 83, 152, 136, 108], ⟨areaIndex (3,1,8), true, (101269/1000000)⟩⟩, ⟨.polynomial 58, [141, 0, 139, 137, 52], ⟨areaIndex (3,5,8), true, (111049/1000000)⟩⟩, ⟨.polynomial 59, [17, 0, 163, 63, 114], ⟨areaIndex (2,5,8), true, (342749/1000000)⟩⟩, ⟨.polynomial 14, [8, 126, 161, 139, 104], ⟨areaIndex (0,5,1), true, (21621/200000)⟩⟩, ⟨.polynomial 60, [144, 164, 11, 4, 140, 169, 55], ⟨areaIndex (0,5,6), true, (16709/100000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6), true, (16709/100000)⟩, ⟨areaIndex (0,5,1), true, (21621/200000)⟩, ⟨areaIndex (2,5,8), true, (342749/1000000)⟩, ⟨areaIndex (3,5,8), true, (111049/1000000)⟩, ⟨areaIndex (3,1,8), true, (101269/1000000)⟩, ⟨areaIndex (0,3,6), true, (118817/1000000)⟩, ⟨areaIndex (0,3,8), true, (97783/1000000)⟩, ⟨areaIndex (0,4,1), true, (55213/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [128, 5, 13, 0, 137, 165, 108], ⟨areaIndex (0,6,9), true, (22477/200000)⟩⟩, ⟨.polynomial 62, [24, 3, 16, 84, 162, 154, 121], ⟨areaIndex (6,7,8), true, (123691/1000000)⟩⟩, ⟨.polynomial 20, [143, 148, 130, 45, 139, 152, 108], ⟨areaIndex (2,5,6), true, (73807/500000)⟩⟩, ⟨.polynomial 21, [10, 41, 168, 148, 173, 144, 120], ⟨areaIndex (4,1,6), true, (66453/500000)⟩⟩, ⟨.polynomial 23, [21, 140, 15, 14, 174, 145, 60], ⟨areaIndex (0,5,6), true, (1139/6250)⟩⟩, ⟨.polynomial 24, [19, 141, 16, 63, 2, 149, 113], ⟨areaIndex (2,4,6), true, (8917/62500)⟩⟩, ⟨.polynomial 63, [23, 46, 138, 11, 22, 44, 120], ⟨areaIndex (3,4,6), true, (40279/200000)⟩⟩, ⟨.polynomial 25, [73, 138, 146, 162, 160, 151, 112], ⟨areaIndex (2,3,7), true, (24581/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,3,7), true, (24581/125000)⟩, ⟨areaIndex (3,4,6), true, (40279/200000)⟩, ⟨areaIndex (2,4,6), true, (8917/62500)⟩, ⟨areaIndex (0,5,6), true, (1139/6250)⟩, ⟨areaIndex (4,1,6), true, (66453/500000)⟩, ⟨areaIndex (2,5,6), true, (73807/500000)⟩, ⟨areaIndex (6,7,8), true, (123691/1000000)⟩, ⟨areaIndex (0,6,9), true, (22477/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [46, 139, 44, 152, 147, 4, 113], ⟨areaIndex (3,6,7), true, (154037/1000000)⟩⟩, ⟨.polynomial 27, [150, 179, 10, 2, 19, 20, 126], ⟨areaIndex (4,1,6), true, (33419/250000)⟩⟩, ⟨.polynomial 28, [11, 56, 18, 143, 176, 141, 114], ⟨areaIndex (0,4,7), true, (52081/500000)⟩⟩, ⟨.polynomial 64, [49, 27, 6, 154, 16, 143, 128], ⟨areaIndex (4,6,8), true, (2309/12500)⟩⟩, ⟨.polynomial 65, [191, 62, 78, 177, 32, 148, 129], ⟨areaIndex (2,1,6), true, (20593/200000)⟩⟩, ⟨.polynomial 31, [192, 37, 79, 12, 187, 159, 133], ⟨areaIndex (3,6,9), true, (85369/500000)⟩⟩, ⟨.polynomial 66, [49, 9, 11], ⟨areaIndex (0,2,5), true, (90639/200000)⟩⟩, ⟨.polynomial 67, [132, 10, 53], ⟨areaIndex (0,3,6), false, (13113/40000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,6), false, (13113/40000)⟩, ⟨areaIndex (0,2,5), true, (90639/200000)⟩, ⟨areaIndex (3,6,9), true, (85369/500000)⟩, ⟨areaIndex (2,1,6), true, (20593/200000)⟩, ⟨areaIndex (4,6,8), true, (2309/12500)⟩, ⟨areaIndex (0,4,7), true, (52081/500000)⟩, ⟨areaIndex (4,1,6), true, (33419/250000)⟩, ⟨areaIndex (3,6,7), true, (154037/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 67, [133, 21, 11], ⟨areaIndex (3,5,6), false, (287719/500000)⟩⟩, ⟨.polynomial 35, [22, 40, 8], ⟨areaIndex (0,3,7), true, (372963/1000000)⟩⟩, ⟨.polynomial 36, [188, 179, 6], ⟨areaIndex (0,4,8), true, (2317/6250)⟩⟩, ⟨.polynomial 68, [42, 180, 17], ⟨areaIndex (0,7,8), true, (198/625)⟩⟩, ⟨.polynomial 37, [12, 173, 159], ⟨areaIndex (2,3,5), true, (47831/125000)⟩⟩, ⟨.polynomial 40, [8, 46, 75], ⟨areaIndex (2,1,7), true, (325003/1000000)⟩⟩, ⟨.polynomial 69, [15, 158, 12], ⟨areaIndex (3,4,1), true, (428071/1000000)⟩⟩, ⟨.polynomial 41, [159, 14, 77], ⟨areaIndex (3,1,7), true, (36621/100000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,1,7), true, (36621/100000)⟩, ⟨areaIndex (3,4,1), true, (428071/1000000)⟩, ⟨areaIndex (2,1,7), true, (325003/1000000)⟩, ⟨areaIndex (2,3,5), true, (47831/125000)⟩, ⟨areaIndex (0,7,8), true, (198/625)⟩, ⟨areaIndex (0,4,8), true, (2317/6250)⟩, ⟨areaIndex (0,3,7), true, (372963/1000000)⟩, ⟨areaIndex (3,5,6), false, (287719/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [160, 10, 68], ⟨areaIndex (3,1,9), true, (15807/40000)⟩⟩, ⟨.polynomial 70, [61, 150, 23], ⟨areaIndex (5,6,8), true, (12647/40000)⟩⟩, ⟨.polynomial 71, [45, 54], ⟨areaIndex (0,2,8), true, (31429/250000)⟩⟩, ⟨.polynomial 44, [6, 139], ⟨areaIndex (2,3,4), true, (31139/250000)⟩⟩, ⟨.polynomial 72, [66, 61], ⟨areaIndex (3,4,6), true, (10269/50000)⟩⟩, ⟨.polynomial 73, [40, 12], ⟨areaIndex (3,4,5), true, (124899/1000000)⟩⟩, ⟨.polynomial 45, [2], ⟨areaIndex (2,3,1), true, (31139/250000)⟩⟩, ⟨.polynomial 46, [32], ⟨areaIndex (0,3,1), true, (21621/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,1), true, (21621/200000)⟩, ⟨areaIndex (2,3,1), true, (31139/250000)⟩, ⟨areaIndex (3,4,5), true, (124899/1000000)⟩, ⟨areaIndex (3,4,6), true, (10269/50000)⟩, ⟨areaIndex (2,3,4), true, (31139/250000)⟩, ⟨areaIndex (0,2,8), true, (31429/250000)⟩, ⟨areaIndex (5,6,8), true, (12647/40000)⟩, ⟨areaIndex (3,1,9), true, (15807/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [44], ⟨areaIndex (3,4,1), false, (166039/250000)⟩⟩, ⟨.polynomial 47, [10], ⟨areaIndex (4,5,1), false, (571929/1000000)⟩⟩, ⟨.polynomial 48, [4], ⟨areaIndex (3,5,1), false, (875101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [156, 29, 205, 70, 64, 13, 166], ⟨areaIndex (1,6,7), true, (62793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [156, 33, 31, 71, 42, 193, 39], ⟨areaIndex (3,6,8), true, (97249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [79, 62, 60, 72, 159, 139], ⟨areaIndex (2,3,6), false, (443969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [157, 184, 37, 73, 20, 30, 173], ⟨areaIndex (3,6,7), true, (19809/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [156, 77, 34, 44, 45, 153], ⟨areaIndex (0,6,8), false, (153747/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,6,8), false, (153747/500000)⟩, ⟨areaIndex (3,6,7), true, (19809/125000)⟩, ⟨areaIndex (2,3,6), false, (443969/1000000)⟩, ⟨areaIndex (3,6,8), true, (97249/1000000)⟩, ⟨areaIndex (1,6,7), true, (62793/500000)⟩, ⟨areaIndex (3,5,1), false, (875101/1000000)⟩, ⟨areaIndex (4,5,1), false, (571929/1000000)⟩, ⟨areaIndex (3,4,1), false, (166039/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [157, 78, 35, 45, 8, 5], ⟨areaIndex (3,1,6), false, (282109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [158, 79, 36, 46, 22, 184, 173], ⟨areaIndex (4,6,8), true, (13069/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [159, 80, 37, 47, 205, 17, 170], ⟨areaIndex (1,6,9), true, (38957/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [160, 182, 73, 25, 24, 186, 175], ⟨areaIndex (4,7,8), true, (122467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 5, 67, 49, 45, 185, 70], ⟨areaIndex (5,1,6), true, (8279/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [159, 19, 206, 40, 224, 24, 202], ⟨areaIndex (2,3,6), true, (30933/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [160, 171, 26, 76, 225, 25, 203], ⟨areaIndex (2,3,7), true, (19769/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [157, 4, 193, 34, 26, 188, 184], ⟨areaIndex (3,5,6), true, (187057/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,5,6), true, (187057/500000)⟩, ⟨areaIndex (2,3,7), true, (19769/100000)⟩, ⟨areaIndex (2,3,6), true, (30933/250000)⟩, ⟨areaIndex (5,1,6), true, (8279/40000)⟩, ⟨areaIndex (4,7,8), true, (122467/1000000)⟩, ⟨areaIndex (1,6,9), true, (38957/250000)⟩, ⟨areaIndex (4,6,8), true, (13069/62500)⟩, ⟨areaIndex (3,1,6), false, (282109/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [158, 5, 194, 35, 1, 24, 183], ⟨areaIndex (3,6,7), true, (82743/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [159, 6, 195, 36, 202, 75, 173], ⟨areaIndex (5,6,7), true, (12773/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 40, 186, 21, 20, 15], ⟨areaIndex (3,5,6), false, (558941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 41, 187, 22, 106, 17], ⟨areaIndex (4,5,6), false, (5479/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 7, 188, 4, 231, 37, 229], ⟨areaIndex (0,2,6), true, (131279/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [18, 8, 189, 5, 170, 54], ⟨areaIndex (0,5,6), false, (362421/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 9, 190, 6, 19], ⟨areaIndex (5,1,6), false, (407987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 5, 6, 194, 172, 39], ⟨areaIndex (0,3,7), false, (124993/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,7), false, (124993/200000)⟩, ⟨areaIndex (5,1,6), false, (407987/1000000)⟩, ⟨areaIndex (0,5,6), false, (362421/1000000)⟩, ⟨areaIndex (0,2,6), true, (131279/1000000)⟩, ⟨areaIndex (4,5,6), false, (5479/12500)⟩, ⟨areaIndex (3,5,6), false, (558941/1000000)⟩, ⟨areaIndex (5,6,7), true, (12773/125000)⟩, ⟨areaIndex (3,6,7), true, (82743/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 6, 7, 195, 230, 51], ⟨areaIndex (0,5,7), true, (157197/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 7, 8, 196, 63, 171, 17], ⟨areaIndex (0,7,8), false, (301853/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,3, true⟩, [7, 8, 9, 197, 171, 20], ⟨areaIndex (2,3,7), false, (563913/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [8, 9, 10, 198, 24, 18], ⟨areaIndex (3,1,7), false, (154113/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [9, 10, 11, 199, 201, 15], ⟨areaIndex (5,1,7), true, (5041/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [168, 185, 196, 200, 15, 58, 207], ⟨areaIndex (2,6,7), true, (5177/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [2, 26, 13, 198, 199, 190, 186], ⟨areaIndex (5,6,9), true, (32723/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 2, 194, 196, 233, 58, 228], ⟨areaIndex (0,6,7), true, (107511/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,6,7), true, (107511/1000000)⟩, ⟨areaIndex (5,6,9), true, (32723/250000)⟩, ⟨areaIndex (2,6,7), true, (5177/50000)⟩, ⟨areaIndex (5,1,7), true, (5041/31250)⟩, ⟨areaIndex (3,1,7), false, (154113/250000)⟩, ⟨areaIndex (2,3,7), false, (563913/1000000)⟩, ⟨areaIndex (0,7,8), false, (301853/500000)⟩, ⟨areaIndex (0,5,7), true, (157197/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [12, 14, 194, 197, 71, 65, 229], ⟨areaIndex (0,1,7), true, (100267/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [13, 15, 195, 198, 208, 68, 28], ⟨areaIndex (3,7,8), true, (97731/1000000)⟩⟩, ⟨.polynomial 49, [13, 61, 63], ⟨areaIndex (0,2,5), true, (461133/1000000)⟩⟩, ⟨.polynomial 50, [14, 3, 5], ⟨areaIndex (0,2,7), true, (34233/100000)⟩⟩, ⟨.polynomial 51, [57, 11, 201], ⟨areaIndex (0,4,5), true, (354359/1000000)⟩⟩, ⟨.polynomial 52, [239, 230, 27], ⟨areaIndex (0,4,8), true, (12347/31250)⟩⟩, ⟨.polynomial 53, [6, 231, 68], ⟨areaIndex (0,7,8), true, (162101/500000)⟩⟩, ⟨.polynomial 1, [24, 224, 210], ⟨areaIndex (2,3,5), true, (38369/100000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,5), true, (38369/100000)⟩, ⟨areaIndex (0,7,8), true, (162101/500000)⟩, ⟨areaIndex (0,4,8), true, (12347/31250)⟩, ⟨areaIndex (0,4,5), true, (354359/1000000)⟩, ⟨areaIndex (0,2,7), true, (34233/100000)⟩, ⟨areaIndex (0,2,5), true, (461133/1000000)⟩, ⟨areaIndex (3,7,8), true, (97731/1000000)⟩, ⟨areaIndex (0,1,7), true, (100267/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 74, [43, 208, 62], ⟨areaIndex (3,4,1), true, (54007/125000)⟩⟩, ⟨.polynomial 75, [209, 24, 37], ⟨areaIndex (3,1,7), true, (48009/125000)⟩⟩, ⟨.polynomial 55, [210, 60, 31], ⟨areaIndex (3,1,9), true, (209783/500000)⟩⟩, ⟨.polynomial 2, [208, 206, 14], ⟨areaIndex (4,5,1), true, (21707/62500)⟩⟩, ⟨.polynomial 56, [209, 206, 26], ⟨areaIndex (4,5,6), true, (36023/125000)⟩⟩, ⟨.polynomial 3, [256, 78, 254, 251, 197], ⟨areaIndex (0,3,1), true, (108109/1000000)⟩⟩, ⟨.polynomial 5, [255, 244, 51, 79, 198], ⟨areaIndex (0,1,8), true, (22647/200000)⟩⟩, ⟨.polynomial 57, [10, 244, 249, 80, 25], ⟨areaIndex (0,4,1), true, (118671/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,1), true, (118671/1000000)⟩, ⟨areaIndex (0,1,8), true, (22647/200000)⟩, ⟨areaIndex (0,3,1), true, (108109/1000000)⟩, ⟨areaIndex (4,5,6), true, (36023/125000)⟩, ⟨areaIndex (4,5,1), true, (21707/62500)⟩, ⟨areaIndex (3,1,9), true, (209783/500000)⟩, ⟨areaIndex (3,1,7), true, (48009/125000)⟩, ⟨areaIndex (3,4,1), true, (54007/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 8, [259, 83, 254, 237, 193], ⟨areaIndex (0,3,8), true, (99429/1000000)⟩⟩, ⟨.polynomial 76, [198, 48, 3, 51, 222], ⟨areaIndex (0,3,4), false, (409673/500000)⟩⟩, ⟨.polynomial 10, [51, 85, 239, 223, 195], ⟨areaIndex (3,1,8), true, (104083/1000000)⟩⟩, ⟨.polynomial 58, [53, 0, 226, 224, 50], ⟨areaIndex (3,5,8), true, (7297/62500)⟩⟩, ⟨.polynomial 59, [17, 0, 250, 12, 201], ⟨areaIndex (2,5,8), true, (182613/500000)⟩⟩, ⟨.polynomial 77, [28, 1, 251, 224, 202], ⟨areaIndex (5,7,8), true, (3783/40000)⟩⟩, ⟨.polynomial 78, [227, 218, 2, 10, 190], ⟨areaIndex (3,4,5), true, (15651/125000)⟩⟩, ⟨.polynomial 14, [9, 215, 250, 228, 193], ⟨areaIndex (0,5,1), true, (10811/100000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,5,1), true, (10811/100000)⟩, ⟨areaIndex (3,4,5), true, (15651/125000)⟩, ⟨areaIndex (5,7,8), true, (3783/40000)⟩, ⟨areaIndex (2,5,8), true, (182613/500000)⟩, ⟨areaIndex (3,5,8), true, (7297/62500)⟩, ⟨areaIndex (3,1,8), true, (104083/1000000)⟩, ⟨areaIndex (0,3,4), false, (409673/500000)⟩, ⟨areaIndex (0,3,8), true, (99429/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 79, [83, 224, 253, 40, 33], ⟨areaIndex (0,3,6), true, (6341/50000)⟩⟩, ⟨.polynomial 61, [217, 0, 14, 84, 226, 254, 54], ⟨areaIndex (0,6,9), true, (65251/500000)⟩⟩, ⟨.polynomial 62, [26, 5, 19, 87, 251, 243, 210], ⟨areaIndex (6,7,8), true, (138799/1000000)⟩⟩, ⟨.polynomial 20, [232, 237, 219, 45, 228, 78, 197], ⟨areaIndex (2,5,6), true, (151849/1000000)⟩⟩, ⟨.polynomial 21, [12, 44, 257, 5, 262, 233, 209], ⟨areaIndex (4,1,6), true, (68787/500000)⟩⟩, ⟨.polynomial 23, [24, 229, 16, 15, 263, 234, 60], ⟨areaIndex (0,5,6), true, (48427/250000)⟩⟩, ⟨.polynomial 63, [25, 57, 226, 5, 24, 46, 208], ⟨areaIndex (3,4,6), true, (44283/200000)⟩⟩, ⟨.polynomial 25, [23, 226, 234, 250, 248, 22, 61], ⟨areaIndex (2,3,7), true, (10083/50000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,7), true, (10083/50000)⟩, ⟨areaIndex (3,4,6), true, (44283/200000)⟩, ⟨areaIndex (0,5,6), true, (48427/250000)⟩, ⟨areaIndex (4,1,6), true, (68787/500000)⟩, ⟨areaIndex (2,5,6), true, (151849/1000000)⟩, ⟨areaIndex (6,7,8), true, (138799/1000000)⟩, ⟨areaIndex (0,6,9), true, (65251/500000)⟩, ⟨areaIndex (0,3,6), true, (6341/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [8, 52, 17, 229, 262, 227, 200], ⟨areaIndex (0,4,7), true, (52609/500000)⟩⟩, ⟨.polynomial 65, [276, 52, 25, 262, 30, 233, 214], ⟨areaIndex (2,1,6), true, (279/2500)⟩⟩, ⟨.polynomial 31, [277, 35, 26, 8, 272, 244, 218], ⟨areaIndex (3,6,9), true, (183749/1000000)⟩⟩, ⟨.polynomial 80, [278, 13, 27, 28, 32, 33, 216], ⟨areaIndex (2,7,8), true, (203373/1000000)⟩⟩, ⟨.polynomial 66, [47, 6, 8], ⟨areaIndex (0,2,5), true, (119209/250000)⟩⟩, ⟨.polynomial 67, [12, 7, 53], ⟨areaIndex (0,3,5), true, (347321/500000)⟩⟩, ⟨.polynomial 67, [219, 8, 54], ⟨areaIndex (0,3,6), false, (308673/1000000)⟩⟩, ⟨.polynomial 67, [220, 14, 9], ⟨areaIndex (3,5,6), false, (555967/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,6), false, (555967/1000000)⟩, ⟨areaIndex (0,3,6), false, (308673/1000000)⟩, ⟨areaIndex (0,3,5), true, (347321/500000)⟩, ⟨areaIndex (0,2,5), true, (119209/250000)⟩, ⟨areaIndex (2,7,8), true, (203373/1000000)⟩, ⟨areaIndex (3,6,9), true, (183749/1000000)⟩, ⟨areaIndex (2,1,6), true, (279/2500)⟩, ⟨areaIndex (0,4,7), true, (52609/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [15, 40, 55], ⟨areaIndex (0,3,7), true, (399817/1000000)⟩⟩, ⟨.polynomial 68, [41, 266, 14], ⟨areaIndex (0,7,8), true, (33931/100000)⟩⟩, ⟨.polynomial 37, [10, 259, 245], ⟨areaIndex (2,3,5), true, (19383/50000)⟩⟩, ⟨.polynomial 81, [260, 7, 21], ⟨areaIndex (2,5,8), true, (97737/250000)⟩⟩, ⟨.polynomial 82, [10, 254, 65], ⟨areaIndex (2,1,9), true, (90107/250000)⟩⟩, ⟨.polynomial 69, [14, 245, 16], ⟨areaIndex (3,4,1), true, (451989/1000000)⟩⟩, ⟨.polynomial 42, [246, 11, 67], ⟨areaIndex (3,1,9), true, (432577/1000000)⟩⟩, ⟨.polynomial 70, [61, 25, 20], ⟨areaIndex (5,6,8), true, (167779/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (5,6,8), true, (167779/500000)⟩, ⟨areaIndex (3,1,9), true, (432577/1000000)⟩, ⟨areaIndex (3,4,1), true, (451989/1000000)⟩, ⟨areaIndex (2,1,9), true, (90107/250000)⟩, ⟨areaIndex (2,5,8), true, (97737/250000)⟩, ⟨areaIndex (2,3,5), true, (19383/50000)⟩, ⟨areaIndex (0,7,8), true, (33931/100000)⟩, ⟨areaIndex (0,3,7), true, (399817/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [44, 54], ⟨areaIndex (0,2,8), true, (140309/1000000)⟩⟩, ⟨.polynomial 44, [6, 225], ⟨areaIndex (2,3,4), true, (31547/250000)⟩⟩, ⟨.polynomial 73, [37, 10], ⟨areaIndex (3,4,5), true, (26313/200000)⟩⟩, ⟨.polynomial 45, [1], ⟨areaIndex (2,3,1), true, (31547/250000)⟩⟩, ⟨.polynomial 46, [28], ⟨areaIndex (0,3,1), true, (10811/100000)⟩⟩, ⟨.polynomial 47, [41], ⟨areaIndex (3,4,1), false, (40793/62500)⟩⟩, ⟨.polynomial 47, [8], ⟨areaIndex (4,5,1), false, (548011/1000000)⟩⟩, ⟨.polynomial 48, [4], ⟨areaIndex (3,5,1), false, (173687/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,5,1), false, (173687/200000)⟩, ⟨areaIndex (4,5,1), false, (548011/1000000)⟩, ⟨areaIndex (3,4,1), false, (40793/62500)⟩, ⟨areaIndex (0,3,1), true, (10811/100000)⟩, ⟨areaIndex (2,3,1), true, (31547/250000)⟩, ⟨areaIndex (3,4,5), true, (26313/200000)⟩, ⟨areaIndex (2,3,4), true, (31547/250000)⟩, ⟨areaIndex (0,2,8), true, (140309/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [240, 28, 26, 67, 39, 277, 36], ⟨areaIndex (3,6,8), true, (98933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [241, 29, 27, 68, 284, 12, 249], ⟨areaIndex (1,6,9), true, (42019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [241, 268, 32, 69, 17, 26, 257], ⟨areaIndex (3,6,7), true, (16721/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 28, 293, 34, 58, 49, 254], ⟨areaIndex (1,6,7), true, (128001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [241, 76, 30, 35, 7, 4], ⟨areaIndex (3,1,6), false, (25969/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [242, 77, 31, 36, 55, 268, 257], ⟨areaIndex (4,6,8), true, (221947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [243, 265, 69, 21, 56, 269, 258], ⟨areaIndex (4,7,8), true, (62527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [71, 4, 63, 38, 249, 68], ⟨areaIndex (2,3,6), false, (107997/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,6), false, (107997/250000)⟩, ⟨areaIndex (4,7,8), true, (62527/500000)⟩, ⟨areaIndex (4,6,8), true, (221947/1000000)⟩, ⟨areaIndex (3,1,6), false, (25969/100000)⟩, ⟨areaIndex (1,6,7), true, (128001/1000000)⟩, ⟨areaIndex (3,6,7), true, (16721/100000)⟩, ⟨areaIndex (1,6,9), true, (42019/250000)⟩, ⟨areaIndex (3,6,8), true, (98933/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [72, 5, 64, 39, 40, 269, 67], ⟨areaIndex (5,1,6), true, (109847/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [243, 17, 290, 35, 308, 22, 286], ⟨areaIndex (2,3,6), true, (15533/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [244, 44, 24, 73, 309, 23, 287], ⟨areaIndex (2,3,7), true, (207069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [241, 9, 277, 33, 24, 272, 268], ⟨areaIndex (3,5,6), true, (377783/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [242, 10, 278, 34, 1, 58, 267], ⟨areaIndex (3,6,7), true, (173339/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [243, 11, 279, 35, 286, 72, 257], ⟨areaIndex (5,6,7), true, (104037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 41, 270, 39, 16], ⟨areaIndex (3,4,6), false, (211057/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 42, 271, 40, 20, 15], ⟨areaIndex (3,5,6), false, (542899/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,5,6), false, (542899/1000000)⟩, ⟨areaIndex (3,4,6), false, (211057/500000)⟩, ⟨areaIndex (5,6,7), true, (104037/1000000)⟩, ⟨areaIndex (3,6,7), true, (173339/1000000)⟩, ⟨areaIndex (3,5,6), true, (377783/1000000)⟩, ⟨areaIndex (2,3,7), true, (207069/1000000)⟩, ⟨areaIndex (2,3,6), true, (15533/125000)⟩, ⟨areaIndex (5,1,6), true, (109847/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 43, 272, 41, 191, 17], ⟨areaIndex (4,5,6), false, (83783/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 8, 273, 5, 316, 36, 314], ⟨areaIndex (0,2,6), true, (16763/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [18, 9, 274, 6, 255, 50], ⟨areaIndex (0,5,6), false, (354313/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 10, 275, 7, 19], ⟨areaIndex (5,1,6), false, (99413/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 6, 7, 279, 257, 37], ⟨areaIndex (0,3,7), false, (611261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 7, 8, 280, 39, 47], ⟨areaIndex (0,5,7), true, (83149/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,3, true⟩, [6, 8, 9, 281, 255, 14], ⟨areaIndex (2,3,7), false, (69213/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [7, 9, 10, 282, 23, 18], ⟨areaIndex (3,1,7), false, (74717/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,1,7), false, (74717/125000)⟩, ⟨areaIndex (2,3,7), false, (69213/125000)⟩, ⟨areaIndex (0,5,7), true, (83149/500000)⟩, ⟨areaIndex (0,3,7), false, (611261/1000000)⟩, ⟨areaIndex (5,1,6), false, (99413/250000)⟩, ⟨areaIndex (0,5,6), false, (354313/1000000)⟩, ⟨areaIndex (0,2,6), true, (16763/125000)⟩, ⟨areaIndex (4,5,6), false, (83783/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 10, 11, 283, 285, 15], ⟨areaIndex (5,1,7), true, (85313/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 11, 12, 284, 34, 273, 23], ⟨areaIndex (1,7,9), true, (85467/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [253, 270, 281, 285, 16, 54, 292], ⟨areaIndex (2,6,7), true, (104129/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [3, 23, 14, 283, 284, 275, 271], ⟨areaIndex (5,6,9), true, (13283/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 3, 279, 281, 318, 54, 313], ⟨areaIndex (0,6,7), true, (11009/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [12, 15, 279, 282, 69, 61, 314], ⟨areaIndex (0,1,7), true, (102729/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [13, 16, 280, 283, 205, 15], ⟨areaIndex (3,4,7), false, (58301/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [14, 17, 281, 284, 294, 67, 30], ⟨areaIndex (3,7,8), true, (9959/100000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,7,8), true, (9959/100000)⟩, ⟨areaIndex (3,4,7), false, (58301/200000)⟩, ⟨areaIndex (0,1,7), true, (102729/1000000)⟩, ⟨areaIndex (0,6,7), true, (11009/100000)⟩, ⟨areaIndex (5,6,9), true, (13283/100000)⟩, ⟨areaIndex (2,6,7), true, (104129/1000000)⟩, ⟨areaIndex (1,7,9), true, (85467/500000)⟩, ⟨areaIndex (5,1,7), true, (85313/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [14, 58, 60], ⟨areaIndex (0,2,5), true, (479661/1000000)⟩⟩, ⟨.polynomial 83, [64, 59, 21], ⟨areaIndex (0,3,5), true, (698311/1000000)⟩⟩, ⟨.polynomial 51, [57, 12, 287], ⟨areaIndex (0,4,5), true, (91129/250000)⟩⟩, ⟨.polynomial 52, [325, 316, 29], ⟨areaIndex (0,4,8), true, (407947/1000000)⟩⟩, ⟨.polynomial 53, [7, 317, 65], ⟨areaIndex (0,7,8), true, (341889/1000000)⟩⟩, ⟨.polynomial 1, [26, 310, 296], ⟨areaIndex (2,3,5), true, (393069/1000000)⟩⟩, ⟨.polynomial 84, [60, 11, 34], ⟨areaIndex (2,1,7), true, (34373/100000)⟩⟩, ⟨.polynomial 55, [295, 60, 37], ⟨areaIndex (3,1,9), true, (17793/40000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,1,9), true, (17793/40000)⟩, ⟨areaIndex (2,1,7), true, (34373/100000)⟩, ⟨areaIndex (2,3,5), true, (393069/1000000)⟩, ⟨areaIndex (0,7,8), true, (341889/1000000)⟩, ⟨areaIndex (0,4,8), true, (407947/1000000)⟩, ⟨areaIndex (0,4,5), true, (91129/250000)⟩, ⟨areaIndex (0,3,5), true, (698311/1000000)⟩, ⟨areaIndex (0,2,5), true, (479661/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 2, [293, 291, 15], ⟨areaIndex (4,5,1), true, (178313/500000)⟩⟩, ⟨.polynomial 56, [294, 291, 27], ⟨areaIndex (4,5,6), true, (290037/1000000)⟩⟩, ⟨.polynomial 3, [341, 74, 339, 8, 282], ⟨areaIndex (0,3,1), true, (108691/1000000)⟩⟩, ⟨.polynomial 5, [340, 329, 50, 75, 283], ⟨areaIndex (0,1,8), true, (57761/500000)⟩⟩, ⟨.polynomial 57, [9, 329, 334, 76, 25], ⟨areaIndex (0,4,1), true, (62027/500000)⟩⟩, ⟨.polynomial 8, [344, 81, 11, 322, 278], ⟨areaIndex (0,3,8), true, (50333/500000)⟩⟩, ⟨.polynomial 10, [50, 82, 323, 307, 279], ⟨areaIndex (3,1,8), true, (329/3125)⟩⟩, ⟨.polynomial 58, [52, 0, 310, 308, 49], ⟨areaIndex (3,5,8), true, (30027/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,5,8), true, (30027/250000)⟩, ⟨areaIndex (3,1,8), true, (329/3125)⟩, ⟨areaIndex (0,3,8), true, (50333/500000)⟩, ⟨areaIndex (0,4,1), true, (62027/500000)⟩, ⟨areaIndex (0,1,8), true, (57761/500000)⟩, ⟨areaIndex (0,3,1), true, (108691/1000000)⟩, ⟨areaIndex (4,5,6), true, (290037/1000000)⟩, ⟨areaIndex (4,5,1), true, (178313/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 85, [14, 34, 74, 307, 32], ⟨areaIndex (0,5,7), true, (167001/1000000)⟩⟩, ⟨.polynomial 77, [0, 1, 335, 308, 286], ⟨areaIndex (5,7,8), true, (96521/1000000)⟩⟩, ⟨.polynomial 14, [7, 298, 333, 311, 276], ⟨areaIndex (0,5,1), true, (27047/250000)⟩⟩, ⟨.polynomial 79, [77, 307, 336, 39, 31], ⟨areaIndex (0,3,6), true, (16707/125000)⟩⟩, ⟨.polynomial 61, [300, 0, 12, 78, 309, 337, 52], ⟨areaIndex (0,6,9), true, (143411/1000000)⟩⟩, ⟨.polynomial 62, [24, 65, 16, 81, 334, 326, 293], ⟨areaIndex (6,7,8), true, (3003/20000)⟩⟩, ⟨.polynomial 20, [315, 320, 302, 44, 311, 76, 280], ⟨areaIndex (2,5,6), true, (38853/250000)⟩⟩, ⟨.polynomial 21, [10, 43, 340, 60, 345, 316, 292], ⟨areaIndex (4,1,6), true, (28213/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,1,6), true, (28213/200000)⟩, ⟨areaIndex (2,5,6), true, (38853/250000)⟩, ⟨areaIndex (6,7,8), true, (3003/20000)⟩, ⟨areaIndex (0,6,9), true, (143411/1000000)⟩, ⟨areaIndex (0,3,6), true, (16707/125000)⟩, ⟨areaIndex (0,5,1), true, (27047/250000)⟩, ⟨areaIndex (5,7,8), true, (96521/1000000)⟩, ⟨areaIndex (0,5,7), true, (167001/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [331, 315, 307, 18, 17, 61, 56], ⟨areaIndex (2,4,7), true, (139617/1000000)⟩⟩, ⟨.polynomial 23, [22, 313, 15, 14, 347, 318, 59], ⟨areaIndex (0,5,6), true, (49781/250000)⟩⟩, ⟨.polynomial 63, [23, 57, 310, 6, 22, 46, 292], ⟨areaIndex (3,4,6), true, (231157/1000000)⟩⟩, ⟨.polynomial 25, [21, 310, 318, 334, 332, 69, 60], ⟨areaIndex (2,3,7), true, (43087/200000)⟩⟩, ⟨.polynomial 26, [48, 311, 46, 70, 319, 4, 61], ⟨areaIndex (3,6,7), true, (86929/500000)⟩⟩, ⟨.polynomial 28, [10, 54, 17, 314, 347, 312, 285], ⟨areaIndex (0,4,7), true, (13227/125000)⟩⟩, ⟨.polynomial 65, [361, 53, 24, 347, 29, 318, 299], ⟨areaIndex (2,1,6), true, (115911/1000000)⟩⟩, ⟨.polynomial 31, [362, 35, 25, 10, 29, 329, 303], ⟨areaIndex (3,6,9), true, (193719/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,6,9), true, (193719/1000000)⟩, ⟨areaIndex (2,1,6), true, (115911/1000000)⟩, ⟨areaIndex (0,4,7), true, (13227/125000)⟩, ⟨areaIndex (3,6,7), true, (86929/500000)⟩, ⟨areaIndex (2,3,7), true, (43087/200000)⟩, ⟨areaIndex (3,4,6), true, (231157/1000000)⟩, ⟨areaIndex (0,5,6), true, (49781/250000)⟩, ⟨areaIndex (2,4,7), true, (139617/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 80, [363, 14, 26, 27, 31, 32, 301], ⟨areaIndex (2,7,8), true, (13629/62500)⟩⟩, ⟨.polynomial 66, [47, 7, 10], ⟨areaIndex (0,2,5), true, (1527/3125)⟩⟩, ⟨.polynomial 86, [45, 4, 35], ⟨areaIndex (0,3,4), false, (15939/20000)⟩⟩, ⟨.polynomial 67, [15, 9, 55], ⟨areaIndex (0,3,5), true, (710563/1000000)⟩⟩, ⟨.polynomial 35, [16, 39, 7], ⟨areaIndex (0,3,7), true, (104401/250000)⟩⟩, ⟨.polynomial 68, [40, 350, 15], ⟨areaIndex (0,7,8), true, (8831/25000)⟩⟩, ⟨.polynomial 37, [10, 343, 329], ⟨areaIndex (2,3,5), true, (80287/200000)⟩⟩, ⟨.polynomial 38, [14, 344, 324], ⟨areaIndex (2,4,5), true, (325617/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,4,5), true, (325617/1000000)⟩, ⟨areaIndex (2,3,5), true, (80287/200000)⟩, ⟨areaIndex (0,7,8), true, (8831/25000)⟩, ⟨areaIndex (0,3,7), true, (104401/250000)⟩, ⟨areaIndex (0,3,5), true, (710563/1000000)⟩, ⟨areaIndex (0,3,4), false, (15939/20000)⟩, ⟨areaIndex (0,2,5), true, (1527/3125)⟩, ⟨areaIndex (2,7,8), true, (13629/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 81, [345, 7, 22], ⟨areaIndex (2,5,8), true, (81517/200000)⟩⟩, ⟨.polynomial 69, [14, 329, 17], ⟨areaIndex (3,4,1), true, (232611/500000)⟩⟩, ⟨.polynomial 41, [330, 13, 70], ⟨areaIndex (3,1,7), true, (394859/1000000)⟩⟩, ⟨.polynomial 42, [331, 11, 73], ⟨areaIndex (3,1,9), true, (90959/200000)⟩⟩, ⟨.polynomial 70, [62, 26, 22], ⟨areaIndex (5,6,8), true, (87677/250000)⟩⟩, ⟨.polynomial 44, [6, 309], ⟨areaIndex (2,3,4), true, (8167/62500)⟩⟩, ⟨.polynomial 73, [36, 62], ⟨areaIndex (3,4,5), true, (34029/250000)⟩⟩, ⟨.polynomial 45, [1], ⟨areaIndex (2,3,1), true, (8167/62500)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,1), true, (8167/62500)⟩, ⟨areaIndex (3,4,5), true, (34029/250000)⟩, ⟨areaIndex (2,3,4), true, (8167/62500)⟩, ⟨areaIndex (5,6,8), true, (87677/250000)⟩, ⟨areaIndex (3,1,9), true, (90959/200000)⟩, ⟨areaIndex (3,1,7), true, (394859/1000000)⟩, ⟨areaIndex (3,4,1), true, (232611/500000)⟩, ⟨areaIndex (2,5,8), true, (81517/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 47, [39], ⟨areaIndex (3,4,1), false, (321687/500000)⟩⟩, ⟨.polynomial 47, [7], ⟨areaIndex (4,5,1), false, (267389/500000)⟩⟩, ⟨.polynomial 48, [3], ⟨areaIndex (3,5,1), false, (215971/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [323, 28, 25, 65, 37, 360, 35], ⟨areaIndex (3,6,8), true, (19999/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [323, 350, 31, 66, 16, 13, 341], ⟨areaIndex (3,5,6), true, (75847/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [324, 351, 32, 67, 16, 25, 340], ⟨areaIndex (3,6,7), true, (175953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [19, 27, 376, 34, 56, 11, 337], ⟨areaIndex (1,6,7), true, (131047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [324, 2, 29, 35, 324], ⟨areaIndex (0,3,6), false, (37267/125000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,6), false, (37267/125000)⟩, ⟨areaIndex (1,6,7), true, (131047/1000000)⟩, ⟨areaIndex (3,6,7), true, (175953/1000000)⟩, ⟨areaIndex (3,5,6), true, (75847/200000)⟩, ⟨areaIndex (3,6,8), true, (19999/200000)⟩, ⟨areaIndex (3,5,1), false, (215971/250000)⟩, ⟨areaIndex (4,5,1), false, (267389/500000)⟩, ⟨areaIndex (3,4,1), false, (321687/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [325, 3, 30, 36, 45, 5], ⟨areaIndex (3,1,6), false, (246819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [326, 4, 31, 37, 53, 352, 341], ⟨areaIndex (4,6,8), true, (57317/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [69, 4, 61, 38, 332, 67], ⟨areaIndex (2,3,6), false, (419353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [70, 5, 62, 39, 40, 352, 66], ⟨areaIndex (5,1,6), true, (227347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [71, 6, 63, 40, 375, 16, 66], ⟨areaIndex (1,6,9), true, (175201/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [327, 16, 374, 35, 392, 22, 370], ⟨areaIndex (2,3,6), true, (62863/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [328, 44, 24, 45, 393, 23, 371], ⟨areaIndex (2,3,7), true, (217303/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [325, 2, 361, 32, 24, 356, 352], ⟨areaIndex (3,5,6), true, (383321/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,5,6), true, (383321/1000000)⟩, ⟨areaIndex (2,3,7), true, (217303/1000000)⟩, ⟨areaIndex (2,3,6), true, (62863/500000)⟩, ⟨areaIndex (1,6,9), true, (175201/1000000)⟩, ⟨areaIndex (5,1,6), true, (227347/1000000)⟩, ⟨areaIndex (2,3,6), false, (419353/1000000)⟩, ⟨areaIndex (4,6,8), true, (57317/250000)⟩, ⟨areaIndex (3,1,6), false, (246819/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [326, 3, 362, 33, 1, 21, 351], ⟨areaIndex (3,6,7), true, (179609/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [327, 4, 363, 34, 370, 72, 341], ⟨areaIndex (5,6,7), true, (52771/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [17, 42, 354, 39, 17], ⟨areaIndex (3,4,6), false, (409309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [18, 43, 355, 40, 20, 16], ⟨areaIndex (3,5,6), false, (1656/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [19, 44, 356, 41, 275, 18], ⟨areaIndex (4,5,6), false, (81463/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 9, 357, 5, 400, 35, 398], ⟨areaIndex (0,2,6), true, (135591/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [19, 10, 358, 6, 339, 51], ⟨areaIndex (0,5,6), false, (5394/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 11, 359, 7, 20], ⟨areaIndex (5,1,6), false, (387563/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,1,6), false, (387563/1000000)⟩, ⟨areaIndex (0,5,6), false, (5394/15625)⟩, ⟨areaIndex (0,2,6), true, (135591/1000000)⟩, ⟨areaIndex (4,5,6), false, (81463/200000)⟩, ⟨areaIndex (3,5,6), false, (1656/3125)⟩, ⟨areaIndex (3,4,6), false, (409309/1000000)⟩, ⟨areaIndex (5,6,7), true, (52771/500000)⟩, ⟨areaIndex (3,6,7), true, (179609/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 6, 7, 363, 341, 16], ⟨areaIndex (0,3,7), false, (300213/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 7, 8, 364, 37, 47], ⟨areaIndex (0,5,7), true, (35293/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,3, true⟩, [6, 8, 9, 365, 339, 15], ⟨areaIndex (2,3,7), false, (544467/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [7, 9, 10, 366, 24, 18], ⟨areaIndex (3,1,7), false, (291767/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 10, 11, 367, 369, 16], ⟨areaIndex (5,1,7), true, (4453/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 11, 12, 368, 33, 357, 16], ⟨areaIndex (1,7,9), true, (179483/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [337, 354, 365, 369, 16, 55, 376], ⟨areaIndex (2,6,7), true, (419/4000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [3, 24, 14, 367, 368, 359, 355], ⟨areaIndex (5,6,9), true, (13477/100000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (5,6,9), true, (13477/100000)⟩, ⟨areaIndex (2,6,7), true, (419/4000)⟩, ⟨areaIndex (1,7,9), true, (179483/1000000)⟩, ⟨areaIndex (5,1,7), true, (4453/25000)⟩, ⟨areaIndex (3,1,7), false, (291767/500000)⟩, ⟨areaIndex (2,3,7), false, (544467/1000000)⟩, ⟨areaIndex (0,5,7), true, (35293/200000)⟩, ⟨areaIndex (0,3,7), false, (300213/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 3, 363, 365, 402, 54, 397], ⟨areaIndex (0,6,7), true, (22291/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [12, 15, 363, 366, 68, 62, 398], ⟨areaIndex (0,1,7), true, (52257/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [13, 16, 364, 367, 289, 15], ⟨areaIndex (3,4,7), false, (279663/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [14, 17, 365, 368, 378, 67, 31], ⟨areaIndex (3,7,8), true, (50393/500000)⟩⟩, ⟨.polynomial 49, [14, 58, 61], ⟨areaIndex (0,2,5), true, (490127/1000000)⟩⟩, ⟨.polynomial 83, [65, 59, 21], ⟨areaIndex (0,3,5), true, (716101/1000000)⟩⟩, ⟨.polynomial 51, [56, 12, 371], ⟨areaIndex (0,4,5), true, (375281/1000000)⟩⟩, ⟨.polynomial 52, [409, 400, 29], ⟨areaIndex (0,4,8), true, (103817/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,8), true, (103817/250000)⟩, ⟨areaIndex (0,4,5), true, (375281/1000000)⟩, ⟨areaIndex (0,3,5), true, (716101/1000000)⟩, ⟨areaIndex (0,2,5), true, (490127/1000000)⟩, ⟨areaIndex (3,7,8), true, (50393/500000)⟩, ⟨areaIndex (3,4,7), false, (279663/1000000)⟩, ⟨areaIndex (0,1,7), true, (52257/500000)⟩, ⟨areaIndex (0,6,7), true, (22291/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [7, 401, 66], ⟨areaIndex (0,7,8), true, (70921/200000)⟩⟩, ⟨.polynomial 1, [26, 394, 380], ⟨areaIndex (2,3,5), true, (403303/1000000)⟩⟩, ⟨.polynomial 84, [59, 11, 35], ⟨areaIndex (2,1,7), true, (87927/250000)⟩⟩, ⟨.polynomial 87, [27, 379, 31], ⟨areaIndex (3,5,1), true, (175917/250000)⟩⟩, ⟨.polynomial 55, [380, 60, 31], ⟨areaIndex (3,1,9), true, (2887/6250)⟩⟩, ⟨.polynomial 2, [378, 376, 16], ⟨areaIndex (4,5,1), true, (9103/25000)⟩⟩, ⟨.polynomial 56, [379, 376, 28], ⟨areaIndex (4,5,6), true, (145771/500000)⟩⟩, ⟨.polynomial 3, [426, 76, 424, 9, 367], ⟨areaIndex (0,3,1), true, (111099/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,1), true, (111099/1000000)⟩, ⟨areaIndex (4,5,6), true, (145771/500000)⟩, ⟨areaIndex (4,5,1), true, (9103/25000)⟩, ⟨areaIndex (3,1,9), true, (2887/6250)⟩, ⟨areaIndex (3,5,1), true, (175917/250000)⟩, ⟨areaIndex (2,1,7), true, (87927/250000)⟩, ⟨areaIndex (2,3,5), true, (403303/1000000)⟩, ⟨areaIndex (0,7,8), true, (70921/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [9, 413, 418, 77, 25], ⟨areaIndex (0,4,1), true, (32561/250000)⟩⟩, ⟨.polynomial 8, [428, 81, 11, 406, 362], ⟨areaIndex (0,3,8), true, (51639/500000)⟩⟩, ⟨.polynomial 10, [50, 82, 407, 6, 363], ⟨areaIndex (3,1,8), true, (107751/1000000)⟩⟩, ⟨.polynomial 58, [52, 0, 394, 7, 50], ⟨areaIndex (3,5,8), true, (124511/1000000)⟩⟩, ⟨.polynomial 85, [14, 34, 74, 391, 32], ⟨areaIndex (0,5,7), true, (5549/31250)⟩⟩, ⟨.polynomial 77, [0, 1, 419, 392, 370], ⟨areaIndex (5,7,8), true, (98861/1000000)⟩⟩, ⟨.polynomial 88, [10, 36, 393, 42, 34], ⟨areaIndex (5,1,7), true, (36009/200000)⟩⟩, ⟨.polynomial 14, [7, 383, 418, 11, 361], ⟨areaIndex (0,5,1), true, (13727/125000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,5,1), true, (13727/125000)⟩, ⟨areaIndex (5,1,7), true, (36009/200000)⟩, ⟨areaIndex (5,7,8), true, (98861/1000000)⟩, ⟨areaIndex (0,5,7), true, (5549/31250)⟩, ⟨areaIndex (3,5,8), true, (124511/1000000)⟩, ⟨areaIndex (3,1,8), true, (107751/1000000)⟩, ⟨areaIndex (0,3,8), true, (51639/500000)⟩, ⟨areaIndex (0,4,1), true, (32561/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 79, [78, 392, 421, 40, 32], ⟨areaIndex (0,3,6), true, (34941/250000)⟩⟩, ⟨.polynomial 60, [58, 422, 11, 0, 13, 427, 56], ⟨areaIndex (0,5,6), true, (200491/1000000)⟩⟩, ⟨.polynomial 61, [386, 1, 13, 0, 395, 423, 55], ⟨areaIndex (0,6,9), true, (38071/250000)⟩⟩, ⟨.polynomial 62, [26, 66, 18, 84, 420, 412, 379], ⟨areaIndex (6,7,8), true, (989/6250)⟩⟩, ⟨.polynomial 20, [16, 406, 388, 46, 397, 77, 366], ⟨areaIndex (2,5,6), true, (2479/15625)⟩⟩, ⟨.polynomial 21, [12, 45, 426, 62, 431, 17, 378], ⟨areaIndex (4,1,6), true, (29213/200000)⟩⟩, ⟨.polynomial 89, [13, 401, 393, 24, 28, 63, 59], ⟨areaIndex (0,4,7), true, (107579/1000000)⟩⟩, ⟨.polynomial 22, [418, 402, 394, 21, 20, 64, 60], ⟨areaIndex (2,4,7), true, (144523/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,4,7), true, (144523/1000000)⟩, ⟨areaIndex (0,4,7), true, (107579/1000000)⟩, ⟨areaIndex (4,1,6), true, (29213/200000)⟩, ⟨areaIndex (2,5,6), true, (2479/15625)⟩, ⟨areaIndex (6,7,8), true, (989/6250)⟩, ⟨areaIndex (0,6,9), true, (38071/250000)⟩, ⟨areaIndex (0,5,6), true, (200491/1000000)⟩, ⟨areaIndex (0,3,6), true, (34941/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 23, [25, 400, 17, 16, 434, 20, 63], ⟨areaIndex (0,5,6), true, (103153/500000)⟩⟩, ⟨.polynomial 24, [73, 401, 18, 65, 4, 71, 62], ⟨areaIndex (2,4,6), true, (10287/62500)⟩⟩, ⟨.polynomial 63, [27, 62, 398, 9, 26, 50, 380], ⟨areaIndex (3,4,6), true, (119627/500000)⟩⟩, ⟨.polynomial 25, [25, 398, 406, 422, 420, 73, 65], ⟨areaIndex (2,3,7), true, (224847/1000000)⟩⟩, ⟨.polynomial 26, [52, 399, 50, 74, 407, 6, 66], ⟨areaIndex (3,6,7), true, (45969/250000)⟩⟩, ⟨.polynomial 65, [448, 57, 27, 434, 32, 405, 386], ⟨areaIndex (2,1,6), true, (118919/1000000)⟩⟩, ⟨.polynomial 31, [449, 38, 28, 11, 32, 416, 390], ⟨areaIndex (3,6,9), true, (50923/250000)⟩⟩, ⟨.polynomial 80, [450, 17, 29, 30, 34, 35, 388], ⟨areaIndex (2,7,8), true, (230013/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,7,8), true, (230013/1000000)⟩, ⟨areaIndex (3,6,9), true, (50923/250000)⟩, ⟨areaIndex (2,1,6), true, (118919/1000000)⟩, ⟨areaIndex (3,6,7), true, (45969/250000)⟩, ⟨areaIndex (2,3,7), true, (224847/1000000)⟩, ⟨areaIndex (3,4,6), true, (119627/500000)⟩, ⟨areaIndex (2,4,6), true, (10287/62500)⟩, ⟨areaIndex (0,5,6), true, (103153/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [50, 7, 11], ⟨areaIndex (0,2,5), true, (500553/1000000)⟩⟩, ⟨.polynomial 33, [16, 443, 6], ⟨areaIndex (0,3,4), true, (236009/500000)⟩⟩, ⟨.polynomial 86, [49, 11, 39], ⟨areaIndex (0,3,4), false, (77251/100000)⟩⟩, ⟨.polynomial 67, [18, 10, 59], ⟨areaIndex (0,3,5), true, (729391/1000000)⟩⟩, ⟨.polynomial 37, [8, 429, 415], ⟨areaIndex (2,3,5), true, (410847/1000000)⟩⟩, ⟨.polynomial 38, [13, 430, 410], ⟨areaIndex (2,4,5), true, (330523/1000000)⟩⟩, ⟨.polynomial 90, [12, 8, 16], ⟨areaIndex (2,4,1), true, (53697/125000)⟩⟩, ⟨.polynomial 81, [432, 7, 25], ⟨areaIndex (2,5,8), true, (210937/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,5,8), true, (210937/500000)⟩, ⟨areaIndex (2,4,1), true, (53697/125000)⟩, ⟨areaIndex (2,4,5), true, (330523/1000000)⟩, ⟨areaIndex (2,3,5), true, (410847/1000000)⟩, ⟨areaIndex (0,3,5), true, (729391/1000000)⟩, ⟨areaIndex (0,3,4), false, (77251/100000)⟩, ⟨areaIndex (0,3,4), true, (236009/500000)⟩, ⟨areaIndex (0,2,5), true, (500553/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 69, [13, 416, 18], ⟨areaIndex (3,4,1), true, (478319/1000000)⟩⟩, ⟨.polynomial 41, [417, 12, 74], ⟨areaIndex (3,1,7), true, (407923/1000000)⟩⟩, ⟨.polynomial 42, [418, 11, 69], ⟨areaIndex (3,1,9), true, (471893/1000000)⟩⟩, ⟨.polynomial 43, [416, 414, 28], ⟨areaIndex (4,5,1), true, (73209/200000)⟩⟩, ⟨.polynomial 70, [66, 30, 24], ⟨areaIndex (5,6,8), true, (362643/1000000)⟩⟩, ⟨.polynomial 44, [8, 397], ⟨areaIndex (2,3,4), true, (16717/125000)⟩⟩, ⟨.polynomial 73, [39, 66], ⟨areaIndex (3,4,5), true, (140521/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨areaIndex (2,3,1), true, (16717/125000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,3,1), true, (16717/125000)⟩, ⟨areaIndex (3,4,5), true, (140521/1000000)⟩, ⟨areaIndex (2,3,4), true, (16717/125000)⟩, ⟨areaIndex (5,6,8), true, (362643/1000000)⟩, ⟨areaIndex (4,5,1), true, (73209/200000)⟩, ⟨areaIndex (3,1,9), true, (471893/1000000)⟩, ⟨areaIndex (3,1,7), true, (407923/1000000)⟩, ⟨areaIndex (3,4,1), true, (478319/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [4], ⟨areaIndex (3,4,1), false, (126791/200000)⟩⟩, ⟨.polynomial 47, [8], ⟨areaIndex (4,5,1), false, (521681/1000000)⟩⟩, ⟨.polynomial 48, [3], ⟨areaIndex (3,5,1), false, (859479/1000000)⟩⟩, ⟨.polynomial 48, [47], ⟨areaIndex (3,4,5), false, (74083/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [412, 31, 27, 70, 42, 449, 40], ⟨areaIndex (3,6,8), true, (20311/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [412, 439, 34, 71, 17, 16, 430], ⟨areaIndex (3,5,6), true, (77331/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [19, 27, 464, 37, 60, 12, 425], ⟨areaIndex (1,6,7), true, (67239/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [412, 1, 30, 38, 412], ⟨areaIndex (0,3,6), false, (141767/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,6), false, (141767/500000)⟩, ⟨areaIndex (1,6,7), true, (67239/500000)⟩, ⟨areaIndex (3,5,6), true, (77331/200000)⟩, ⟨areaIndex (3,6,8), true, (20311/200000)⟩, ⟨areaIndex (3,4,5), false, (74083/250000)⟩, ⟨areaIndex (3,5,1), false, (859479/1000000)⟩, ⟨areaIndex (4,5,1), false, (521681/1000000)⟩, ⟨areaIndex (3,4,1), false, (126791/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [413, 2, 31, 39, 48, 5], ⟨areaIndex (3,1,6), false, (229019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [414, 3, 32, 40, 57, 440, 429], ⟨areaIndex (4,6,8), true, (58791/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [73, 29, 65, 41, 420, 71], ⟨areaIndex (2,3,6), false, (102347/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [74, 30, 66, 42, 43, 55, 44], ⟨areaIndex (5,1,6), true, (118199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [75, 31, 67, 43, 463, 17, 70], ⟨areaIndex (1,6,9), true, (183463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [415, 16, 462, 36, 480, 24, 458], ⟨areaIndex (2,3,6), true, (5069/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [412, 1, 448, 32, 25, 58, 439], ⟨areaIndex (3,5,6), true, (389641/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [413, 2, 449, 33, 35, 21, 438], ⟨areaIndex (3,6,7), true, (185909/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,6,7), true, (185909/1000000)⟩, ⟨areaIndex (3,5,6), true, (389641/1000000)⟩, ⟨areaIndex (2,3,6), true, (5069/40000)⟩, ⟨areaIndex (1,6,9), true, (183463/1000000)⟩, ⟨areaIndex (5,1,6), true, (118199/500000)⟩, ⟨areaIndex (2,3,6), false, (102347/250000)⟩, ⟨areaIndex (4,6,8), true, (58791/250000)⟩, ⟨areaIndex (3,1,6), false, (229019/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [414, 3, 450, 34, 457, 49, 428], ⟨areaIndex (5,6,7), true, (13383/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 43, 441, 38, 16], ⟨areaIndex (3,4,6), false, (39489/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 44, 442, 39, 19, 15], ⟨areaIndex (3,5,6), false, (102951/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 45, 443, 40, 15, 17], ⟨areaIndex (4,5,6), false, (393231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 8, 444, 5, 487, 35, 485], ⟨areaIndex (0,2,6), true, (137099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [18, 9, 445, 6, 426, 53], ⟨areaIndex (0,5,6), false, (167257/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 10, 446, 7, 19], ⟨areaIndex (5,1,6), false, (188419/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 6, 7, 450, 428, 15], ⟨areaIndex (0,3,7), false, (587063/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,7), false, (587063/1000000)⟩, ⟨areaIndex (5,1,6), false, (188419/500000)⟩, ⟨areaIndex (0,5,6), false, (167257/500000)⟩, ⟨areaIndex (0,2,6), true, (137099/1000000)⟩, ⟨areaIndex (4,5,6), false, (393231/1000000)⟩, ⟨areaIndex (3,5,6), false, (102951/200000)⟩, ⟨areaIndex (3,4,6), false, (39489/100000)⟩, ⟨areaIndex (5,6,7), true, (13383/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 7, 8, 451, 36, 47], ⟨areaIndex (0,5,7), true, (188979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [6, 8, 9, 452, 22, 16], ⟨areaIndex (3,1,7), false, (141703/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 9, 10, 453, 70, 14], ⟨areaIndex (5,1,7), true, (37813/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [8, 10, 11, 454, 32, 443, 14], ⟨areaIndex (1,7,9), true, (188149/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [2, 21, 12, 452, 453, 444, 440], ⟨areaIndex (5,6,9), true, (137129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 2, 448, 450, 487, 52, 482], ⟨areaIndex (0,6,7), true, (113199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [10, 13, 448, 451, 69, 62, 483], ⟨areaIndex (0,1,7), true, (107117/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [11, 14, 449, 452, 27, 13], ⟨areaIndex (3,4,7), false, (132033/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,4,7), false, (132033/500000)⟩, ⟨areaIndex (0,1,7), true, (107117/1000000)⟩, ⟨areaIndex (0,6,7), true, (113199/1000000)⟩, ⟨areaIndex (5,6,9), true, (137129/1000000)⟩, ⟨areaIndex (1,7,9), true, (188149/1000000)⟩, ⟨areaIndex (5,1,7), true, (37813/200000)⟩, ⟨areaIndex (3,1,7), false, (141703/250000)⟩, ⟨areaIndex (0,5,7), true, (188979/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [11, 55, 59], ⟨areaIndex (0,2,5), true, (502061/1000000)⟩⟩, ⟨.polynomial 83, [64, 56, 18], ⟨areaIndex (0,3,5), true, (735711/1000000)⟩⟩, ⟨.polynomial 51, [59, 9, 455], ⟨areaIndex (0,4,5), true, (194779/500000)⟩⟩, ⟨.polynomial 52, [493, 484, 25], ⟨areaIndex (0,4,8), true, (105291/250000)⟩⟩, ⟨.polynomial 53, [6, 485, 64], ⟨areaIndex (0,7,8), true, (364439/1000000)⟩⟩, ⟨.polynomial 87, [22, 461, 25], ⟨areaIndex (3,5,1), true, (719039/1000000)⟩⟩, ⟨.polynomial 55, [462, 55, 25], ⟨areaIndex (3,1,9), true, (96031/200000)⟩⟩, ⟨.polynomial 2, [460, 458, 12], ⟨areaIndex (4,5,1), true, (75013/200000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,5,1), true, (75013/200000)⟩, ⟨areaIndex (3,1,9), true, (96031/200000)⟩, ⟨areaIndex (3,5,1), true, (719039/1000000)⟩, ⟨areaIndex (0,7,8), true, (364439/1000000)⟩, ⟨areaIndex (0,4,8), true, (105291/250000)⟩, ⟨areaIndex (0,4,5), true, (194779/500000)⟩, ⟨areaIndex (0,3,5), true, (735711/1000000)⟩, ⟨areaIndex (0,2,5), true, (502061/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [461, 458, 23], ⟨areaIndex (4,5,6), true, (36633/125000)⟩⟩, ⟨.polynomial 3, [508, 73, 506, 7, 449], ⟨areaIndex (0,3,1), true, (56981/500000)⟩⟩, ⟨.polynomial 57, [7, 495, 500, 74, 20], ⟨areaIndex (0,4,1), true, (138833/1000000)⟩⟩, ⟨.polynomial 8, [510, 79, 9, 488, 444], ⟨areaIndex (0,3,8), true, (26561/250000)⟩⟩, ⟨.polynomial 10, [44, 80, 489, 6, 445], ⟨areaIndex (3,1,8), true, (110921/1000000)⟩⟩, ⟨.polynomial 58, [46, 0, 476, 7, 44], ⟨areaIndex (3,5,8), true, (32517/250000)⟩⟩, ⟨.polynomial 91, [47, 7, 53, 471, 43], ⟨areaIndex (3,4,9), true, (58443/250000)⟩⟩, ⟨.polynomial 85, [13, 30, 70, 474, 28], ⟨areaIndex (0,5,7), true, (190293/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,5,7), true, (190293/1000000)⟩, ⟨areaIndex (3,4,9), true, (58443/250000)⟩, ⟨areaIndex (3,5,8), true, (32517/250000)⟩, ⟨areaIndex (3,1,8), true, (110921/1000000)⟩, ⟨areaIndex (0,3,8), true, (26561/250000)⟩, ⟨areaIndex (0,4,1), true, (138833/1000000)⟩, ⟨areaIndex (0,3,1), true, (56981/500000)⟩, ⟨areaIndex (4,5,6), true, (36633/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 88, [10, 31, 475, 36, 29], ⟨areaIndex (5,1,7), true, (96131/500000)⟩⟩, ⟨.polynomial 14, [7, 465, 500, 11, 443], ⟨areaIndex (0,5,1), true, (56137/500000)⟩⟩, ⟨.polynomial 92, [57, 466, 11, 10, 47], ⟨areaIndex (4,1,9), true, (261289/1000000)⟩⟩, ⟨.polynomial 79, [74, 475, 504, 36, 28], ⟨areaIndex (0,3,6), true, (147073/1000000)⟩⟩, ⟨.polynomial 93, [62, 0, 11, 519, 79, 66, 457], ⟨areaIndex (2,4,6), true, (171997/1000000)⟩⟩, ⟨.polynomial 94, [2, 1, 14, 511, 6, 506, 52], ⟨areaIndex (0,6,9), true, (41337/250000)⟩⟩, ⟨.polynomial 18, [16, 24, 478, 6, 39, 23, 30], ⟨areaIndex (5,1,6), true, (239887/1000000)⟩⟩, ⟨.polynomial 62, [25, 63, 18, 82, 504, 496, 463], ⟨areaIndex (6,7,8), true, (165543/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (6,7,8), true, (165543/1000000)⟩, ⟨areaIndex (5,1,6), true, (239887/1000000)⟩, ⟨areaIndex (0,6,9), true, (41337/250000)⟩, ⟨areaIndex (2,4,6), true, (171997/1000000)⟩, ⟨areaIndex (0,3,6), true, (147073/1000000)⟩, ⟨areaIndex (4,1,9), true, (261289/1000000)⟩, ⟨areaIndex (0,5,1), true, (56137/500000)⟩, ⟨areaIndex (5,1,7), true, (96131/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 20, [18, 490, 472, 42, 481, 74, 450], ⟨areaIndex (2,5,6), true, (81039/500000)⟩⟩, ⟨.polynomial 21, [14, 42, 510, 58, 515, 19, 462], ⟨areaIndex (4,1,6), true, (3823/25000)⟩⟩, ⟨.polynomial 89, [15, 485, 477, 24, 27, 59, 55], ⟨areaIndex (0,4,7), true, (112143/1000000)⟩⟩, ⟨.polynomial 23, [24, 483, 18, 17, 517, 21, 58], ⟨areaIndex (0,5,6), true, (215311/1000000)⟩⟩, ⟨.polynomial 63, [25, 55, 480, 8, 24, 45, 462], ⟨areaIndex (3,4,6), true, (247967/1000000)⟩⟩, ⟨.polynomial 25, [72, 480, 488, 70, 502, 68, 59], ⟨areaIndex (2,3,7), true, (235091/1000000)⟩⟩, ⟨.polynomial 26, [47, 481, 45, 69, 489, 4, 60], ⟨areaIndex (3,6,7), true, (194887/1000000)⟩⟩, ⟨.polynomial 95, [53, 490, 58, 484, 494, 46, 45], ⟨areaIndex (5,7,8), true, (52257/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,7,8), true, (52257/500000)⟩, ⟨areaIndex (3,6,7), true, (194887/1000000)⟩, ⟨areaIndex (2,3,7), true, (235091/1000000)⟩, ⟨areaIndex (3,4,6), true, (247967/1000000)⟩, ⟨areaIndex (0,5,6), true, (215311/1000000)⟩, ⟨areaIndex (0,4,7), true, (112143/1000000)⟩, ⟨areaIndex (4,1,6), true, (3823/25000)⟩, ⟨areaIndex (2,5,6), true, (81039/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 65, [531, 9, 75, 517, 31, 488, 469], ⟨areaIndex (2,1,6), true, (30579/250000)⟩⟩, ⟨.polynomial 31, [532, 36, 76, 11, 31, 499, 473], ⟨areaIndex (3,6,9), true, (6753/31250)⟩⟩, ⟨.polynomial 32, [45, 524, 13], ⟨areaIndex (0,2,4), true, (25131/62500)⟩⟩, ⟨.polynomial 86, [43, 8, 35], ⟨areaIndex (0,3,4), false, (369493/500000)⟩⟩, ⟨.polynomial 67, [16, 8, 53], ⟨areaIndex (0,3,5), true, (30081/40000)⟩⟩, ⟨.polynomial 67, [474, 17, 9], ⟨areaIndex (3,5,6), false, (514111/1000000)⟩⟩, ⟨.polynomial 37, [8, 511, 497], ⟨areaIndex (2,3,5), true, (421091/1000000)⟩⟩, ⟨.polynomial 90, [18, 6, 13], ⟨areaIndex (2,4,1), true, (447233/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,4,1), true, (447233/1000000)⟩, ⟨areaIndex (2,3,5), true, (421091/1000000)⟩, ⟨areaIndex (3,5,6), false, (514111/1000000)⟩, ⟨areaIndex (0,3,5), true, (30081/40000)⟩, ⟨areaIndex (0,3,4), false, (369493/500000)⟩, ⟨areaIndex (0,2,4), true, (25131/62500)⟩, ⟨areaIndex (3,6,9), true, (6753/31250)⟩, ⟨areaIndex (2,1,6), true, (30579/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [11, 496, 14], ⟨areaIndex (3,4,1), true, (493887/1000000)⟩⟩, ⟨.polynomial 96, [58, 497, 18], ⟨areaIndex (3,5,1), true, (22579/31250)⟩⟩, ⟨.polynomial 97, [4, 501, 57], ⟨areaIndex (3,6,7), false, (314047/1000000)⟩⟩, ⟨.polynomial 41, [499, 12, 68], ⟨areaIndex (3,1,7), true, (84473/200000)⟩⟩, ⟨.polynomial 42, [500, 10, 63], ⟨areaIndex (3,1,9), true, (492559/1000000)⟩⟩, ⟨.polynomial 43, [498, 496, 28], ⟨areaIndex (4,5,1), true, (189131/500000)⟩⟩, ⟨.polynomial 70, [61, 14, 22], ⟨areaIndex (5,6,8), true, (377121/1000000)⟩⟩, ⟨.polynomial 44, [8, 479], ⟨areaIndex (2,3,4), true, (13707/100000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,3,4), true, (13707/100000)⟩, ⟨areaIndex (5,6,8), true, (377121/1000000)⟩, ⟨areaIndex (4,5,1), true, (189131/500000)⟩, ⟨areaIndex (3,1,9), true, (492559/1000000)⟩, ⟨areaIndex (3,1,7), true, (84473/200000)⟩, ⟨areaIndex (3,6,7), false, (314047/1000000)⟩, ⟨areaIndex (3,5,1), true, (22579/31250)⟩, ⟨areaIndex (3,4,1), true, (493887/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 98, [5, 69], ⟨areaIndex (2,3,7), false, (523573/1000000)⟩⟩, ⟨.polynomial 73, [40, 11], ⟨areaIndex (3,4,5), true, (18223/125000)⟩⟩, ⟨.polynomial 45, [2], ⟨areaIndex (2,3,1), true, (13707/100000)⟩⟩, ⟨.polynomial 47, [5], ⟨areaIndex (3,4,1), false, (310869/500000)⟩⟩, ⟨.polynomial 47, [11], ⟨areaIndex (4,5,1), false, (506113/1000000)⟩⟩, ⟨.polynomial 48, [3], ⟨areaIndex (3,5,1), false, (106777/125000)⟩⟩, ⟨.polynomial 48, [12], ⟨areaIndex (3,4,5), false, (8671/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [495, 30, 27, 66, 43, 532, 41], ⟨areaIndex (3,6,8), true, (25869/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,6,8), true, (25869/250000)⟩, ⟨areaIndex (3,4,5), false, (8671/31250)⟩, ⟨areaIndex (3,5,1), false, (106777/125000)⟩, ⟨areaIndex (4,5,1), false, (506113/1000000)⟩, ⟨areaIndex (3,4,1), false, (310869/500000)⟩, ⟨areaIndex (2,3,1), true, (13707/100000)⟩, ⟨areaIndex (3,4,5), true, (18223/125000)⟩, ⟨areaIndex (2,3,7), false, (523573/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [495, 522, 34, 67, 19, 17, 513], ⟨areaIndex (3,5,6), true, (396247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [21, 28, 547, 37, 58, 13, 508], ⟨areaIndex (1,6,7), true, (69593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [495, 1, 30, 38, 495], ⟨areaIndex (0,3,6), false, (264937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [496, 2, 31, 39, 55, 522, 511], ⟨areaIndex (4,6,8), true, (60339/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [68, 29, 62, 40, 502, 11], ⟨areaIndex (2,3,6), false, (98171/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [69, 30, 63, 41, 43, 19, 44], ⟨areaIndex (5,1,6), true, (249983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [70, 31, 64, 42, 545, 17, 66], ⟨areaIndex (1,6,9), true, (193881/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [497, 16, 544, 35, 562, 24, 540], ⟨areaIndex (2,3,6), true, (127811/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,3,6), true, (127811/1000000)⟩, ⟨areaIndex (1,6,9), true, (193881/1000000)⟩, ⟨areaIndex (5,1,6), true, (249983/1000000)⟩, ⟨areaIndex (2,3,6), false, (98171/250000)⟩, ⟨areaIndex (4,6,8), true, (60339/250000)⟩, ⟨areaIndex (0,3,6), false, (264937/1000000)⟩, ⟨areaIndex (1,6,7), true, (69593/500000)⟩, ⟨areaIndex (3,5,6), true, (396247/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [494, 1, 530, 31, 25, 22, 521], ⟨areaIndex (3,5,6), true, (15941/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [495, 2, 531, 32, 538, 48, 509], ⟨areaIndex (5,6,7), true, (54519/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 40, 522, 37, 565, 31, 563], ⟨areaIndex (0,2,6), true, (69617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 41, 523, 38, 15], ⟨areaIndex (3,4,6), false, (187909/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [16, 42, 524, 39, 18, 14], ⟨areaIndex (3,5,6), false, (494537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 43, 525, 40, 14, 16], ⟨areaIndex (4,5,6), false, (374173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [16, 8, 526, 5, 507, 52], ⟨areaIndex (0,5,6), false, (31977/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [17, 9, 527, 6, 17], ⟨areaIndex (3,1,6), false, (51427/250000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,1,6), false, (51427/250000)⟩, ⟨areaIndex (0,5,6), false, (31977/100000)⟩, ⟨areaIndex (4,5,6), false, (374173/1000000)⟩, ⟨areaIndex (3,5,6), false, (494537/1000000)⟩, ⟨areaIndex (3,4,6), false, (187909/500000)⟩, ⟨areaIndex (0,2,6), true, (69617/500000)⟩, ⟨areaIndex (5,6,7), true, (54519/500000)⟩, ⟨areaIndex (3,5,6), true, (15941/40000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 10, 528, 7, 18], ⟨areaIndex (5,1,6), false, (362691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 7, 42, 532, 510, 14], ⟨areaIndex (0,3,7), false, (113647/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 8, 43, 533, 37, 46], ⟨areaIndex (0,5,7), true, (2063/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [6, 9, 44, 534, 21, 3], ⟨areaIndex (3,1,7), false, (6799/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 10, 45, 535, 34, 14], ⟨areaIndex (5,1,7), true, (206317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [8, 11, 46, 536, 32, 525, 14], ⟨areaIndex (1,7,9), true, (200067/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [2, 20, 47, 534, 535, 526, 522], ⟨areaIndex (5,6,9), true, (35149/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 2, 530, 532, 569, 51, 564], ⟨areaIndex (0,6,7), true, (4619/40000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,6,7), true, (4619/40000)⟩, ⟨areaIndex (5,6,9), true, (35149/250000)⟩, ⟨areaIndex (1,7,9), true, (200067/1000000)⟩, ⟨areaIndex (5,1,7), true, (206317/1000000)⟩, ⟨areaIndex (3,1,7), false, (6799/12500)⟩, ⟨areaIndex (0,5,7), true, (2063/10000)⟩, ⟨areaIndex (0,3,7), false, (113647/200000)⟩, ⟨areaIndex (5,1,6), false, (362691/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [10, 14, 530, 533, 69, 62, 565], ⟨areaIndex (0,1,7), true, (55573/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [11, 15, 531, 534, 26, 13], ⟨areaIndex (3,4,7), false, (241857/1000000)⟩⟩, ⟨.polynomial 99, [13, 21], ⟨areaIndex (2,3,5), false, (355419/500000)⟩⟩, ⟨.polynomial 49, [16, 55, 58], ⟨areaIndex (0,2,5), true, (516623/1000000)⟩⟩, ⟨.polynomial 83, [64, 56, 19], ⟨areaIndex (0,3,5), true, (760909/1000000)⟩⟩, ⟨.polynomial 51, [58, 10, 538], ⟨areaIndex (0,4,5), true, (411443/1000000)⟩⟩, ⟨.polynomial 52, [576, 567, 26], ⟨areaIndex (0,4,8), true, (106839/250000)⟩⟩, ⟨.polynomial 87, [22, 543, 25], ⟨areaIndex (3,5,1), true, (185377/250000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (3,5,1), true, (185377/250000)⟩, ⟨areaIndex (0,4,8), true, (106839/250000)⟩, ⟨areaIndex (0,4,5), true, (411443/1000000)⟩, ⟨areaIndex (0,3,5), true, (760909/1000000)⟩, ⟨areaIndex (0,2,5), true, (516623/1000000)⟩, ⟨areaIndex (2,3,5), false, (355419/500000)⟩, ⟨areaIndex (3,4,7), false, (241857/1000000)⟩, ⟨areaIndex (0,1,7), true, (55573/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 55, [544, 54, 25], ⟨areaIndex (3,1,9), true, (502977/1000000)⟩⟩, ⟨.polynomial 2, [542, 540, 12], ⟨areaIndex (4,5,1), true, (392317/1000000)⟩⟩, ⟨.polynomial 56, [543, 540, 24], ⟨areaIndex (4,5,6), true, (147519/500000)⟩⟩, ⟨.polynomial 3, [590, 73, 588, 6, 531], ⟨areaIndex (0,3,1), true, (117689/1000000)⟩⟩, ⟨.polynomial 57, [6, 577, 582, 74, 21], ⟨areaIndex (0,4,1), true, (76157/500000)⟩⟩, ⟨.polynomial 8, [592, 79, 8, 570, 10], ⟨areaIndex (0,3,8), true, (116567/1000000)⟩⟩, ⟨.polynomial 10, [43, 80, 571, 6, 11], ⟨areaIndex (3,1,8), true, (122093/1000000)⟩⟩, ⟨.polynomial 58, [45, 0, 558, 7, 43], ⟨areaIndex (3,5,8), true, (139543/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,5,8), true, (139543/1000000)⟩, ⟨areaIndex (3,1,8), true, (122093/1000000)⟩, ⟨areaIndex (0,3,8), true, (116567/1000000)⟩, ⟨areaIndex (0,4,1), true, (76157/500000)⟩, ⟨areaIndex (0,3,1), true, (117689/1000000)⟩, ⟨areaIndex (4,5,6), true, (147519/500000)⟩, ⟨areaIndex (4,5,1), true, (392317/1000000)⟩, ⟨areaIndex (3,1,9), true, (502977/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 91, [46, 7, 55, 553, 42], ⟨areaIndex (3,4,9), true, (247151/1000000)⟩⟩, ⟨.polynomial 85, [12, 31, 69, 556, 28], ⟨areaIndex (0,5,7), true, (208259/1000000)⟩⟩, ⟨.polynomial 78, [10, 550, 2, 8, 522], ⟨areaIndex (3,4,5), true, (29477/200000)⟩⟩, ⟨.polynomial 88, [11, 33, 558, 37, 30], ⟨areaIndex (5,1,7), true, (210501/1000000)⟩⟩, ⟨.polynomial 14, [8, 548, 583, 12, 526], ⟨areaIndex (0,5,1), true, (28951/250000)⟩⟩, ⟨.polynomial 92, [60, 549, 12, 11, 47], ⟨areaIndex (4,1,9), true, (284773/1000000)⟩⟩, ⟨.polynomial 79, [74, 558, 587, 37, 29], ⟨areaIndex (0,3,6), true, (157397/1000000)⟩⟩, ⟨.polynomial 60, [4, 588, 13, 0, 15, 593, 51], ⟨areaIndex (0,5,6), true, (116139/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,5,6), true, (116139/500000)⟩, ⟨areaIndex (0,3,6), true, (157397/1000000)⟩, ⟨areaIndex (4,1,9), true, (284773/1000000)⟩, ⟨areaIndex (0,5,1), true, (28951/250000)⟩, ⟨areaIndex (5,1,7), true, (210501/1000000)⟩, ⟨areaIndex (3,4,5), true, (29477/200000)⟩, ⟨areaIndex (0,5,7), true, (208259/1000000)⟩, ⟨areaIndex (3,4,9), true, (247151/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 94, [2, 1, 15, 594, 7, 589, 52], ⟨areaIndex (0,6,9), true, (23037/125000)⟩⟩, ⟨.polynomial 18, [17, 25, 561, 7, 40, 24, 31], ⟨areaIndex (5,1,6), true, (131361/500000)⟩⟩, ⟨.polynomial 20, [18, 572, 554, 42, 563, 73, 532], ⟨areaIndex (2,5,6), true, (166627/1000000)⟩⟩, ⟨.polynomial 21, [14, 42, 592, 8, 597, 19, 544], ⟨areaIndex (4,1,6), true, (163569/1000000)⟩⟩, ⟨.polynomial 89, [15, 567, 559, 23, 27, 9, 54], ⟨areaIndex (0,4,7), true, (118601/1000000)⟩⟩, ⟨.polynomial 63, [23, 53, 561, 6, 22, 44, 543], ⟨areaIndex (3,4,6), true, (4056/15625)⟩⟩, ⟨.polynomial 25, [71, 561, 569, 70, 583, 69, 57], ⟨areaIndex (2,3,7), true, (25031/100000)⟩⟩, ⟨.polynomial 26, [46, 562, 45, 70, 570, 3, 58], ⟨areaIndex (3,6,7), true, (20969/100000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (3,6,7), true, (20969/100000)⟩, ⟨areaIndex (2,3,7), true, (25031/100000)⟩, ⟨areaIndex (3,4,6), true, (4056/15625)⟩, ⟨areaIndex (0,4,7), true, (118601/1000000)⟩, ⟨areaIndex (4,1,6), true, (163569/1000000)⟩, ⟨areaIndex (2,5,6), true, (166627/1000000)⟩, ⟨areaIndex (5,1,6), true, (131361/500000)⟩, ⟨areaIndex (0,6,9), true, (23037/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 65, [611, 6, 73, 597, 28, 568, 549], ⟨areaIndex (2,1,6), true, (127371/1000000)⟩⟩, ⟨.polynomial 30, [25, 33, 12, 1, 21, 47, 550], ⟨areaIndex (1,6,7), true, (35009/250000)⟩⟩, ⟨.polynomial 31, [613, 35, 75, 9, 29, 580, 554], ⟨areaIndex (3,6,9), true, (116989/500000)⟩⟩, ⟨.polynomial 33, [12, 605, 5], ⟨areaIndex (0,3,4), true, (509981/1000000)⟩⟩, ⟨.polynomial 86, [42, 7, 34], ⟨areaIndex (0,3,4), false, (691491/1000000)⟩⟩, ⟨.polynomial 67, [14, 13, 52], ⟨areaIndex (0,3,5), true, (3941/5000)⟩⟩, ⟨.polynomial 67, [555, 15, 14], ⟨areaIndex (3,5,6), false, (24341/50000)⟩⟩, ⟨.polynomial 35, [16, 39, 7], ⟨areaIndex (0,3,7), true, (241281/500000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,3,7), true, (241281/500000)⟩, ⟨areaIndex (3,5,6), false, (24341/50000)⟩, ⟨areaIndex (0,3,5), true, (3941/5000)⟩, ⟨areaIndex (0,3,4), false, (691491/1000000)⟩, ⟨areaIndex (0,3,4), true, (509981/1000000)⟩, ⟨areaIndex (3,6,9), true, (116989/500000)⟩, ⟨areaIndex (1,6,7), true, (35009/250000)⟩, ⟨areaIndex (2,1,6), true, (127371/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 37, [9, 593, 579], ⟨areaIndex (2,3,5), true, (43631/100000)⟩⟩, ⟨.polynomial 69, [11, 577, 13], ⟨areaIndex (3,4,1), true, (516153/1000000)⟩⟩, ⟨.polynomial 96, [57, 578, 16], ⟨areaIndex (3,5,1), true, (754247/1000000)⟩⟩, ⟨.polynomial 97, [582, 11, 57], ⟨areaIndex (3,5,6), true, (25733/62500)⟩⟩, ⟨.polynomial 41, [580, 12, 10], ⟨areaIndex (3,1,7), true, (221363/500000)⟩⟩, ⟨.polynomial 42, [581, 10, 62], ⟨areaIndex (3,1,9), true, (520859/1000000)⟩⟩, ⟨.polynomial 43, [579, 577, 26], ⟨areaIndex (4,5,1), true, (396501/1000000)⟩⟩, ⟨.polynomial 72, [3, 57], ⟨areaIndex (3,4,6), true, (130567/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,4,6), true, (130567/500000)⟩, ⟨areaIndex (4,5,1), true, (396501/1000000)⟩, ⟨areaIndex (3,1,9), true, (520859/1000000)⟩, ⟨areaIndex (3,1,7), true, (221363/500000)⟩, ⟨areaIndex (3,5,6), true, (25733/62500)⟩, ⟨areaIndex (3,5,1), true, (754247/1000000)⟩, ⟨areaIndex (3,4,1), true, (516153/1000000)⟩, ⟨areaIndex (2,3,5), true, (43631/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 73, [37, 9], ⟨areaIndex (3,4,5), true, (38659/250000)⟩⟩, ⟨.polynomial 47, [2], ⟨areaIndex (3,4,1), false, (603499/1000000)⟩⟩, ⟨.polynomial 47, [8], ⟨areaIndex (4,5,1), false, (483847/1000000)⟩⟩, ⟨.polynomial 48, [2], ⟨areaIndex (3,5,1), false, (211341/250000)⟩⟩, ⟨.polynomial 48, [9], ⟨areaIndex (3,4,5), false, (245753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [573, 26, 29, 66, 39, 610, 37], ⟨areaIndex (3,6,8), true, (54041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [17, 6, 624, 31, 53, 9, 585], ⟨areaIndex (1,6,7), true, (146887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [572, 11, 31, 32, 572], ⟨areaIndex (0,3,6), false, (232489/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,3,6), false, (232489/1000000)⟩, ⟨areaIndex (1,6,7), true, (146887/1000000)⟩, ⟨areaIndex (3,6,8), true, (54041/500000)⟩, ⟨areaIndex (3,4,5), false, (245753/1000000)⟩, ⟨areaIndex (3,5,1), false, (211341/250000)⟩, ⟨areaIndex (4,5,1), false, (483847/1000000)⟩, ⟨areaIndex (3,4,1), false, (603499/1000000)⟩, ⟨areaIndex (3,4,5), true, (38659/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [573, 12, 32, 33, 42, 570], ⟨areaIndex (0,6,8), false, (201597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [574, 13, 33, 34, 21, 8], ⟨areaIndex (3,4,6), true, (267329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [575, 597, 40, 18, 51, 601, 590], ⟨areaIndex (4,7,8), true, (32119/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [65, 27, 59, 36, 38, 16, 39], ⟨areaIndex (5,1,6), true, (8493/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [66, 28, 60, 37, 623, 14, 62], ⟨areaIndex (1,6,9), true, (41921/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [571, 0, 607, 28, 20, 18, 598], ⟨areaIndex (3,5,6), true, (206537/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [572, 1, 608, 29, 615, 42, 586], ⟨areaIndex (5,6,7), true, (22397/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [13, 35, 599, 5, 13], ⟨areaIndex (3,4,6), false, (34693/100000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,4,6), false, (34693/100000)⟩, ⟨areaIndex (5,6,7), true, (22397/200000)⟩, ⟨areaIndex (3,5,6), true, (206537/500000)⟩, ⟨areaIndex (1,6,9), true, (41921/200000)⟩, ⟨areaIndex (5,1,6), true, (8493/31250)⟩, ⟨areaIndex (4,7,8), true, (32119/250000)⟩, ⟨areaIndex (3,4,6), true, (267329/1000000)⟩, ⟨areaIndex (0,6,8), false, (201597/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [14, 36, 600, 6, 15, 12], ⟨areaIndex (3,5,6), false, (23107/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 37, 601, 7, 12, 14], ⟨areaIndex (4,5,6), false, (172377/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [14, 6, 602, 4, 583, 45], ⟨areaIndex (0,5,6), false, (295199/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 7, 603, 5, 17, 20], ⟨areaIndex (4,1,6), false, (198597/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 8, 604, 6, 16], ⟨areaIndex (5,1,6), false, (33929/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 6, 37, 608, 586, 13], ⟨areaIndex (0,3,7), false, (267253/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 7, 38, 609, 32, 46], ⟨areaIndex (0,5,7), true, (118869/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [6, 8, 39, 610, 48, 4], ⟨areaIndex (0,6,7), false, (63061/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,6,7), false, (63061/500000)⟩, ⟨areaIndex (0,5,7), true, (118869/500000)⟩, ⟨areaIndex (0,3,7), false, (267253/500000)⟩, ⟨areaIndex (5,1,6), false, (33929/100000)⟩, ⟨areaIndex (4,1,6), false, (198597/1000000)⟩, ⟨areaIndex (0,5,6), false, (295199/1000000)⟩, ⟨areaIndex (4,5,6), false, (172377/500000)⟩, ⟨areaIndex (3,5,6), false, (23107/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [7, 9, 40, 611, 58, 586, 15], ⟨areaIndex (0,7,8), false, (500043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [8, 10, 41, 612, 24, 62], ⟨areaIndex (4,5,7), true, (96843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [9, 11, 42, 613, 31, 14], ⟨areaIndex (5,1,7), true, (237459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, true⟩, [10, 12, 43, 614, 611, 6], ⟨areaIndex (1,6,7), false, (166261/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 1, 607, 2, 646, 52, 641], ⟨areaIndex (0,6,7), true, (11977/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [11, 14, 607, 3, 620, 61, 23], ⟨areaIndex (3,7,8), true, (109791/1000000)⟩⟩, ⟨.polynomial 0, [38, 7, 617], ⟨areaIndex (0,3,5), true, (8133/10000)⟩⟩, ⟨.polynomial 100, [56, 2, 47], ⟨areaIndex (0,3,7), true, (486857/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,3,7), true, (486857/1000000)⟩, ⟨areaIndex (0,3,5), true, (8133/10000)⟩, ⟨areaIndex (3,7,8), true, (109791/1000000)⟩, ⟨areaIndex (0,6,7), true, (11977/100000)⟩, ⟨areaIndex (1,6,7), false, (166261/1000000)⟩, ⟨areaIndex (5,1,7), true, (237459/1000000)⟩, ⟨areaIndex (4,5,7), true, (96843/1000000)⟩, ⟨areaIndex (0,7,8), false, (500043/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 100, [10, 3, 48], ⟨areaIndex (0,3,6), false, (102523/500000)⟩⟩, ⟨.polynomial 51, [52, 10, 7], ⟨areaIndex (0,4,5), true, (226591/500000)⟩⟩, ⟨.polynomial 101, [621, 50, 19], ⟨areaIndex (3,5,6), true, (16587/40000)⟩⟩, ⟨.polynomial 75, [619, 51, 28], ⟨areaIndex (3,1,7), true, (449577/1000000)⟩⟩, ⟨.polynomial 2, [10, 615, 9], ⟨areaIndex (4,5,1), true, (213651/500000)⟩⟩, ⟨.polynomial 56, [11, 615, 22], ⟨areaIndex (4,5,6), true, (75457/250000)⟩⟩, ⟨.polynomial 102, [7, 9, 63, 15, 16], ⟨areaIndex (0,5,6), true, (31531/125000)⟩⟩, ⟨.polynomial 57, [5, 652, 657, 66, 20], ⟨areaIndex (0,4,1), true, (89627/500000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,4,1), true, (89627/500000)⟩, ⟨areaIndex (0,5,6), true, (31531/125000)⟩, ⟨areaIndex (4,5,6), true, (75457/250000)⟩, ⟨areaIndex (4,5,1), true, (213651/500000)⟩, ⟨areaIndex (3,1,7), true, (449577/1000000)⟩, ⟨areaIndex (3,5,6), true, (16587/40000)⟩, ⟨areaIndex (0,4,5), true, (226591/500000)⟩, ⟨areaIndex (0,3,6), false, (102523/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 103, [39, 34, 631, 5, 24], ⟨areaIndex (3,5,8), true, (31867/200000)⟩⟩, ⟨.polynomial 104, [1, 3, 659, 4, 21], ⟨areaIndex (0,4,5), true, (472529/1000000)⟩⟩, ⟨.polynomial 105, [2, 620, 660, 621, 22], ⟨areaIndex (0,4,7), true, (31873/250000)⟩⟩, ⟨.polynomial 106, [12, 623, 1, 2, 605], ⟨areaIndex (3,4,5), true, (86097/500000)⟩⟩, ⟨.polynomial 79, [5, 628, 657, 9, 23], ⟨areaIndex (0,3,6), true, (45701/250000)⟩⟩, ⟨.polynomial 107, [0, 30, 16, 10, 26], ⟨areaIndex (3,6,7), true, (29699/125000)⟩⟩, ⟨.polynomial 108, [659, 0, 17, 630, 18], ⟨areaIndex (0,3,6), true, (99947/500000)⟩⟩, ⟨.polynomial 108, [14, 19, 18, 631, 660], ⟨areaIndex (3,6,7), false, (123401/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,6,7), false, (123401/500000)⟩, ⟨areaIndex (0,3,6), true, (99947/500000)⟩, ⟨areaIndex (3,6,7), true, (29699/125000)⟩, ⟨areaIndex (0,3,6), true, (45701/250000)⟩, ⟨areaIndex (3,4,5), true, (86097/500000)⟩, ⟨areaIndex (0,4,7), true, (31873/250000)⟩, ⟨areaIndex (0,4,5), true, (472529/1000000)⟩, ⟨areaIndex (3,5,8), true, (31867/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 109, [16, 37, 5, 18, 23], ⟨areaIndex (3,4,7), true, (3827/25000)⟩⟩, ⟨.polynomial 110, [0, 34, 636, 627, 1], ⟨areaIndex (4,5,7), true, (104503/1000000)⟩⟩, ⟨.polynomial 111, [6, 21, 0, 3, 637, 668, 31], ⟨areaIndex (3,4,7), true, (84963/500000)⟩⟩, ⟨.polynomial 112, [630, 4, 15, 669, 0, 664, 27], ⟨areaIndex (3,4,1), true, (604207/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,4,1), true, (604207/1000000)⟩, ⟨areaIndex (3,4,7), true, (84963/500000)⟩, ⟨areaIndex (4,5,7), true, (104503/1000000)⟩, ⟨areaIndex (3,4,7), true, (3827/25000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ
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
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  exact false_of_endpoints (index := areaIndex (3,4,1))
    (l := 0) (u := 50) (low := (604207/1000000)) (high := (603499/1000000))
    hstate75 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmp
