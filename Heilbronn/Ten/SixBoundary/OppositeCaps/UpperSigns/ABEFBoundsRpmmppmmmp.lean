module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmppmmm

/-! The scalar contradiction of the AB/EF route BoundsRpmmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmmppmmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14504953672069/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((13217679809139/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1595141026867/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((12724686809139/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,9) true) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb6 := (Bracket.fact (6,0,9) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (7,0,4) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb9 := (Bracket.fact (3,6,5) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb10 := (Bracket.fact (6,2,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb11 := (Bracket.fact (7,2,5) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,2,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,8,5) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb16 := (Bracket.fact (7,8,0) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,3) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,8,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (3165297931453/5500000000000)⟩, ⟨areaIndex (3,4,9), false, (26438663729/31500500000)⟩, ⟨areaIndex (3,4,5), false, (72232979/125500000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (1245447789/2200000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (26438663729/31500500000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (52706729033/63001000000)⟩, ⟨areaIndex (0,3,7), false, (9222257/12550000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (143750243/251000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (53267021/125500000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (128407532043/302500000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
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
    cap_seed hs (3,5,8) false (3165297931453/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((3165297931453/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (72232979/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((72232979/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1245447789/2200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1245447789/2200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (9222257/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((9222257/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (143750243/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((143750243/251000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (53267021/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-53267021/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (128407532043/302500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-128407532043/302500000000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [93, 77, 91, 84, 23], ⟨areaIndex (0,2,8), true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [84, 73, 82, 78, 20], ⟨areaIndex (0,5,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 2, [94, 59, 92, 66, 16], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [72, 67, 71, 68, 11], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [71, 59, 68, 67, 14], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [74, 52, 73, 53, 8], ⟨areaIndex (2,3,5), true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [88, 46, 86, 49, 26], ⟨areaIndex (4,1,8), true, (125347/1000000)⟩⟩, ⟨.polynomial 7, [3, 46, 71, 60, 22], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (4,1,8), true, (125347/1000000)⟩, ⟨areaIndex (2,3,5), true, (125347/1000000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (0,5,6), true, (120173/1000000)⟩, ⟨areaIndex (0,2,8), true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 41, 72, 46, 9], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 9, [61, 42, 1, 47, 10], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩, ⟨.polynomial 10, [97, 41, 87, 59, 15], ⟨areaIndex (0,5,7), true, (180743/1000000)⟩⟩, ⟨.polynomial 11, [89, 51, 88, 54, 31], ⟨areaIndex (5,1,8), true, (9161/31250)⟩⟩, ⟨.polynomial 12, [6, 51, 72, 65, 27], ⟨areaIndex (3,5,9), true, (129707/1000000)⟩⟩, ⟨.polynomial 13, [63, 44, 62, 1, 18], ⟨areaIndex (5,1,7), true, (115959/1000000)⟩⟩, ⟨.polynomial 14, [104, 51, 88, 80, 23], ⟨areaIndex (0,4,1), true, (28889/250000)⟩⟩, ⟨.polynomial 15, [14, 63, 92, 84, 26], ⟨areaIndex (0,3,8), true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,8), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (28889/250000)⟩, ⟨areaIndex (5,1,7), true, (115959/1000000)⟩, ⟨areaIndex (3,5,9), true, (129707/1000000)⟩, ⟨areaIndex (5,1,8), true, (9161/31250)⟩, ⟨areaIndex (0,5,7), true, (180743/1000000)⟩, ⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 53, 90, 80, 34], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩, ⟨.polynomial 17, [80, 96, 72, 100, 77, 98, 44], ⟨areaIndex (5,6,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 18, [55, 107, 1, 99, 82, 94, 32], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 19, [54, 3, 63, 99, 11, 91, 35], ⟨areaIndex (3,4,6), true, (19251/200000)⟩⟩, ⟨.polynomial 20, [101, 81, 92, 87, 100, 83, 46], ⟨areaIndex (4,6,8), true, (112813/1000000)⟩⟩, ⟨.polynomial 21, [69, 110, 98, 92, 5, 84, 44], ⟨areaIndex (2,6,8), true, (719/6250)⟩⟩, ⟨.polynomial 22, [60, 9, 55, 72, 59, 71, 29], ⟨areaIndex (1,7,9), true, (6731/50000)⟩⟩, ⟨.polynomial 23, [62, 93, 83, 13, 87, 72, 38], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (1,7,9), true, (6731/50000)⟩, ⟨areaIndex (2,6,8), true, (719/6250)⟩, ⟨areaIndex (4,6,8), true, (112813/1000000)⟩, ⟨areaIndex (3,4,6), true, (19251/200000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (5,6,9), true, (112813/1000000)⟩, ⟨areaIndex (2,1,9), true, (55607/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 17, 55, 90, 85, 62, 26], ⟨areaIndex (2,7,8), true, (33477/250000)⟩⟩, ⟨.polynomial 25, [74, 18, 56, 77, 73, 63, 27], ⟨areaIndex (3,7,8), true, (33477/250000)⟩⟩, ⟨.polynomial 26, [22, 8, 18, 89, 94, 68, 39], ⟨areaIndex (3,5,6), true, (33337/250000)⟩⟩, ⟨.polynomial 27, [23, 57, 91, 76, 95, 68, 33], ⟨areaIndex (2,5,7), true, (119253/1000000)⟩⟩, ⟨.polynomial 28, [13, 59, 66, 105, 103, 68, 28], ⟨areaIndex (0,4,7), true, (20001/200000)⟩⟩, ⟨.polynomial 29, [69, 104, 106, 67, 109, 15, 49], ⟨areaIndex (1,7,8), true, (152961/1000000)⟩⟩, ⟨.polynomial 30, [78, 11, 107, 74, 14, 12, 53], ⟨areaIndex (6,8,9), true, (124569/1000000)⟩⟩, ⟨.polynomial 31, [117, 112, 11], ⟨areaIndex (0,3,4), true, (56451/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4), true, (56451/200000)⟩, ⟨areaIndex (6,8,9), true, (124569/1000000)⟩, ⟨areaIndex (1,7,8), true, (152961/1000000)⟩, ⟨areaIndex (0,4,7), true, (20001/200000)⟩, ⟨areaIndex (2,5,7), true, (119253/1000000)⟩, ⟨areaIndex (3,5,6), true, (33337/250000)⟩, ⟨areaIndex (3,7,8), true, (33477/250000)⟩, ⟨areaIndex (2,7,8), true, (33477/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [118, 13, 76], ⟨areaIndex (0,3,9), true, (3763/12500)⟩⟩, ⟨.polynomial 33, [4, 22, 74], ⟨areaIndex (0,4,5), true, (93437/250000)⟩⟩, ⟨.polynomial 34, [115, 106, 13], ⟨areaIndex (0,4,8), true, (298813/1000000)⟩⟩, ⟨.polynomial 35, [24, 52, 66], ⟨areaIndex (0,7,8), false, (9418/15625)⟩⟩, ⟨.polynomial 36, [108, 17, 5], ⟨areaIndex (0,8,9), true, (332609/1000000)⟩⟩, ⟨.polynomial 37, [28, 9, 78], ⟨areaIndex (2,4,5), true, (196481/500000)⟩⟩, ⟨.polynomial 38, [29, 51, 71], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 39, [102, 94, 21], ⟨areaIndex (2,5,9), true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,9), true, (298813/1000000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (196481/500000)⟩, ⟨areaIndex (0,8,9), true, (332609/1000000)⟩, ⟨areaIndex (0,7,8), false, (9418/15625)⟩, ⟨areaIndex (0,4,8), true, (298813/1000000)⟩, ⟨areaIndex (0,4,5), true, (93437/250000)⟩, ⟨areaIndex (0,3,9), true, (3763/12500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [12, 15, 71], ⟨areaIndex (2,5,8), true, (346161/1000000)⟩⟩, ⟨.polynomial 41, [31, 90, 82], ⟨areaIndex (3,4,5), true, (75541/250000)⟩⟩, ⟨.polynomial 42, [32, 18, 75], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩, ⟨.polynomial 43, [92, 17, 74], ⟨areaIndex (3,5,8), true, (79977/250000)⟩⟩, ⟨.polynomial 44, [85, 82, 30], ⟨areaIndex (4,5,1), true, (301959/1000000)⟩⟩, ⟨.polynomial 45, [83, 78, 22], ⟨areaIndex (4,1,9), true, (16031/50000)⟩⟩, ⟨.polynomial 46, [32, 77, 16], ⟨areaIndex (5,1,8), true, (1131/3125)⟩⟩, ⟨.polynomial 47, [12, 74], ⟨areaIndex (2,4,8), true, (97267/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,8), true, (97267/1000000)⟩, ⟨areaIndex (5,1,8), true, (1131/3125)⟩, ⟨areaIndex (4,1,9), true, (16031/50000)⟩, ⟨areaIndex (4,5,1), true, (301959/1000000)⟩, ⟨areaIndex (3,5,8), true, (79977/250000)⟩, ⟨areaIndex (3,4,9), true, (11319/31250)⟩, ⟨areaIndex (3,4,5), true, (75541/250000)⟩, ⟨areaIndex (2,5,8), true, (346161/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [8, 74], ⟨areaIndex (0,5,9), true, (97267/1000000)⟩⟩, ⟨.polynomial 49, [45], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (698041/1000000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (174459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [79, 47, 133, 141, 127, 110, 90], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [79, 116, 51, 142, 21, 49, 11], ⟨areaIndex (3,4,6), true, (77089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [80, 117, 52, 143, 139, 124, 103], ⟨areaIndex (3,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 1, 136, 141, 133, 105, 10], ⟨areaIndex (5,1,6), true, (152877/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,6), true, (152877/1000000)⟩, ⟨areaIndex (3,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,4,6), true, (77089/500000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,5,1), false, (174459/250000)⟩, ⟨areaIndex (3,4,1), false, (698041/1000000)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (0,5,9), true, (97267/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [80, 2, 137, 142, 130, 101, 10], ⟨areaIndex (1,6,9), true, (13883/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [79, 2, 130, 143, 22, 108, 91], ⟨areaIndex (4,6,8), true, (31517/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [79, 102, 39, 144, 47, 107, 88], ⟨areaIndex (5,6,7), true, (102753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [23, 88, 131, 132, 48, 136], ⟨areaIndex (0,5,6), true, (67483/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 29, 41, 132, 153, 129, 128], ⟨areaIndex (2,3,6), true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [76, 102, 33, 52, 130, 112, 17], ⟨areaIndex (3,7,8), true, (76213/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 97, 117, 57, 152, 47, 136], ⟨areaIndex (0,1,6), true, (95393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 96, 117, 54, 153, 48, 137], ⟨areaIndex (0,1,7), true, (100179/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,7), true, (100179/1000000)⟩, ⟨areaIndex (0,1,6), true, (95393/1000000)⟩, ⟨areaIndex (3,7,8), true, (76213/500000)⟩, ⟨areaIndex (2,3,6), true, (22547/200000)⟩, ⟨areaIndex (0,5,6), true, (67483/500000)⟩, ⟨areaIndex (5,6,7), true, (102753/1000000)⟩, ⟨areaIndex (4,6,8), true, (31517/250000)⟩, ⟨areaIndex (1,6,9), true, (13883/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [77, 97, 118, 55, 78, 73], ⟨areaIndex (2,1,7), false, (359751/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [77, 9, 124, 128, 61, 23, 117], ⟨areaIndex (3,4,6), true, (160869/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 13, 122, 125, 26, 98, 96], ⟨areaIndex (5,6,9), true, (126773/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [28, 95, 122, 123, 58, 131], ⟨areaIndex (2,4,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [75, 109, 117, 58, 7, 0, 131], ⟨areaIndex (2,6,7), true, (102967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [76, 110, 118, 59, 137, 133, 29], ⟨areaIndex (2,7,9), true, (70011/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [77, 111, 119, 60, 115, 24, 102], ⟨areaIndex (1,7,9), true, (159833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [78, 112, 120, 61, 115, 106, 4], ⟨areaIndex (6,7,9), true, (12987/100000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (6,7,9), true, (12987/100000)⟩, ⟨areaIndex (1,7,9), true, (159833/1000000)⟩, ⟨areaIndex (2,7,9), true, (70011/200000)⟩, ⟨areaIndex (2,6,7), true, (102967/1000000)⟩, ⟨areaIndex (2,4,6), true, (134953/1000000)⟩, ⟨areaIndex (5,6,9), true, (126773/1000000)⟩, ⟨areaIndex (3,4,6), true, (160869/1000000)⟩, ⟨areaIndex (2,1,7), false, (359751/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [20, 16, 118, 45, 79, 74], ⟨areaIndex (4,5,6), false, (498871/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [78, 104, 11, 122, 57, 90], ⟨areaIndex (0,7,8), false, (575247/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [79, 105, 12, 123, 41, 25, 37], ⟨areaIndex (0,7,9), true, (84113/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [80, 106, 13, 124, 23, 79], ⟨areaIndex (3,1,7), false, (583803/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [81, 107, 14, 125, 126, 29], ⟨areaIndex (5,1,7), true, (3971/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 24, 22, 123, 170, 167, 165], ⟨areaIndex (0,2,6), true, (122629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [80, 1, 116, 119, 159, 18, 15], ⟨areaIndex (0,6,7), true, (100167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 20, 115, 120, 31, 38, 57], ⟨areaIndex (2,7,8), true, (146979/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,7,8), true, (146979/1000000)⟩, ⟨areaIndex (0,6,7), true, (100167/1000000)⟩, ⟨areaIndex (0,2,6), true, (122629/1000000)⟩, ⟨areaIndex (5,1,7), true, (3971/31250)⟩, ⟨areaIndex (3,1,7), false, (583803/1000000)⟩, ⟨areaIndex (0,7,9), true, (84113/500000)⟩, ⟨areaIndex (0,7,8), false, (575247/1000000)⟩, ⟨areaIndex (4,5,6), false, (498871/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [81, 9, 113, 118, 76, 30, 148], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [82, 10, 114, 119, 94, 64], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [83, 11, 115, 120, 134, 39], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩, ⟨.polynomial 52, [5, 164, 15], ⟨areaIndex (0,2,4), true, (175291/500000)⟩⟩, ⟨.polynomial 53, [6, 24, 147], ⟨areaIndex (0,2,5), true, (70119/200000)⟩⟩, ⟨.polynomial 54, [7, 6, 16], ⟨areaIndex (0,2,7), true, (325763/1000000)⟩⟩, ⟨.polynomial 55, [172, 167, 20], ⟨areaIndex (0,3,4), true, (346869/1000000)⟩⟩, ⟨.polynomial 56, [173, 8, 32], ⟨areaIndex (0,3,7), true, (77809/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,7), true, (77809/250000)⟩, ⟨areaIndex (0,3,4), true, (346869/1000000)⟩, ⟨areaIndex (0,2,7), true, (325763/1000000)⟩, ⟨areaIndex (0,2,5), true, (70119/200000)⟩, ⟨areaIndex (0,2,4), true, (175291/500000)⟩, ⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [169, 160, 30], ⟨areaIndex (0,4,8), true, (78017/250000)⟩⟩, ⟨.polynomial 58, [60, 14, 122], ⟨areaIndex (0,4,9), true, (361231/1000000)⟩⟩, ⟨.polynomial 59, [29, 145, 134], ⟨areaIndex (2,3,9), true, (59747/200000)⟩⟩, ⟨.polynomial 60, [154, 150, 35], ⟨areaIndex (2,5,1), true, (338877/1000000)⟩⟩, ⟨.polynomial 61, [64, 12, 123], ⟨areaIndex (2,5,8), true, (5613/15625)⟩⟩, ⟨.polynomial 62, [156, 148, 26], ⟨areaIndex (2,5,9), true, (312773/1000000)⟩⟩, ⟨.polynomial 63, [153, 25, 41], ⟨areaIndex (2,1,7), true, (78509/250000)⟩⟩, ⟨.polynomial 64, [12, 71, 128], ⟨areaIndex (3,4,9), true, (373143/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,9), true, (373143/1000000)⟩, ⟨areaIndex (2,1,7), true, (78509/250000)⟩, ⟨areaIndex (2,5,9), true, (312773/1000000)⟩, ⟨areaIndex (2,5,8), true, (5613/15625)⟩, ⟨areaIndex (2,5,1), true, (338877/1000000)⟩, ⟨areaIndex (2,3,9), true, (59747/200000)⟩, ⟨areaIndex (0,4,9), true, (361231/1000000)⟩, ⟨areaIndex (0,4,8), true, (78017/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [145, 34, 127], ⟨areaIndex (3,5,8), true, (169213/500000)⟩⟩, ⟨.polynomial 66, [143, 141, 40], ⟨areaIndex (3,1,9), true, (32483/100000)⟩⟩, ⟨.polynomial 67, [139, 136, 21], ⟨areaIndex (4,5,1), true, (19567/62500)⟩⟩, ⟨.polynomial 68, [140, 135, 40], ⟨areaIndex (4,5,6), true, (288753/1000000)⟩⟩, ⟨.polynomial 69, [138, 133, 29], ⟨areaIndex (4,1,9), true, (345833/1000000)⟩⟩, ⟨.polynomial 70, [137, 134, 29], ⟨areaIndex (4,6,9), true, (31587/100000)⟩⟩, ⟨.polynomial 71, [25, 133, 72], ⟨areaIndex (5,1,8), true, (373033/1000000)⟩⟩, ⟨.polynomial 0, [196, 180, 18, 87, 126], ⟨areaIndex (0,2,8), true, (118121/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,8), true, (118121/1000000)⟩, ⟨areaIndex (5,1,8), true, (373033/1000000)⟩, ⟨areaIndex (4,6,9), true, (31587/100000)⟩, ⟨areaIndex (4,1,9), true, (345833/1000000)⟩, ⟨areaIndex (4,5,6), true, (288753/1000000)⟩, ⟨areaIndex (4,5,1), true, (19567/62500)⟩, ⟨areaIndex (3,1,9), true, (32483/100000)⟩, ⟨areaIndex (3,5,8), true, (169213/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [20, 178, 194, 14, 129], ⟨areaIndex (0,4,1), true, (28897/250000)⟩⟩, ⟨.polynomial 73, [94, 177, 182, 26, 31], ⟨areaIndex (0,5,6), true, (30013/200000)⟩⟩, ⟨.polynomial 2, [22, 89, 196, 170, 120], ⟨areaIndex (0,2,9), true, (2953/25000)⟩⟩, ⟨.polynomial 3, [176, 171, 16, 59, 115], ⟨areaIndex (2,3,4), true, (26697/250000)⟩⟩, ⟨.polynomial 74, [99, 163, 172, 39, 26], ⟨areaIndex (2,4,6), true, (38357/250000)⟩⟩, ⟨.polynomial 6, [4, 149, 20, 10, 129], ⟨areaIndex (4,1,8), true, (157173/1000000)⟩⟩, ⟨.polynomial 9, [162, 143, 14, 148, 111], ⟨areaIndex (3,4,7), true, (64433/500000)⟩⟩, ⟨.polynomial 13, [161, 142, 160, 8, 116], ⟨areaIndex (5,1,7), true, (32217/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,1,7), true, (32217/250000)⟩, ⟨areaIndex (3,4,7), true, (64433/500000)⟩, ⟨areaIndex (4,1,8), true, (157173/1000000)⟩, ⟨areaIndex (2,4,6), true, (38357/250000)⟩, ⟨areaIndex (2,3,4), true, (26697/250000)⟩, ⟨areaIndex (0,2,9), true, (2953/25000)⟩, ⟨areaIndex (0,5,6), true, (30013/200000)⟩, ⟨areaIndex (0,4,1), true, (28897/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [202, 11, 186, 178, 121], ⟨areaIndex (0,4,1), true, (25307/200000)⟩⟩, ⟨.polynomial 15, [9, 16, 190, 182, 124], ⟨areaIndex (0,3,8), true, (31131/250000)⟩⟩, ⟨.polynomial 16, [7, 13, 188, 178, 132], ⟨areaIndex (2,1,9), true, (62783/500000)⟩⟩, ⟨.polynomial 17, [178, 25, 170, 81, 21, 196, 142], ⟨areaIndex (5,6,9), true, (70609/500000)⟩⟩, ⟨.polynomial 75, [15, 202, 18, 197, 20, 53, 65], ⟨areaIndex (0,6,9), true, (28069/200000)⟩⟩, ⟨.polynomial 20, [198, 24, 189, 79, 28, 180, 143], ⟨areaIndex (4,6,8), true, (35861/250000)⟩⟩, ⟨.polynomial 21, [21, 40, 195, 57, 4, 181, 141], ⟨areaIndex (2,6,8), true, (149823/1000000)⟩⟩, ⟨.polynomial 23, [158, 38, 25, 8, 183, 168, 134], ⟨areaIndex (3,7,9), true, (33939/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,7,9), true, (33939/200000)⟩, ⟨areaIndex (2,6,8), true, (149823/1000000)⟩, ⟨areaIndex (4,6,8), true, (35861/250000)⟩, ⟨areaIndex (0,6,9), true, (28069/200000)⟩, ⟨areaIndex (5,6,9), true, (70609/500000)⟩, ⟨areaIndex (2,1,9), true, (62783/500000)⟩, ⟨areaIndex (0,3,8), true, (31131/250000)⟩, ⟨areaIndex (0,4,1), true, (25307/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [92, 10, 151, 186, 27, 158, 122], ⟨areaIndex (2,7,8), true, (79591/500000)⟩⟩, ⟨.polynomial 26, [13, 5, 25, 184, 30, 21, 134], ⟨areaIndex (3,5,6), true, (155213/1000000)⟩⟩, ⟨.polynomial 27, [14, 152, 186, 171, 31, 163, 128], ⟨areaIndex (2,5,7), true, (121833/1000000)⟩⟩, ⟨.polynomial 28, [10, 154, 161, 200, 59, 163, 123], ⟨areaIndex (0,4,7), true, (102017/1000000)⟩⟩, ⟨.polynomial 29, [164, 60, 201, 162, 35, 12, 144], ⟨areaIndex (1,7,8), true, (41331/250000)⟩⟩, ⟨.polynomial 30, [28, 8, 202, 169, 11, 9, 148], ⟨areaIndex (6,8,9), true, (9243/62500)⟩⟩, ⟨.polynomial 32, [212, 9, 170], ⟨areaIndex (0,3,9), true, (65269/200000)⟩⟩, ⟨.polynomial 33, [3, 116, 168], ⟨areaIndex (0,4,5), true, (4697/12500)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,4,5), true, (4697/12500)⟩, ⟨areaIndex (0,3,9), true, (65269/200000)⟩, ⟨areaIndex (6,8,9), true, (9243/62500)⟩, ⟨areaIndex (1,7,8), true, (41331/250000)⟩, ⟨areaIndex (0,4,7), true, (102017/1000000)⟩, ⟨areaIndex (2,5,7), true, (121833/1000000)⟩, ⟨areaIndex (3,5,6), true, (155213/1000000)⟩, ⟨areaIndex (2,7,8), true, (79591/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [209, 200, 10], ⟨areaIndex (0,4,8), true, (82361/250000)⟩⟩, ⟨.polynomial 36, [201, 12, 3], ⟨areaIndex (0,8,9), true, (381233/1000000)⟩⟩, ⟨.polynomial 37, [121, 7, 171], ⟨areaIndex (2,4,5), true, (197771/500000)⟩⟩, ⟨.polynomial 39, [194, 186, 15], ⟨areaIndex (2,5,9), true, (163609/500000)⟩⟩, ⟨.polynomial 40, [9, 11, 163], ⟨areaIndex (2,5,8), true, (74803/200000)⟩⟩, ⟨.polynomial 41, [22, 182, 174], ⟨areaIndex (3,4,5), true, (157433/500000)⟩⟩, ⟨.polynomial 42, [23, 14, 167], ⟨areaIndex (3,4,9), true, (391561/1000000)⟩⟩, ⟨.polynomial 44, [176, 173, 23], ⟨areaIndex (4,5,1), true, (78717/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,5,1), true, (78717/250000)⟩, ⟨areaIndex (3,4,9), true, (391561/1000000)⟩, ⟨areaIndex (3,4,5), true, (157433/500000)⟩, ⟨areaIndex (2,5,8), true, (74803/200000)⟩, ⟨areaIndex (2,5,9), true, (163609/500000)⟩, ⟨areaIndex (2,4,5), true, (197771/500000)⟩, ⟨areaIndex (0,8,9), true, (381233/1000000)⟩, ⟨areaIndex (0,4,8), true, (82361/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [24, 167, 11], ⟨areaIndex (5,1,8), true, (48399/125000)⟩⟩, ⟨.polynomial 47, [8, 164], ⟨areaIndex (2,4,8), true, (53619/500000)⟩⟩, ⟨.polynomial 76, [52, 64], ⟨areaIndex (0,2,8), true, (142581/1000000)⟩⟩, ⟨.polynomial 48, [7, 165], ⟨areaIndex (0,5,9), true, (106513/1000000)⟩⟩, ⟨.polynomial 77, [54, 58], ⟨areaIndex (0,2,9), true, (142569/1000000)⟩⟩, ⟨.polynomial 49, [33], ⟨areaIndex (2,3,1), true, (26697/250000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (171283/250000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (342567/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,5,1), false, (342567/500000)⟩, ⟨areaIndex (3,4,1), false, (171283/250000)⟩, ⟨areaIndex (2,3,1), true, (26697/250000)⟩, ⟨areaIndex (0,2,9), true, (142569/1000000)⟩, ⟨areaIndex (0,5,9), true, (106513/1000000)⟩, ⟨areaIndex (0,2,8), true, (142581/1000000)⟩, ⟨areaIndex (2,4,8), true, (53619/500000)⟩, ⟨areaIndex (5,1,8), true, (48399/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [171, 35, 225, 66, 222, 52, 8], ⟨areaIndex (5,1,6), true, (165571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [172, 36, 226, 67, 81, 50, 183], ⟨areaIndex (1,6,7), true, (31097/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [172, 209, 40, 68, 59, 38, 12], ⟨areaIndex (3,4,6), true, (176127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [173, 210, 41, 69, 59, 66, 196], ⟨areaIndex (3,6,7), true, (130817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [172, 1, 229, 234, 222, 50, 47], ⟨areaIndex (1,6,9), true, (146701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [165, 23, 32, 221, 242, 218, 58], ⟨areaIndex (2,3,6), true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [165, 191, 27, 141, 219, 201, 53], ⟨areaIndex (3,7,8), true, (39319/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [164, 49, 206, 42, 241, 38, 225], ⟨areaIndex (0,1,6), true, (48279/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,1,6), true, (48279/500000)⟩, ⟨areaIndex (3,7,8), true, (39319/250000)⟩, ⟨areaIndex (2,3,6), true, (114829/1000000)⟩, ⟨areaIndex (1,6,9), true, (146701/1000000)⟩, ⟨areaIndex (3,6,7), true, (130817/1000000)⟩, ⟨areaIndex (3,4,6), true, (176127/1000000)⟩, ⟨areaIndex (1,6,7), true, (31097/250000)⟩, ⟨areaIndex (5,1,6), true, (165571/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [165, 185, 82, 143, 242, 39, 226], ⟨areaIndex (0,1,7), true, (106393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [160, 194, 202, 42, 3, 44, 216], ⟨areaIndex (2,6,7), true, (106291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [161, 195, 203, 43, 63, 218, 22], ⟨areaIndex (2,7,9), true, (368979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [162, 196, 204, 44, 12, 11], ⟨areaIndex (3,1,7), false, (574429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [163, 197, 205, 45, 58, 55, 188], ⟨areaIndex (1,7,9), true, (10707/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [164, 198, 206, 46, 201, 55, 41], ⟨areaIndex (6,7,9), true, (139807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 13, 204, 36, 165, 160], ⟨areaIndex (4,5,6), false, (62181/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [164, 190, 8, 208, 45, 176], ⟨areaIndex (0,7,8), false, (71637/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,7,8), false, (71637/125000)⟩, ⟨areaIndex (4,5,6), false, (62181/125000)⟩, ⟨areaIndex (6,7,9), true, (139807/1000000)⟩, ⟨areaIndex (1,7,9), true, (10707/62500)⟩, ⟨areaIndex (3,1,7), false, (574429/1000000)⟩, ⟨areaIndex (2,7,9), true, (368979/1000000)⟩, ⟨areaIndex (2,6,7), true, (106291/1000000)⟩, ⟨areaIndex (0,1,7), true, (106393/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [165, 191, 9, 209, 33, 20, 30], ⟨areaIndex (0,7,9), true, (18643/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [166, 192, 10, 210, 211, 24], ⟨areaIndex (5,1,7), true, (32789/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [6, 16, 14, 208, 255, 252, 76], ⟨areaIndex (0,2,6), true, (32671/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [165, 1, 201, 204, 244, 57, 11], ⟨areaIndex (0,6,7), true, (20559/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 105, 200, 205, 26, 31, 45], ⟨areaIndex (2,7,8), true, (82537/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [166, 8, 198, 203, 57, 23, 74], ⟨areaIndex (2,3,7), true, (137801/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [167, 9, 199, 204, 179, 51], ⟨areaIndex (2,7,9), false, (286483/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [168, 10, 200, 205, 219, 32], ⟨areaIndex (3,4,7), true, (65921/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,7), true, (65921/500000)⟩, ⟨areaIndex (2,7,9), false, (286483/500000)⟩, ⟨areaIndex (2,3,7), true, (137801/1000000)⟩, ⟨areaIndex (2,7,8), true, (82537/500000)⟩, ⟨areaIndex (0,6,7), true, (20559/200000)⟩, ⟨areaIndex (0,2,6), true, (32671/250000)⟩, ⟨areaIndex (5,1,7), true, (32789/250000)⟩, ⟨areaIndex (0,7,9), true, (18643/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [5, 4, 14], ⟨areaIndex (0,2,7), true, (33977/100000)⟩⟩, ⟨.polynomial 55, [255, 250, 22], ⟨areaIndex (0,3,4), true, (362127/1000000)⟩⟩, ⟨.polynomial 56, [256, 6, 22], ⟨areaIndex (0,3,7), true, (81653/250000)⟩⟩, ⟨.polynomial 58, [47, 10, 204], ⟨areaIndex (0,4,9), true, (381447/1000000)⟩⟩, ⟨.polynomial 59, [22, 227, 216], ⟨areaIndex (2,3,9), true, (300829/1000000)⟩⟩, ⟨.polynomial 60, [236, 232, 28], ⟨areaIndex (2,5,1), true, (351571/1000000)⟩⟩, ⟨.polynomial 61, [51, 9, 205], ⟨areaIndex (2,5,8), true, (379907/1000000)⟩⟩, ⟨.polynomial 63, [234, 21, 29], ⟨areaIndex (2,1,7), true, (323679/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,1,7), true, (323679/1000000)⟩, ⟨areaIndex (2,5,8), true, (379907/1000000)⟩, ⟨areaIndex (2,5,1), true, (351571/1000000)⟩, ⟨areaIndex (2,3,9), true, (300829/1000000)⟩, ⟨areaIndex (0,4,9), true, (381447/1000000)⟩, ⟨areaIndex (0,3,7), true, (81653/250000)⟩, ⟨areaIndex (0,3,4), true, (362127/1000000)⟩, ⟨areaIndex (0,2,7), true, (33977/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [8, 56, 209], ⟨areaIndex (3,4,9), true, (394537/1000000)⟩⟩, ⟨.polynomial 65, [226, 26, 208], ⟨areaIndex (3,5,8), true, (85819/250000)⟩⟩, ⟨.polynomial 66, [224, 222, 29], ⟨areaIndex (3,1,9), true, (332701/1000000)⟩⟩, ⟨.polynomial 67, [220, 217, 17], ⟨areaIndex (4,5,1), true, (79289/250000)⟩⟩, ⟨.polynomial 69, [218, 213, 23], ⟨areaIndex (4,1,9), true, (5583/15625)⟩⟩, ⟨.polynomial 70, [217, 214, 23], ⟨areaIndex (4,6,9), true, (325807/1000000)⟩⟩, ⟨.polynomial 71, [20, 213, 57], ⟨areaIndex (5,1,8), true, (9737/25000)⟩⟩, ⟨.polynomial 73, [172, 255, 260, 19, 23], ⟨areaIndex (0,5,6), true, (153811/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,5,6), true, (153811/1000000)⟩, ⟨areaIndex (5,1,8), true, (9737/25000)⟩, ⟨areaIndex (4,6,9), true, (325807/1000000)⟩, ⟨areaIndex (4,1,9), true, (5583/15625)⟩, ⟨areaIndex (4,5,1), true, (79289/250000)⟩, ⟨areaIndex (3,1,9), true, (332701/1000000)⟩, ⟨areaIndex (3,5,8), true, (85819/250000)⟩, ⟨areaIndex (3,4,9), true, (394537/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 3, [253, 248, 11, 46, 192], ⟨areaIndex (2,3,4), true, (55221/500000)⟩⟩, ⟨.polynomial 74, [176, 240, 249, 31, 18], ⟨areaIndex (2,4,6), true, (6323/40000)⟩⟩, ⟨.polynomial 6, [73, 226, 57, 6, 206], ⟨areaIndex (4,1,8), true, (84241/500000)⟩⟩, ⟨.polynomial 9, [239, 220, 10, 225, 188], ⟨areaIndex (3,4,7), true, (132323/1000000)⟩⟩, ⟨.polynomial 13, [238, 219, 237, 5, 193], ⟨areaIndex (5,1,7), true, (65763/500000)⟩⟩, ⟨.polynomial 14, [279, 8, 263, 255, 198], ⟨areaIndex (0,4,1), true, (128421/1000000)⟩⟩, ⟨.polynomial 15, [51, 12, 267, 259, 201], ⟨areaIndex (0,3,8), true, (135211/1000000)⟩⟩, ⟨.polynomial 16, [50, 10, 265, 255, 209], ⟨areaIndex (2,1,9), true, (13759/100000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,1,9), true, (13759/100000)⟩, ⟨areaIndex (0,3,8), true, (135211/1000000)⟩, ⟨areaIndex (0,4,1), true, (128421/1000000)⟩, ⟨areaIndex (5,1,7), true, (65763/500000)⟩, ⟨areaIndex (3,4,7), true, (132323/1000000)⟩, ⟨areaIndex (4,1,8), true, (84241/500000)⟩, ⟨areaIndex (2,4,6), true, (6323/40000)⟩, ⟨areaIndex (2,3,4), true, (55221/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [255, 20, 247, 64, 60, 273, 219], ⟨areaIndex (5,6,9), true, (146161/1000000)⟩⟩, ⟨.polynomial 75, [12, 279, 14, 274, 16, 41, 50], ⟨areaIndex (0,6,9), true, (29853/200000)⟩⟩, ⟨.polynomial 20, [275, 19, 266, 63, 65, 257, 220], ⟨areaIndex (4,6,8), true, (3723/25000)⟩⟩, ⟨.polynomial 21, [17, 32, 272, 45, 4, 258, 218], ⟨areaIndex (2,6,8), true, (156449/1000000)⟩⟩, ⟨.polynomial 23, [235, 30, 64, 8, 260, 245, 211], ⟨areaIndex (3,7,9), true, (174863/1000000)⟩⟩, ⟨.polynomial 24, [74, 10, 228, 263, 22, 235, 199], ⟨areaIndex (2,7,8), true, (165621/1000000)⟩⟩, ⟨.polynomial 26, [13, 5, 21, 261, 25, 98, 211], ⟨areaIndex (3,5,6), true, (19923/125000)⟩⟩, ⟨.polynomial 27, [14, 229, 263, 248, 26, 240, 205], ⟨areaIndex (2,5,7), true, (122469/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,7), true, (122469/1000000)⟩, ⟨areaIndex (3,5,6), true, (19923/125000)⟩, ⟨areaIndex (2,7,8), true, (165621/1000000)⟩, ⟨areaIndex (3,7,9), true, (174863/1000000)⟩, ⟨areaIndex (2,6,8), true, (156449/1000000)⟩, ⟨areaIndex (4,6,8), true, (3723/25000)⟩, ⟨areaIndex (0,6,9), true, (29853/200000)⟩, ⟨areaIndex (5,6,9), true, (146161/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [10, 231, 238, 277, 47, 240, 200], ⟨areaIndex (0,4,7), true, (20583/200000)⟩⟩, ⟨.polynomial 29, [241, 48, 278, 239, 72, 12, 221], ⟨areaIndex (1,7,8), true, (42669/250000)⟩⟩, ⟨.polynomial 30, [24, 8, 279, 246, 11, 9, 225], ⟨areaIndex (6,8,9), true, (154643/1000000)⟩⟩, ⟨.polynomial 32, [289, 9, 247], ⟨areaIndex (0,3,9), true, (67053/200000)⟩⟩, ⟨.polynomial 33, [3, 193, 245], ⟨areaIndex (0,4,5), true, (188329/500000)⟩⟩, ⟨.polynomial 34, [286, 277, 10], ⟨areaIndex (0,4,8), true, (8373/25000)⟩⟩, ⟨.polynomial 36, [278, 12, 3], ⟨areaIndex (0,8,9), true, (99227/250000)⟩⟩, ⟨.polynomial 37, [198, 7, 248], ⟨areaIndex (2,4,5), true, (198089/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,4,5), true, (198089/500000)⟩, ⟨areaIndex (0,8,9), true, (99227/250000)⟩, ⟨areaIndex (0,4,8), true, (8373/25000)⟩, ⟨areaIndex (0,4,5), true, (188329/500000)⟩, ⟨areaIndex (0,3,9), true, (67053/200000)⟩, ⟨areaIndex (6,8,9), true, (154643/1000000)⟩, ⟨areaIndex (1,7,8), true, (42669/250000)⟩, ⟨areaIndex (0,4,7), true, (20583/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [271, 263, 15], ⟨areaIndex (2,5,9), true, (332161/1000000)⟩⟩, ⟨.polynomial 40, [9, 11, 240], ⟨areaIndex (2,5,8), true, (38109/100000)⟩⟩, ⟨.polynomial 41, [22, 259, 251], ⟨areaIndex (3,4,5), true, (318323/1000000)⟩⟩, ⟨.polynomial 42, [23, 14, 244], ⟨areaIndex (3,4,9), true, (200093/500000)⟩⟩, ⟨.polynomial 44, [253, 250, 23], ⟨areaIndex (4,5,1), true, (158763/500000)⟩⟩, ⟨.polynomial 46, [24, 244, 11], ⟨areaIndex (5,1,8), true, (197601/500000)⟩⟩, ⟨.polynomial 47, [8, 241], ⟨areaIndex (2,4,8), true, (5451/50000)⟩⟩, ⟨.polynomial 76, [46, 55], ⟨areaIndex (0,2,8), true, (149427/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,2,8), true, (149427/1000000)⟩, ⟨areaIndex (2,4,8), true, (5451/50000)⟩, ⟨areaIndex (5,1,8), true, (197601/500000)⟩, ⟨areaIndex (4,5,1), true, (158763/500000)⟩, ⟨areaIndex (3,4,9), true, (200093/500000)⟩, ⟨areaIndex (3,4,5), true, (318323/1000000)⟩, ⟨areaIndex (2,5,8), true, (38109/100000)⟩, ⟨areaIndex (2,5,9), true, (332161/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [7, 242], ⟨areaIndex (0,5,9), true, (54061/500000)⟩⟩, ⟨.polynomial 77, [48, 50], ⟨areaIndex (0,2,9), true, (14947/100000)⟩⟩, ⟨.polynomial 49, [33], ⟨areaIndex (2,3,1), true, (55221/500000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (341237/500000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (681677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [248, 35, 302, 58, 299, 47, 8], ⟨areaIndex (5,1,6), true, (1363/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [249, 36, 303, 59, 69, 46, 260], ⟨areaIndex (1,6,7), true, (127159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [250, 37, 304, 60, 297, 31, 42], ⟨areaIndex (1,6,9), true, (149069/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,6,9), true, (149069/1000000)⟩, ⟨areaIndex (1,6,7), true, (127159/1000000)⟩, ⟨areaIndex (5,1,6), true, (1363/8000)⟩, ⟨areaIndex (3,5,1), false, (681677/1000000)⟩, ⟨areaIndex (3,4,1), false, (341237/500000)⟩, ⟨areaIndex (2,3,1), true, (55221/500000)⟩, ⟨areaIndex (0,2,9), true, (14947/100000)⟩, ⟨areaIndex (0,5,9), true, (54061/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [250, 287, 40, 61, 54, 39, 13], ⟨areaIndex (3,4,6), true, (22967/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [251, 288, 41, 62, 54, 59, 274], ⟨areaIndex (3,6,7), true, (134473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [242, 23, 32, 298, 319, 295, 53], ⟨areaIndex (2,3,6), true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [242, 268, 27, 218, 296, 278, 49], ⟨areaIndex (3,7,8), true, (79273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [241, 46, 283, 42, 318, 38, 302], ⟨areaIndex (0,1,6), true, (48379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [242, 262, 74, 220, 319, 39, 303], ⟨areaIndex (0,1,7), true, (107911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [237, 271, 279, 42, 3, 44, 293], ⟨areaIndex (2,6,7), true, (107077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [238, 272, 280, 43, 58, 295, 22], ⟨areaIndex (2,7,9), true, (371561/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,7,9), true, (371561/1000000)⟩, ⟨areaIndex (2,6,7), true, (107077/1000000)⟩, ⟨areaIndex (0,1,7), true, (107911/1000000)⟩, ⟨areaIndex (0,1,6), true, (48379/500000)⟩, ⟨areaIndex (3,7,8), true, (79273/500000)⟩, ⟨areaIndex (2,3,6), true, (115051/1000000)⟩, ⟨areaIndex (3,6,7), true, (134473/1000000)⟩, ⟨areaIndex (3,4,6), true, (22967/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [239, 273, 281, 44, 12, 11], ⟨areaIndex (3,1,7), false, (35751/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [240, 274, 282, 45, 54, 52, 265], ⟨areaIndex (1,7,9), true, (174439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [241, 275, 283, 46, 278, 52, 41], ⟨areaIndex (6,7,9), true, (142839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 13, 281, 36, 242, 237], ⟨areaIndex (4,5,6), false, (124263/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [241, 267, 8, 285, 45, 253], ⟨areaIndex (0,7,8), false, (571369/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [242, 268, 9, 286, 33, 20, 30], ⟨areaIndex (0,7,9), true, (95747/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [243, 269, 10, 287, 288, 24], ⟨areaIndex (5,1,7), true, (2649/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [6, 16, 13, 285, 332, 329, 70], ⟨areaIndex (0,2,6), true, (416/3125)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,2,6), true, (416/3125)⟩, ⟨areaIndex (5,1,7), true, (2649/20000)⟩, ⟨areaIndex (0,7,9), true, (95747/500000)⟩, ⟨areaIndex (0,7,8), false, (571369/1000000)⟩, ⟨areaIndex (4,5,6), false, (124263/250000)⟩, ⟨areaIndex (6,7,9), true, (142839/1000000)⟩, ⟨areaIndex (1,7,9), true, (174439/1000000)⟩, ⟨areaIndex (3,1,7), false, (35751/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [242, 1, 278, 281, 321, 56, 11], ⟨areaIndex (0,6,7), true, (12929/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 182, 277, 282, 26, 31, 45], ⟨areaIndex (2,7,8), true, (168799/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [243, 8, 275, 280, 57, 23, 69], ⟨areaIndex (2,3,7), true, (141203/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [244, 9, 276, 281, 256, 51], ⟨areaIndex (2,7,9), false, (571023/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [245, 10, 277, 282, 296, 32], ⟨areaIndex (3,4,7), true, (26647/200000)⟩⟩, ⟨.polynomial 54, [5, 4, 14], ⟨areaIndex (0,2,7), true, (343629/1000000)⟩⟩, ⟨.polynomial 55, [332, 327, 21], ⟨areaIndex (0,3,4), true, (46217/125000)⟩⟩, ⟨.polynomial 56, [333, 6, 21], ⟨areaIndex (0,3,7), true, (66181/200000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,7), true, (66181/200000)⟩, ⟨areaIndex (0,3,4), true, (46217/125000)⟩, ⟨areaIndex (0,2,7), true, (343629/1000000)⟩, ⟨areaIndex (3,4,7), true, (26647/200000)⟩, ⟨areaIndex (2,7,9), false, (571023/1000000)⟩, ⟨areaIndex (2,3,7), true, (141203/1000000)⟩, ⟨areaIndex (2,7,8), true, (168799/1000000)⟩, ⟨areaIndex (0,6,7), true, (12929/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [47, 10, 281], ⟨areaIndex (0,4,9), true, (387409/1000000)⟩⟩, ⟨.polynomial 59, [22, 304, 293], ⟨areaIndex (2,3,9), true, (301051/1000000)⟩⟩, ⟨.polynomial 60, [313, 309, 28], ⟨areaIndex (2,5,1), true, (2851/8000)⟩⟩, ⟨.polynomial 61, [51, 9, 282], ⟨areaIndex (2,5,8), true, (96067/250000)⟩⟩, ⟨.polynomial 63, [311, 21, 29], ⟨areaIndex (2,1,7), true, (81809/250000)⟩⟩, ⟨.polynomial 64, [8, 56, 286], ⟨areaIndex (3,4,9), true, (200549/500000)⟩⟩, ⟨.polynomial 65, [303, 26, 285], ⟨areaIndex (3,5,8), true, (172273/500000)⟩⟩, ⟨.polynomial 66, [301, 299, 31], ⟨areaIndex (3,1,9), true, (335069/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,1,9), true, (335069/1000000)⟩, ⟨areaIndex (3,5,8), true, (172273/500000)⟩, ⟨areaIndex (3,4,9), true, (200549/500000)⟩, ⟨areaIndex (2,1,7), true, (81809/250000)⟩, ⟨areaIndex (2,5,8), true, (96067/250000)⟩, ⟨areaIndex (2,5,1), true, (2851/8000)⟩, ⟨areaIndex (2,3,9), true, (301051/1000000)⟩, ⟨areaIndex (0,4,9), true, (387409/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 69, [294, 289, 22], ⟨areaIndex (4,1,9), true, (360439/1000000)⟩⟩, ⟨.polynomial 70, [293, 290, 22], ⟨areaIndex (4,6,9), true, (328839/1000000)⟩⟩, ⟨.polynomial 71, [19, 289, 56], ⟨areaIndex (5,1,8), true, (198063/500000)⟩⟩, ⟨.polynomial 73, [248, 331, 336, 18, 22], ⟨areaIndex (0,5,6), true, (3101/20000)⟩⟩, ⟨.polynomial 3, [329, 324, 10, 45, 268], ⟨areaIndex (2,3,4), true, (111081/1000000)⟩⟩, ⟨.polynomial 74, [252, 316, 325, 30, 17], ⟨areaIndex (2,4,6), true, (9973/62500)⟩⟩, ⟨.polynomial 9, [314, 295, 8, 300, 263], ⟨areaIndex (3,4,7), true, (133383/1000000)⟩⟩, ⟨.polynomial 13, [313, 294, 312, 4, 268], ⟨areaIndex (5,1,7), true, (663/5000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (5,1,7), true, (663/5000)⟩, ⟨areaIndex (3,4,7), true, (133383/1000000)⟩, ⟨areaIndex (2,4,6), true, (9973/62500)⟩, ⟨areaIndex (2,3,4), true, (111081/1000000)⟩, ⟨areaIndex (0,5,6), true, (3101/20000)⟩, ⟨areaIndex (5,1,8), true, (198063/500000)⟩, ⟨areaIndex (4,6,9), true, (328839/1000000)⟩, ⟨areaIndex (4,1,9), true, (360439/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [354, 7, 338, 330, 273], ⟨areaIndex (0,4,1), true, (64467/500000)⟩⟩, ⟨.polynomial 15, [49, 10, 342, 334, 276], ⟨areaIndex (0,3,8), true, (138237/1000000)⟩⟩, ⟨.polynomial 16, [48, 9, 340, 330, 284], ⟨areaIndex (2,1,9), true, (28217/200000)⟩⟩, ⟨.polynomial 17, [330, 18, 322, 62, 58, 348, 294], ⟨areaIndex (5,6,9), true, (18469/125000)⟩⟩, ⟨.polynomial 75, [11, 354, 12, 349, 14, 39, 48], ⟨areaIndex (0,6,9), true, (151641/1000000)⟩⟩, ⟨.polynomial 20, [350, 17, 341, 61, 63, 332, 295], ⟨areaIndex (4,6,8), true, (150331/1000000)⟩⟩, ⟨.polynomial 21, [15, 30, 347, 43, 4, 333, 293], ⟨areaIndex (2,6,8), true, (39523/250000)⟩⟩, ⟨.polynomial 23, [310, 28, 62, 8, 335, 320, 286], ⟨areaIndex (3,7,9), true, (8839/50000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,7,9), true, (8839/50000)⟩, ⟨areaIndex (2,6,8), true, (39523/250000)⟩, ⟨areaIndex (4,6,8), true, (150331/1000000)⟩, ⟨areaIndex (0,6,9), true, (151641/1000000)⟩, ⟨areaIndex (5,6,9), true, (18469/125000)⟩, ⟨areaIndex (2,1,9), true, (28217/200000)⟩, ⟨areaIndex (0,3,8), true, (138237/1000000)⟩, ⟨areaIndex (0,4,1), true, (64467/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [11, 4, 18, 335, 22, 172, 285], ⟨areaIndex (3,5,6), true, (160461/1000000)⟩⟩, ⟨.polynomial 27, [12, 303, 337, 322, 23, 314, 279], ⟨areaIndex (2,5,7), true, (24513/200000)⟩⟩, ⟨.polynomial 28, [9, 305, 312, 351, 44, 314, 274], ⟨areaIndex (0,4,7), true, (5157/50000)⟩⟩, ⟨.polynomial 29, [315, 45, 352, 313, 69, 11, 295], ⟨areaIndex (1,7,8), true, (86223/500000)⟩⟩, ⟨.polynomial 30, [21, 7, 353, 320, 10, 8, 299], ⟨areaIndex (6,8,9), true, (39137/250000)⟩⟩, ⟨.polynomial 32, [363, 8, 321], ⟨areaIndex (0,3,9), true, (337641/1000000)⟩⟩, ⟨.polynomial 33, [3, 267, 319], ⟨areaIndex (0,4,5), true, (376883/1000000)⟩⟩, ⟨.polynomial 34, [360, 351, 9], ⟨areaIndex (0,4,8), true, (336331/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,8), true, (336331/1000000)⟩, ⟨areaIndex (0,4,5), true, (376883/1000000)⟩, ⟨areaIndex (0,3,9), true, (337641/1000000)⟩, ⟨areaIndex (6,8,9), true, (39137/250000)⟩, ⟨areaIndex (1,7,8), true, (86223/500000)⟩, ⟨areaIndex (0,4,7), true, (5157/50000)⟩, ⟨areaIndex (2,5,7), true, (24513/200000)⟩, ⟨areaIndex (3,5,6), true, (160461/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 36, [352, 11, 3], ⟨areaIndex (0,8,9), true, (401189/1000000)⟩⟩, ⟨.polynomial 37, [272, 7, 322], ⟨areaIndex (2,4,5), true, (198137/500000)⟩⟩, ⟨.polynomial 39, [345, 337, 14], ⟨areaIndex (2,5,9), true, (41719/125000)⟩⟩, ⟨.polynomial 40, [9, 41, 314], ⟨areaIndex (2,5,8), true, (96091/250000)⟩⟩, ⟨.polynomial 41, [21, 333, 325], ⟨areaIndex (3,4,5), true, (319383/1000000)⟩⟩, ⟨.polynomial 42, [22, 13, 318], ⟨areaIndex (3,4,9), true, (403163/1000000)⟩⟩, ⟨.polynomial 44, [327, 324, 22], ⟨areaIndex (4,5,1), true, (1593/5000)⟩⟩, ⟨.polynomial 46, [23, 318, 11], ⟨areaIndex (5,1,8), true, (199023/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,1,8), true, (199023/500000)⟩, ⟨areaIndex (4,5,1), true, (1593/5000)⟩, ⟨areaIndex (3,4,9), true, (403163/1000000)⟩, ⟨areaIndex (3,4,5), true, (319383/1000000)⟩, ⟨areaIndex (2,5,8), true, (96091/250000)⟩, ⟨areaIndex (2,5,9), true, (41719/125000)⟩, ⟨areaIndex (2,4,5), true, (198137/500000)⟩, ⟨areaIndex (0,8,9), true, (401189/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [8, 315], ⟨areaIndex (2,4,8), true, (2737/25000)⟩⟩, ⟨.polynomial 76, [43, 52], ⟨areaIndex (0,2,8), true, (18963/125000)⟩⟩, ⟨.polynomial 48, [7, 316], ⟨areaIndex (0,5,9), true, (679/6250)⟩⟩, ⟨.polynomial 77, [45, 47], ⟨areaIndex (0,2,9), true, (7591/50000)⟩⟩, ⟨.polynomial 49, [31], ⟨areaIndex (2,3,1), true, (111081/1000000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (3407/5000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (680617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [322, 33, 376, 55, 373, 44, 8], ⟨areaIndex (5,1,6), true, (86011/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,1,6), true, (86011/500000)⟩, ⟨areaIndex (3,5,1), false, (680617/1000000)⟩, ⟨areaIndex (3,4,1), false, (3407/5000)⟩, ⟨areaIndex (2,3,1), true, (111081/1000000)⟩, ⟨areaIndex (0,2,9), true, (7591/50000)⟩, ⟨areaIndex (0,5,9), true, (679/6250)⟩, ⟨areaIndex (0,2,8), true, (18963/125000)⟩, ⟨areaIndex (2,4,8), true, (2737/25000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [323, 34, 377, 56, 66, 43, 334], ⟨areaIndex (1,6,7), true, (128019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [324, 35, 378, 57, 371, 30, 40], ⟨areaIndex (1,6,9), true, (151077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [324, 361, 38, 58, 51, 37, 13], ⟨areaIndex (3,4,6), true, (18613/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [325, 362, 39, 59, 51, 56, 348], ⟨areaIndex (3,6,7), true, (135897/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [316, 23, 31, 372, 393, 369, 50], ⟨areaIndex (2,3,6), true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [316, 342, 27, 292, 370, 352, 46], ⟨areaIndex (3,7,8), true, (158879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [315, 44, 357, 40, 392, 37, 376], ⟨areaIndex (0,1,6), true, (24203/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [316, 336, 71, 294, 393, 38, 377], ⟨areaIndex (0,1,7), true, (108233/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,1,7), true, (108233/1000000)⟩, ⟨areaIndex (0,1,6), true, (24203/250000)⟩, ⟨areaIndex (3,7,8), true, (158879/1000000)⟩, ⟨areaIndex (2,3,6), true, (4603/40000)⟩, ⟨areaIndex (3,6,7), true, (135897/1000000)⟩, ⟨areaIndex (3,4,6), true, (18613/100000)⟩, ⟨areaIndex (1,6,9), true, (151077/1000000)⟩, ⟨areaIndex (1,6,7), true, (128019/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [311, 345, 353, 41, 3, 42, 367], ⟨areaIndex (2,6,7), true, (107323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [312, 346, 354, 42, 55, 369, 22], ⟨areaIndex (2,7,9), true, (186061/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [313, 347, 355, 43, 12, 11], ⟨areaIndex (3,1,7), false, (285559/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [314, 348, 356, 44, 51, 50, 339], ⟨areaIndex (1,7,9), true, (87663/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [315, 349, 357, 45, 352, 50, 40], ⟨areaIndex (6,7,9), true, (28759/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 13, 355, 36, 316, 311], ⟨areaIndex (4,5,6), false, (496929/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 14, 356, 37, 16, 23], ⟨areaIndex (4,1,6), false, (192057/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [316, 342, 9, 360, 45, 328], ⟨areaIndex (0,7,8), false, (1784/3125)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,7,8), false, (1784/3125)⟩, ⟨areaIndex (4,1,6), false, (192057/500000)⟩, ⟨areaIndex (4,5,6), false, (496929/1000000)⟩, ⟨areaIndex (6,7,9), true, (28759/200000)⟩, ⟨areaIndex (1,7,9), true, (87663/500000)⟩, ⟨areaIndex (3,1,7), false, (285559/500000)⟩, ⟨areaIndex (2,7,9), true, (186061/500000)⟩, ⟨areaIndex (2,6,7), true, (107323/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [317, 343, 10, 361, 34, 21, 31], ⟨areaIndex (0,7,9), true, (4823/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [318, 344, 11, 362, 363, 25], ⟨areaIndex (5,1,7), true, (13291/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 17, 14, 360, 407, 404, 68], ⟨areaIndex (0,2,6), true, (33453/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [317, 1, 353, 356, 396, 55, 12], ⟨areaIndex (0,6,7), true, (103641/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 257, 352, 357, 27, 32, 45], ⟨areaIndex (2,7,8), true, (85011/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [318, 9, 350, 355, 56, 24, 67], ⟨areaIndex (2,3,7), true, (5671/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [319, 10, 351, 356, 331, 51], ⟨areaIndex (2,7,9), false, (285229/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [320, 11, 352, 357, 371, 33], ⟨areaIndex (3,4,7), true, (33429/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,4,7), true, (33429/250000)⟩, ⟨areaIndex (2,7,9), false, (285229/500000)⟩, ⟨areaIndex (2,3,7), true, (5671/40000)⟩, ⟨areaIndex (2,7,8), true, (85011/500000)⟩, ⟨areaIndex (0,6,7), true, (103641/1000000)⟩, ⟨areaIndex (0,2,6), true, (33453/250000)⟩, ⟨areaIndex (5,1,7), true, (13291/100000)⟩, ⟨areaIndex (0,7,9), true, (4823/25000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 54, [5, 4, 15], ⟨areaIndex (0,2,7), true, (43097/125000)⟩⟩, ⟨.polynomial 55, [407, 402, 22], ⟨areaIndex (0,3,4), true, (37213/100000)⟩⟩, ⟨.polynomial 56, [408, 6, 22], ⟨areaIndex (0,3,7), true, (166269/500000)⟩⟩, ⟨.polynomial 58, [48, 10, 356], ⟨areaIndex (0,4,9), true, (19453/50000)⟩⟩, ⟨.polynomial 59, [23, 379, 368], ⟨areaIndex (2,3,9), true, (12043/40000)⟩⟩, ⟨.polynomial 60, [388, 384, 29], ⟨areaIndex (2,5,1), true, (179011/500000)⟩⟩, ⟨.polynomial 61, [52, 9, 357], ⟨areaIndex (2,5,8), true, (385587/1000000)⟩⟩, ⟨.polynomial 63, [386, 22, 30], ⟨areaIndex (2,1,7), true, (164171/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,1,7), true, (164171/500000)⟩, ⟨areaIndex (2,5,8), true, (385587/1000000)⟩, ⟨areaIndex (2,5,1), true, (179011/500000)⟩, ⟨areaIndex (2,3,9), true, (12043/40000)⟩, ⟨areaIndex (0,4,9), true, (19453/50000)⟩, ⟨areaIndex (0,3,7), true, (166269/500000)⟩, ⟨areaIndex (0,3,4), true, (37213/100000)⟩, ⟨areaIndex (0,2,7), true, (43097/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 64, [8, 56, 361], ⟨areaIndex (3,4,9), true, (50437/125000)⟩⟩, ⟨.polynomial 78, [56, 375, 33], ⟨areaIndex (3,5,1), true, (425483/1000000)⟩⟩, ⟨.polynomial 65, [379, 28, 361], ⟨areaIndex (3,5,8), true, (344879/1000000)⟩⟩, ⟨.polynomial 66, [377, 375, 33], ⟨areaIndex (3,1,9), true, (337077/1000000)⟩⟩, ⟨.polynomial 69, [370, 365, 24], ⟨areaIndex (4,1,9), true, (180663/500000)⟩⟩, ⟨.polynomial 70, [369, 366, 24], ⟨areaIndex (4,6,9), true, (65959/200000)⟩⟩, ⟨.polynomial 71, [20, 365, 58], ⟨areaIndex (5,1,8), true, (99589/250000)⟩⟩, ⟨.polynomial 73, [324, 407, 412, 19, 23], ⟨areaIndex (0,5,6), true, (155437/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,5,6), true, (155437/1000000)⟩, ⟨areaIndex (5,1,8), true, (99589/250000)⟩, ⟨areaIndex (4,6,9), true, (65959/200000)⟩, ⟨areaIndex (4,1,9), true, (180663/500000)⟩, ⟨areaIndex (3,1,9), true, (337077/1000000)⟩, ⟨areaIndex (3,5,8), true, (344879/1000000)⟩, ⟨areaIndex (3,5,1), true, (425483/1000000)⟩, ⟨areaIndex (3,4,9), true, (50437/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 3, [405, 400, 11, 47, 344], ⟨areaIndex (2,3,4), true, (55621/500000)⟩⟩, ⟨.polynomial 74, [328, 392, 401, 32, 18], ⟨areaIndex (2,4,6), true, (6401/40000)⟩⟩, ⟨.polynomial 9, [390, 371, 9, 376, 339], ⟨areaIndex (3,4,7), true, (13377/100000)⟩⟩, ⟨.polynomial 13, [9, 370, 388, 4, 344], ⟨areaIndex (5,1,7), true, (133129/1000000)⟩⟩, ⟨.polynomial 14, [430, 7, 414, 406, 349], ⟨areaIndex (0,4,1), true, (3227/25000)⟩⟩, ⟨.polynomial 15, [51, 10, 418, 410, 352], ⟨areaIndex (0,3,8), true, (139231/1000000)⟩⟩, ⟨.polynomial 16, [50, 9, 416, 406, 360], ⟨areaIndex (2,1,9), true, (71127/500000)⟩⟩, ⟨.polynomial 17, [406, 19, 398, 64, 60, 424, 370], ⟨areaIndex (5,6,9), true, (148219/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,6,9), true, (148219/1000000)⟩, ⟨areaIndex (2,1,9), true, (71127/500000)⟩, ⟨areaIndex (0,3,8), true, (139231/1000000)⟩, ⟨areaIndex (0,4,1), true, (3227/25000)⟩, ⟨areaIndex (5,1,7), true, (133129/1000000)⟩, ⟨areaIndex (3,4,7), true, (13377/100000)⟩, ⟨areaIndex (2,4,6), true, (6401/40000)⟩, ⟨areaIndex (2,3,4), true, (55621/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 75, [11, 430, 12, 425, 15, 41, 50], ⟨areaIndex (0,6,9), true, (19081/125000)⟩⟩, ⟨.polynomial 20, [426, 18, 417, 63, 65, 408, 371], ⟨areaIndex (4,6,8), true, (18839/125000)⟩⟩, ⟨.polynomial 21, [15, 31, 423, 45, 4, 409, 369], ⟨areaIndex (2,6,8), true, (7927/50000)⟩⟩, ⟨.polynomial 23, [386, 29, 64, 8, 411, 396, 362], ⟨areaIndex (3,7,9), true, (22169/125000)⟩⟩, ⟨.polynomial 79, [438, 14, 5, 429, 422, 10, 37], ⟨areaIndex (0,2,9), true, (76517/500000)⟩⟩, ⟨.polynomial 26, [12, 5, 20, 412, 24, 249, 362], ⟨areaIndex (3,5,6), true, (16081/100000)⟩⟩, ⟨.polynomial 27, [13, 380, 414, 399, 25, 391, 356], ⟨areaIndex (2,5,7), true, (24517/200000)⟩⟩, ⟨.polynomial 28, [10, 382, 389, 428, 47, 391, 351], ⟨areaIndex (0,4,7), true, (12899/125000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,4,7), true, (12899/125000)⟩, ⟨areaIndex (2,5,7), true, (24517/200000)⟩, ⟨areaIndex (3,5,6), true, (16081/100000)⟩, ⟨areaIndex (0,2,9), true, (76517/500000)⟩, ⟨areaIndex (3,7,9), true, (22169/125000)⟩, ⟨areaIndex (2,6,8), true, (7927/50000)⟩, ⟨areaIndex (4,6,8), true, (18839/125000)⟩, ⟨areaIndex (0,6,9), true, (19081/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 29, [392, 48, 429, 390, 72, 12, 372], ⟨areaIndex (1,7,8), true, (86509/500000)⟩⟩, ⟨.polynomial 30, [22, 8, 430, 397, 11, 9, 376], ⟨areaIndex (6,8,9), true, (39311/250000)⟩⟩, ⟨.polynomial 32, [440, 9, 398], ⟨areaIndex (0,3,9), true, (42331/125000)⟩⟩, ⟨.polynomial 33, [3, 344, 396], ⟨areaIndex (0,4,5), true, (75387/200000)⟩⟩, ⟨.polynomial 34, [437, 428, 10], ⟨areaIndex (0,4,8), true, (42089/125000)⟩⟩, ⟨.polynomial 36, [429, 12, 3], ⟨areaIndex (0,8,9), true, (100723/250000)⟩⟩, ⟨.polynomial 37, [349, 7, 399], ⟨areaIndex (2,4,5), true, (198147/500000)⟩⟩, ⟨.polynomial 39, [422, 414, 15], ⟨areaIndex (2,5,9), true, (334219/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,5,9), true, (334219/1000000)⟩, ⟨areaIndex (2,4,5), true, (198147/500000)⟩, ⟨areaIndex (0,8,9), true, (100723/250000)⟩, ⟨areaIndex (0,4,8), true, (42089/125000)⟩, ⟨areaIndex (0,4,5), true, (75387/200000)⟩, ⟨areaIndex (0,3,9), true, (42331/125000)⟩, ⟨areaIndex (6,8,9), true, (39311/250000)⟩, ⟨areaIndex (1,7,8), true, (86509/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 40, [9, 43, 391], ⟨areaIndex (2,5,8), true, (385607/1000000)⟩⟩, ⟨.polynomial 41, [22, 410, 402], ⟨areaIndex (3,4,5), true, (31977/100000)⟩⟩, ⟨.polynomial 42, [23, 14, 395], ⟨areaIndex (3,4,9), true, (202061/500000)⟩⟩, ⟨.polynomial 80, [13, 409, 67], ⟨areaIndex (3,5,1), true, (53229/125000)⟩⟩, ⟨.polynomial 44, [405, 402, 24], ⟨areaIndex (4,5,1), true, (319129/1000000)⟩⟩, ⟨.polynomial 46, [25, 396, 12], ⟨areaIndex (5,1,8), true, (399147/1000000)⟩⟩, ⟨.polynomial 47, [9, 393], ⟨areaIndex (2,4,8), true, (27401/250000)⟩⟩, ⟨.polynomial 76, [46, 55], ⟨areaIndex (0,2,8), true, (1219/8000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,2,8), true, (1219/8000)⟩, ⟨areaIndex (2,4,8), true, (27401/250000)⟩, ⟨areaIndex (5,1,8), true, (399147/1000000)⟩, ⟨areaIndex (4,5,1), true, (319129/1000000)⟩, ⟨areaIndex (3,5,1), true, (53229/125000)⟩, ⟨areaIndex (3,4,9), true, (202061/500000)⟩, ⟨areaIndex (3,4,5), true, (31977/100000)⟩, ⟨areaIndex (2,5,8), true, (385607/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 48, [8, 394], ⟨areaIndex (0,5,9), true, (13599/125000)⟩⟩, ⟨.polynomial 49, [32], ⟨areaIndex (2,3,1), true, (55621/500000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (680871/1000000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (68023/100000)⟩⟩, ⟨.polynomial 51, [8], ⟨areaIndex (3,4,5), false, (71771/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [400, 35, 454, 58, 451, 47, 8], ⟨areaIndex (5,1,6), true, (172573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [401, 36, 455, 59, 70, 46, 412], ⟨areaIndex (1,6,7), true, (32063/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [402, 37, 456, 60, 449, 32, 42], ⟨areaIndex (1,6,9), true, (6067/40000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (1,6,9), true, (6067/40000)⟩, ⟨areaIndex (1,6,7), true, (32063/250000)⟩, ⟨areaIndex (5,1,6), true, (172573/1000000)⟩, ⟨areaIndex (3,4,5), false, (71771/125000)⟩, ⟨areaIndex (3,5,1), false, (68023/100000)⟩, ⟨areaIndex (3,4,1), false, (680871/1000000)⟩, ⟨areaIndex (2,3,1), true, (55621/500000)⟩, ⟨areaIndex (0,5,9), true, (13599/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [402, 439, 40, 61, 54, 39, 14], ⟨areaIndex (3,4,6), true, (37369/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [403, 440, 41, 62, 54, 59, 426], ⟨areaIndex (3,6,7), true, (136273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [394, 24, 33, 450, 471, 447, 53], ⟨areaIndex (2,3,6), true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [394, 420, 28, 370, 448, 430, 48], ⟨areaIndex (3,7,8), true, (79483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [393, 46, 435, 42, 470, 39, 454], ⟨areaIndex (0,1,6), true, (24207/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [394, 414, 75, 372, 471, 40, 455], ⟨areaIndex (0,1,7), true, (54159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [9, 423, 431, 43, 3, 44, 445], ⟨areaIndex (2,6,7), true, (13429/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [10, 424, 432, 44, 58, 447, 23], ⟨areaIndex (2,7,9), true, (9311/25000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,7,9), true, (9311/25000)⟩, ⟨areaIndex (2,6,7), true, (13429/125000)⟩, ⟨areaIndex (0,1,7), true, (54159/500000)⟩, ⟨areaIndex (0,1,6), true, (24207/250000)⟩, ⟨areaIndex (3,7,8), true, (79483/500000)⟩, ⟨areaIndex (2,3,6), true, (115077/1000000)⟩, ⟨areaIndex (3,6,7), true, (136273/1000000)⟩, ⟨areaIndex (3,4,6), true, (37369/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 425, 433, 45, 13, 12], ⟨areaIndex (3,1,7), false, (570439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 426, 434, 46, 53, 52, 417], ⟨areaIndex (1,7,9), true, (35199/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 427, 435, 47, 430, 52, 42], ⟨areaIndex (6,7,9), true, (144219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 13, 433, 37, 14, 389], ⟨areaIndex (4,5,6), false, (496531/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 14, 434, 38, 17, 23], ⟨areaIndex (4,1,6), false, (47899/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [394, 420, 9, 438, 47, 406], ⟨areaIndex (0,7,8), false, (570719/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [395, 421, 10, 439, 35, 21, 32], ⟨areaIndex (0,7,9), true, (193461/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [396, 422, 11, 440, 27, 25], ⟨areaIndex (5,1,7), true, (133313/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (5,1,7), true, (133313/1000000)⟩, ⟨areaIndex (0,7,9), true, (193461/1000000)⟩, ⟨areaIndex (0,7,8), false, (570719/1000000)⟩, ⟨areaIndex (4,1,6), false, (47899/125000)⟩, ⟨areaIndex (4,5,6), false, (496531/1000000)⟩, ⟨areaIndex (6,7,9), true, (144219/1000000)⟩, ⟨areaIndex (1,7,9), true, (35199/200000)⟩, ⟨areaIndex (3,1,7), false, (570439/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 17, 14, 438, 485, 482, 71], ⟨areaIndex (0,2,6), true, (134047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [395, 1, 431, 434, 474, 57, 12], ⟨areaIndex (0,6,7), true, (51853/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 335, 430, 435, 27, 33, 47], ⟨areaIndex (2,7,8), true, (5327/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [396, 9, 428, 433, 58, 25, 70], ⟨areaIndex (2,3,7), true, (70957/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [397, 10, 429, 434, 409, 53], ⟨areaIndex (2,7,9), false, (57027/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [398, 11, 430, 435, 449, 34], ⟨areaIndex (3,4,7), true, (133871/1000000)⟩⟩, ⟨.polynomial 54, [5, 4, 15], ⟨areaIndex (0,2,7), true, (69037/200000)⟩⟩, ⟨.polynomial 55, [485, 480, 22], ⟨areaIndex (0,3,4), true, (74569/200000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,4), true, (74569/200000)⟩, ⟨areaIndex (0,2,7), true, (69037/200000)⟩, ⟨areaIndex (3,4,7), true, (133871/1000000)⟩, ⟨areaIndex (2,7,9), false, (57027/100000)⟩, ⟨areaIndex (2,3,7), true, (70957/500000)⟩, ⟨areaIndex (2,7,8), true, (5327/31250)⟩, ⟨areaIndex (0,6,7), true, (51853/500000)⟩, ⟨areaIndex (0,2,6), true, (134047/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [486, 6, 22], ⟨areaIndex (0,3,7), true, (332979/1000000)⟩⟩, ⟨.polynomial 58, [49, 10, 434], ⟨areaIndex (0,4,9), true, (389653/1000000)⟩⟩, ⟨.polynomial 59, [23, 457, 446], ⟨areaIndex (2,3,9), true, (301077/1000000)⟩⟩, ⟨.polynomial 60, [466, 462, 29], ⟨areaIndex (2,5,1), true, (358573/1000000)⟩⟩, ⟨.polynomial 61, [53, 9, 435], ⟨areaIndex (2,5,8), true, (386049/1000000)⟩⟩, ⟨.polynomial 63, [464, 22, 30], ⟨areaIndex (2,1,7), true, (82171/250000)⟩⟩, ⟨.polynomial 64, [8, 58, 439], ⟨areaIndex (3,4,9), true, (404223/1000000)⟩⟩, ⟨.polynomial 78, [57, 453, 33], ⟨areaIndex (3,5,1), true, (426383/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,5,1), true, (426383/1000000)⟩, ⟨areaIndex (3,4,9), true, (404223/1000000)⟩, ⟨areaIndex (2,1,7), true, (82171/250000)⟩, ⟨areaIndex (2,5,8), true, (386049/1000000)⟩, ⟨areaIndex (2,5,1), true, (358573/1000000)⟩, ⟨areaIndex (2,3,9), true, (301077/1000000)⟩, ⟨areaIndex (0,4,9), true, (389653/1000000)⟩, ⟨areaIndex (0,3,7), true, (332979/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [457, 28, 439], ⟨areaIndex (3,5,8), true, (172483/500000)⟩⟩, ⟨.polynomial 66, [455, 453, 33], ⟨areaIndex (3,1,9), true, (13507/40000)⟩⟩, ⟨.polynomial 69, [448, 443, 24], ⟨areaIndex (4,1,9), true, (72399/200000)⟩⟩, ⟨.polynomial 70, [447, 444, 24], ⟨areaIndex (4,6,9), true, (330219/1000000)⟩⟩, ⟨.polynomial 71, [20, 443, 59], ⟨areaIndex (5,1,8), true, (399331/1000000)⟩⟩, ⟨.polynomial 73, [402, 485, 490, 19, 23], ⟨areaIndex (0,5,6), true, (3889/25000)⟩⟩, ⟨.polynomial 3, [483, 478, 11, 47, 422], ⟨areaIndex (2,3,4), true, (22257/200000)⟩⟩, ⟨.polynomial 74, [406, 470, 479, 32, 18], ⟨areaIndex (2,4,6), true, (160211/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,4,6), true, (160211/1000000)⟩, ⟨areaIndex (2,3,4), true, (22257/200000)⟩, ⟨areaIndex (0,5,6), true, (3889/25000)⟩, ⟨areaIndex (5,1,8), true, (399331/1000000)⟩, ⟨areaIndex (4,6,9), true, (330219/1000000)⟩, ⟨areaIndex (4,1,9), true, (72399/200000)⟩, ⟨areaIndex (3,1,9), true, (13507/40000)⟩, ⟨areaIndex (3,5,8), true, (172483/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 9, [468, 449, 9, 454, 417], ⟨areaIndex (3,4,7), true, (2092/15625)⟩⟩, ⟨.polynomial 13, [9, 448, 466, 4, 422], ⟨areaIndex (5,1,7), true, (16679/125000)⟩⟩, ⟨.polynomial 14, [508, 7, 492, 484, 427], ⟨areaIndex (0,4,1), true, (12919/100000)⟩⟩, ⟨.polynomial 15, [51, 10, 496, 488, 430], ⟨areaIndex (0,3,8), true, (139523/1000000)⟩⟩, ⟨.polynomial 16, [71, 9, 494, 484, 438], ⟨areaIndex (2,1,9), true, (142899/1000000)⟩⟩, ⟨.polynomial 17, [484, 19, 476, 65, 61, 502, 448], ⟨areaIndex (5,6,9), true, (148369/1000000)⟩⟩, ⟨.polynomial 75, [11, 508, 12, 503, 15, 41, 51], ⟨areaIndex (0,6,9), true, (153053/1000000)⟩⟩, ⟨.polynomial 20, [504, 18, 495, 64, 66, 486, 449], ⟨areaIndex (4,6,8), true, (150829/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,6,8), true, (150829/1000000)⟩, ⟨areaIndex (0,6,9), true, (153053/1000000)⟩, ⟨areaIndex (5,6,9), true, (148369/1000000)⟩, ⟨areaIndex (2,1,9), true, (142899/1000000)⟩, ⟨areaIndex (0,3,8), true, (139523/1000000)⟩, ⟨areaIndex (0,4,1), true, (12919/100000)⟩, ⟨areaIndex (5,1,7), true, (16679/125000)⟩, ⟨areaIndex (3,4,7), true, (2092/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 81, [15, 514, 501, 54, 4, 20, 447], ⟨areaIndex (2,1,8), true, (181761/1000000)⟩⟩, ⟨.polynomial 21, [16, 32, 502, 46, 5, 488, 448], ⟨areaIndex (2,6,8), true, (79339/500000)⟩⟩, ⟨.polynomial 23, [465, 30, 66, 9, 490, 475, 441], ⟨areaIndex (3,7,9), true, (88759/500000)⟩⟩, ⟨.polynomial 79, [517, 15, 6, 508, 501, 11, 38], ⟨areaIndex (0,2,9), true, (153707/1000000)⟩⟩, ⟨.polynomial 26, [13, 6, 21, 491, 25, 328, 441], ⟨areaIndex (3,5,6), true, (80457/500000)⟩⟩, ⟨.polynomial 27, [14, 459, 493, 478, 26, 470, 435], ⟨areaIndex (2,5,7), true, (12259/100000)⟩⟩, ⟨.polynomial 28, [11, 461, 468, 507, 48, 470, 430], ⟨areaIndex (0,4,7), true, (103213/1000000)⟩⟩, ⟨.polynomial 29, [471, 49, 508, 469, 74, 13, 451], ⟨areaIndex (1,7,8), true, (173251/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (1,7,8), true, (173251/1000000)⟩, ⟨areaIndex (0,4,7), true, (103213/1000000)⟩, ⟨areaIndex (2,5,7), true, (12259/100000)⟩, ⟨areaIndex (3,5,6), true, (80457/500000)⟩, ⟨areaIndex (0,2,9), true, (153707/1000000)⟩, ⟨areaIndex (3,7,9), true, (88759/500000)⟩, ⟨areaIndex (2,6,8), true, (79339/500000)⟩, ⟨areaIndex (2,1,8), true, (181761/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 30, [23, 9, 509, 476, 12, 10, 455], ⟨areaIndex (6,8,9), true, (39373/250000)⟩⟩, ⟨.polynomial 32, [519, 10, 477], ⟨areaIndex (0,3,9), true, (339053/1000000)⟩⟩, ⟨.polynomial 33, [3, 423, 475], ⟨areaIndex (0,4,5), true, (94239/250000)⟩⟩, ⟨.polynomial 34, [516, 507, 11], ⟨areaIndex (0,4,8), true, (336829/1000000)⟩⟩, ⟨.polynomial 36, [508, 13, 3], ⟨areaIndex (0,8,9), true, (80709/200000)⟩⟩, ⟨.polynomial 37, [428, 7, 478], ⟨areaIndex (2,4,5), true, (396299/1000000)⟩⟩, ⟨.polynomial 39, [501, 493, 16], ⟨areaIndex (2,5,9), true, (334369/1000000)⟩⟩, ⟨.polynomial 40, [9, 44, 470], ⟨areaIndex (2,5,8), true, (193027/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,5,8), true, (193027/500000)⟩, ⟨areaIndex (2,5,9), true, (334369/1000000)⟩, ⟨areaIndex (2,4,5), true, (396299/1000000)⟩, ⟨areaIndex (0,8,9), true, (80709/200000)⟩, ⟨areaIndex (0,4,8), true, (336829/1000000)⟩, ⟨areaIndex (0,4,5), true, (94239/250000)⟩, ⟨areaIndex (0,3,9), true, (339053/1000000)⟩, ⟨areaIndex (6,8,9), true, (39373/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 41, [23, 489, 481], ⟨areaIndex (3,4,5), true, (19993/62500)⟩⟩, ⟨.polynomial 42, [24, 14, 474], ⟨areaIndex (3,4,9), true, (202203/500000)⟩⟩, ⟨.polynomial 80, [13, 488, 68], ⟨areaIndex (3,5,1), true, (426487/1000000)⟩⟩, ⟨.polynomial 44, [484, 481, 25], ⟨areaIndex (4,5,1), true, (39929/125000)⟩⟩, ⟨.polynomial 46, [26, 475, 12], ⟨areaIndex (5,1,8), true, (399683/1000000)⟩⟩, ⟨.polynomial 47, [9, 472], ⟨areaIndex (2,4,8), true, (54821/500000)⟩⟩, ⟨.polynomial 76, [47, 56], ⟨areaIndex (0,2,8), true, (15261/100000)⟩⟩, ⟨.polynomial 48, [8, 473], ⟨areaIndex (0,5,9), true, (108841/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,5,9), true, (108841/1000000)⟩, ⟨areaIndex (0,2,8), true, (15261/100000)⟩, ⟨areaIndex (2,4,8), true, (54821/500000)⟩, ⟨areaIndex (5,1,8), true, (399683/1000000)⟩, ⟨areaIndex (4,5,1), true, (39929/125000)⟩, ⟨areaIndex (3,5,1), true, (426487/1000000)⟩, ⟨areaIndex (3,4,9), true, (202203/500000)⟩, ⟨areaIndex (3,4,5), true, (19993/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 82, [36, 449], ⟨areaIndex (4,1,6), true, (18053/125000)⟩⟩, ⟨.polynomial 49, [34], ⟨areaIndex (2,3,1), true, (22257/200000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (85071/125000)⟩⟩, ⟨.polynomial 51, [10], ⟨areaIndex (3,5,1), false, (42507/62500)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,4,5), false, (573513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [480, 37, 534, 60, 531, 49, 9], ⟨areaIndex (5,1,6), true, (172783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [481, 38, 535, 61, 72, 48, 492], ⟨areaIndex (1,6,7), true, (64161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [482, 39, 536, 62, 529, 34, 44], ⟨areaIndex (1,6,9), true, (151983/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,6,9), true, (151983/1000000)⟩, ⟨areaIndex (1,6,7), true, (64161/500000)⟩, ⟨areaIndex (5,1,6), true, (172783/1000000)⟩, ⟨areaIndex (3,4,5), false, (573513/1000000)⟩, ⟨areaIndex (3,5,1), false, (42507/62500)⟩, ⟨areaIndex (3,4,1), false, (85071/125000)⟩, ⟨areaIndex (2,3,1), true, (22257/200000)⟩, ⟨areaIndex (4,1,6), true, (18053/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [482, 519, 42, 63, 56, 41, 15], ⟨areaIndex (3,4,6), true, (23383/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [483, 520, 43, 64, 56, 61, 506], ⟨areaIndex (3,6,7), true, (34093/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [473, 499, 28, 449, 527, 509, 49], ⟨areaIndex (3,7,8), true, (158989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [472, 47, 514, 43, 549, 40, 533], ⟨areaIndex (0,1,6), true, (96839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [473, 493, 76, 451, 550, 41, 534], ⟨areaIndex (0,1,7), true, (108377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 502, 510, 44, 82, 45, 524], ⟨areaIndex (2,6,7), true, (53739/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [9, 503, 511, 45, 59, 526, 23], ⟨areaIndex (2,7,9), true, (93141/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 504, 512, 46, 12, 11], ⟨areaIndex (3,1,7), false, (285051/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,1,7), false, (285051/500000)⟩, ⟨areaIndex (2,7,9), true, (93141/250000)⟩, ⟨areaIndex (2,6,7), true, (53739/500000)⟩, ⟨areaIndex (0,1,7), true, (108377/1000000)⟩, ⟨areaIndex (0,1,6), true, (96839/1000000)⟩, ⟨areaIndex (3,7,8), true, (158989/1000000)⟩, ⟨areaIndex (3,6,7), true, (34093/250000)⟩, ⟨areaIndex (3,4,6), true, (23383/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 505, 513, 47, 54, 53, 496], ⟨areaIndex (1,7,9), true, (35259/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 506, 514, 48, 509, 53, 43], ⟨areaIndex (6,7,9), true, (144393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 12, 512, 37, 13, 468], ⟨areaIndex (4,5,6), false, (9927/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 13, 513, 38, 16, 23], ⟨areaIndex (4,1,6), false, (95701/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [473, 499, 9, 517, 48, 485], ⟨areaIndex (0,7,8), false, (35667/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [474, 500, 10, 518, 35, 21, 32], ⟨areaIndex (0,7,9), true, (38733/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [475, 501, 11, 519, 27, 25], ⟨areaIndex (5,1,7), true, (26701/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 16, 13, 517, 564, 561, 72], ⟨areaIndex (0,2,6), true, (67069/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,2,6), true, (67069/500000)⟩, ⟨areaIndex (5,1,7), true, (26701/200000)⟩, ⟨areaIndex (0,7,9), true, (38733/200000)⟩, ⟨areaIndex (0,7,8), false, (35667/62500)⟩, ⟨areaIndex (4,1,6), false, (95701/250000)⟩, ⟨areaIndex (4,5,6), false, (9927/20000)⟩, ⟨areaIndex (6,7,9), true, (144393/1000000)⟩, ⟨areaIndex (1,7,9), true, (35259/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [474, 1, 510, 513, 553, 58, 12], ⟨areaIndex (0,6,7), true, (6483/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 414, 509, 514, 27, 33, 47], ⟨areaIndex (2,7,8), true, (8531/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [475, 9, 507, 512, 59, 24, 71], ⟨areaIndex (2,3,7), true, (2839/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [476, 10, 508, 513, 488, 54], ⟨areaIndex (2,7,9), false, (114033/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [477, 11, 509, 514, 528, 34], ⟨areaIndex (3,4,7), true, (133917/1000000)⟩⟩, ⟨.polynomial 54, [5, 4, 15], ⟨areaIndex (0,2,7), true, (5396/15625)⟩⟩, ⟨.polynomial 55, [564, 559, 21], ⟨areaIndex (0,3,4), true, (46633/125000)⟩⟩, ⟨.polynomial 56, [565, 6, 21], ⟨areaIndex (0,3,7), true, (3331/10000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,3,7), true, (3331/10000)⟩, ⟨areaIndex (0,3,4), true, (46633/125000)⟩, ⟨areaIndex (0,2,7), true, (5396/15625)⟩, ⟨areaIndex (3,4,7), true, (133917/1000000)⟩, ⟨areaIndex (2,7,9), false, (114033/200000)⟩, ⟨areaIndex (2,3,7), true, (2839/20000)⟩, ⟨areaIndex (2,7,8), true, (8531/50000)⟩, ⟨areaIndex (0,6,7), true, (6483/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [49, 10, 513], ⟨areaIndex (0,4,9), true, (194939/500000)⟩⟩, ⟨.polynomial 60, [544, 540, 27], ⟨areaIndex (2,5,1), true, (358783/1000000)⟩⟩, ⟨.polynomial 61, [52, 8, 513], ⟨areaIndex (2,5,8), true, (38621/100000)⟩⟩, ⟨.polynomial 63, [542, 21, 28], ⟨areaIndex (2,1,7), true, (411/1250)⟩⟩, ⟨.polynomial 83, [27, 530, 35], ⟨areaIndex (3,4,1), true, (53061/125000)⟩⟩, ⟨.polynomial 64, [8, 58, 518], ⟨areaIndex (3,4,9), true, (80887/200000)⟩⟩, ⟨.polynomial 78, [57, 532, 32], ⟨areaIndex (3,5,1), true, (426697/1000000)⟩⟩, ⟨.polynomial 65, [536, 28, 518], ⟨areaIndex (3,5,8), true, (344989/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,5,8), true, (344989/1000000)⟩, ⟨areaIndex (3,5,1), true, (426697/1000000)⟩, ⟨areaIndex (3,4,9), true, (80887/200000)⟩, ⟨areaIndex (3,4,1), true, (53061/125000)⟩, ⟨areaIndex (2,1,7), true, (411/1250)⟩, ⟨areaIndex (2,5,8), true, (38621/100000)⟩, ⟨areaIndex (2,5,1), true, (358783/1000000)⟩, ⟨areaIndex (0,4,9), true, (194939/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [534, 532, 32], ⟨areaIndex (3,1,9), true, (337983/1000000)⟩⟩, ⟨.polynomial 69, [527, 522, 24], ⟨areaIndex (4,1,9), true, (72459/200000)⟩⟩, ⟨.polynomial 70, [526, 523, 24], ⟨areaIndex (4,6,9), true, (330393/1000000)⟩⟩, ⟨.polynomial 71, [20, 522, 59], ⟨areaIndex (5,1,8), true, (99939/250000)⟩⟩, ⟨.polynomial 73, [481, 564, 569, 19, 23], ⟨areaIndex (0,5,6), true, (155599/1000000)⟩⟩, ⟨.polynomial 3, [562, 557, 90, 47, 501], ⟨areaIndex (2,3,4), true, (55649/500000)⟩⟩, ⟨.polynomial 74, [485, 549, 558, 32, 18], ⟨areaIndex (2,4,6), true, (20037/125000)⟩⟩, ⟨.polynomial 9, [10, 528, 9, 533, 496], ⟨areaIndex (3,4,7), true, (133933/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,4,7), true, (133933/1000000)⟩, ⟨areaIndex (2,4,6), true, (20037/125000)⟩, ⟨areaIndex (2,3,4), true, (55649/500000)⟩, ⟨areaIndex (0,5,6), true, (155599/1000000)⟩, ⟨areaIndex (5,1,8), true, (99939/250000)⟩, ⟨areaIndex (4,6,9), true, (330393/1000000)⟩, ⟨areaIndex (4,1,9), true, (72459/200000)⟩, ⟨areaIndex (3,1,9), true, (337983/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 13, [9, 527, 545, 4, 501], ⟨areaIndex (5,1,7), true, (133551/1000000)⟩⟩, ⟨.polynomial 14, [587, 7, 571, 563, 506], ⟨areaIndex (0,4,1), true, (129239/1000000)⟩⟩, ⟨.polynomial 15, [51, 10, 575, 567, 509], ⟨areaIndex (0,3,8), true, (17453/125000)⟩⟩, ⟨.polynomial 84, [568, 7, 74, 11, 510], ⟨areaIndex (3,1,8), true, (119003/1000000)⟩⟩, ⟨.polynomial 16, [72, 10, 574, 564, 518], ⟨areaIndex (2,1,9), true, (35811/250000)⟩⟩, ⟨.polynomial 17, [564, 20, 556, 66, 62, 582, 528], ⟨areaIndex (5,6,9), true, (148423/1000000)⟩⟩, ⟨.polynomial 75, [12, 588, 13, 583, 16, 42, 51], ⟨areaIndex (0,6,9), true, (153241/1000000)⟩⟩, ⟨.polynomial 20, [584, 20, 575, 65, 67, 566, 529], ⟨areaIndex (4,6,8), true, (150867/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (4,6,8), true, (150867/1000000)⟩, ⟨areaIndex (0,6,9), true, (153241/1000000)⟩, ⟨areaIndex (5,6,9), true, (148423/1000000)⟩, ⟨areaIndex (2,1,9), true, (35811/250000)⟩, ⟨areaIndex (3,1,8), true, (119003/1000000)⟩, ⟨areaIndex (0,3,8), true, (17453/125000)⟩, ⟨areaIndex (0,4,1), true, (129239/1000000)⟩, ⟨areaIndex (5,1,7), true, (133551/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 81, [16, 594, 581, 54, 5, 22, 527], ⟨areaIndex (2,1,8), true, (11367/62500)⟩⟩, ⟨.polynomial 21, [17, 33, 582, 126, 6, 568, 528], ⟨areaIndex (2,6,8), true, (19841/125000)⟩⟩, ⟨.polynomial 23, [545, 31, 67, 10, 570, 555, 521], ⟨areaIndex (3,7,9), true, (88787/500000)⟩⟩, ⟨.polynomial 79, [597, 16, 6, 588, 581, 12, 39], ⟨areaIndex (0,2,9), true, (15401/100000)⟩⟩, ⟨.polynomial 26, [14, 6, 22, 571, 105, 408, 521], ⟨areaIndex (3,5,6), true, (80473/500000)⟩⟩, ⟨.polynomial 27, [15, 539, 573, 558, 106, 550, 515], ⟨areaIndex (2,5,7), true, (3831/31250)⟩⟩, ⟨.polynomial 28, [12, 541, 548, 587, 49, 550, 510], ⟨areaIndex (0,4,7), true, (4129/40000)⟩⟩, ⟨.polynomial 29, [551, 50, 588, 549, 75, 14, 531], ⟨areaIndex (1,7,8), true, (8667/50000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (1,7,8), true, (8667/50000)⟩, ⟨areaIndex (0,4,7), true, (4129/40000)⟩, ⟨areaIndex (2,5,7), true, (3831/31250)⟩, ⟨areaIndex (3,5,6), true, (80473/500000)⟩, ⟨areaIndex (0,2,9), true, (15401/100000)⟩, ⟨areaIndex (3,7,9), true, (88787/500000)⟩, ⟨areaIndex (2,6,8), true, (19841/125000)⟩, ⟨areaIndex (2,1,8), true, (11367/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 85, [20, 556, 12, 10, 24, 56, 60], ⟨areaIndex (6,8,9), true, (157727/1000000)⟩⟩, ⟨.polynomial 32, [599, 10, 557], ⟨areaIndex (0,3,9), true, (339241/1000000)⟩⟩, ⟨.polynomial 33, [3, 503, 555], ⟨areaIndex (0,4,5), true, (47121/125000)⟩⟩, ⟨.polynomial 34, [596, 587, 11], ⟨areaIndex (0,4,8), true, (336867/1000000)⟩⟩, ⟨.polynomial 36, [588, 13, 3], ⟨areaIndex (0,8,9), true, (6312/15625)⟩⟩, ⟨.polynomial 37, [508, 7, 558], ⟨areaIndex (2,4,5), true, (396301/1000000)⟩⟩, ⟨.polynomial 39, [581, 573, 16], ⟨areaIndex (2,5,9), true, (334423/1000000)⟩⟩, ⟨.polynomial 40, [9, 45, 550], ⟨areaIndex (2,5,8), true, (96553/250000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,5,8), true, (96553/250000)⟩, ⟨areaIndex (2,5,9), true, (334423/1000000)⟩, ⟨areaIndex (2,4,5), true, (396301/1000000)⟩, ⟨areaIndex (0,8,9), true, (6312/15625)⟩, ⟨areaIndex (0,4,8), true, (336867/1000000)⟩, ⟨areaIndex (0,4,5), true, (47121/125000)⟩, ⟨areaIndex (0,3,9), true, (339241/1000000)⟩, ⟨areaIndex (6,8,9), true, (157727/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 41, [24, 569, 561], ⟨areaIndex (3,4,5), true, (319933/1000000)⟩⟩, ⟨.polynomial 42, [25, 14, 554], ⟨areaIndex (3,4,9), true, (404507/1000000)⟩⟩, ⟨.polynomial 80, [13, 568, 68], ⟨areaIndex (3,5,1), true, (426729/1000000)⟩⟩, ⟨.polynomial 44, [564, 561, 26], ⟨areaIndex (4,5,1), true, (319551/1000000)⟩⟩, ⟨.polynomial 46, [27, 555, 12], ⟨areaIndex (5,1,8), true, (399891/1000000)⟩⟩, ⟨.polynomial 47, [9, 552], ⟨areaIndex (2,4,8), true, (54827/500000)⟩⟩, ⟨.polynomial 76, [48, 57], ⟨areaIndex (0,2,8), true, (19087/125000)⟩⟩, ⟨.polynomial 48, [8, 553], ⟨areaIndex (0,5,9), true, (108859/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,5,9), true, (108859/1000000)⟩, ⟨areaIndex (0,2,8), true, (19087/125000)⟩, ⟨areaIndex (2,4,8), true, (54827/500000)⟩, ⟨areaIndex (5,1,8), true, (399891/1000000)⟩, ⟨areaIndex (4,5,1), true, (319551/1000000)⟩, ⟨areaIndex (3,5,1), true, (426729/1000000)⟩, ⟨areaIndex (3,4,9), true, (404507/1000000)⟩, ⟨areaIndex (3,4,5), true, (319933/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 82, [37, 529], ⟨areaIndex (4,1,6), true, (289/2000)⟩⟩, ⟨.polynomial 49, [35], ⟨areaIndex (2,3,1), true, (55649/500000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (680449/1000000)⟩⟩, ⟨.polynomial 50, [46], ⟨areaIndex (4,5,1), false, (71939/125000)⟩⟩, ⟨.polynomial 51, [11], ⟨areaIndex (3,5,1), false, (680067/1000000)⟩⟩, ⟨.polynomial 51, [10], ⟨areaIndex (3,4,5), false, (573271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [561, 39, 615, 62, 612, 52, 10], ⟨areaIndex (5,1,6), true, (34573/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [562, 40, 616, 63, 74, 51, 573], ⟨areaIndex (1,6,7), true, (64177/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (1,6,7), true, (64177/500000)⟩, ⟨areaIndex (5,1,6), true, (34573/200000)⟩, ⟨areaIndex (3,4,5), false, (573271/1000000)⟩, ⟨areaIndex (3,5,1), false, (680067/1000000)⟩, ⟨areaIndex (4,5,1), false, (71939/125000)⟩, ⟨areaIndex (3,4,1), false, (680449/1000000)⟩, ⟨areaIndex (2,3,1), true, (55649/500000)⟩, ⟨areaIndex (4,1,6), true, (289/2000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [563, 41, 617, 64, 610, 35, 46], ⟨areaIndex (1,6,9), true, (152123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [563, 600, 44, 65, 58, 43, 16], ⟨areaIndex (3,4,6), true, (93569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [564, 601, 45, 66, 58, 63, 587], ⟨areaIndex (3,6,7), true, (136399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [554, 580, 29, 530, 608, 590, 51], ⟨areaIndex (3,7,8), true, (31799/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [553, 49, 595, 45, 630, 42, 614], ⟨areaIndex (0,1,6), true, (19369/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [554, 574, 78, 532, 631, 43, 615], ⟨areaIndex (0,1,7), true, (108403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 583, 591, 46, 163, 47, 605], ⟨areaIndex (2,6,7), true, (53749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [9, 584, 592, 47, 140, 607, 24], ⟨areaIndex (2,7,9), true, (37261/100000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,7,9), true, (37261/100000)⟩, ⟨areaIndex (2,6,7), true, (53749/500000)⟩, ⟨areaIndex (0,1,7), true, (108403/1000000)⟩, ⟨areaIndex (0,1,6), true, (19369/200000)⟩, ⟨areaIndex (3,7,8), true, (31799/200000)⟩, ⟨areaIndex (3,6,7), true, (136399/1000000)⟩, ⟨areaIndex (3,4,6), true, (93569/500000)⟩, ⟨areaIndex (1,6,9), true, (152123/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 585, 593, 48, 13, 11], ⟨areaIndex (3,1,7), false, (569973/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 586, 594, 49, 56, 55, 577], ⟨areaIndex (1,7,9), true, (176429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 587, 595, 50, 590, 55, 44], ⟨areaIndex (6,7,9), true, (144459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 12, 593, 38, 13, 15], ⟨areaIndex (4,5,6), false, (496241/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [553, 579, 8, 597, 49, 565], ⟨areaIndex (0,7,8), false, (17833/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [554, 580, 9, 598, 35, 21, 32], ⟨areaIndex (0,7,9), true, (12111/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [555, 581, 10, 599, 27, 25], ⟨areaIndex (5,1,7), true, (66789/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [6, 15, 12, 597, 644, 641, 73], ⟨areaIndex (0,2,6), true, (134173/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,2,6), true, (134173/1000000)⟩, ⟨areaIndex (5,1,7), true, (66789/500000)⟩, ⟨areaIndex (0,7,9), true, (12111/62500)⟩, ⟨areaIndex (0,7,8), false, (17833/31250)⟩, ⟨areaIndex (4,5,6), false, (496241/1000000)⟩, ⟨areaIndex (6,7,9), true, (144459/1000000)⟩, ⟨areaIndex (1,7,9), true, (176429/1000000)⟩, ⟨areaIndex (3,1,7), false, (569973/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 1, 590, 593, 633, 59, 11], ⟨areaIndex (0,6,7), true, (103737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 494, 589, 594, 27, 33, 47], ⟨areaIndex (2,7,8), true, (4267/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [555, 8, 587, 592, 60, 24, 151], ⟨areaIndex (2,3,7), true, (141961/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [556, 9, 588, 593, 568, 54], ⟨areaIndex (2,7,9), false, (57011/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [557, 10, 589, 594, 71, 34], ⟨areaIndex (3,4,7), true, (26789/200000)⟩⟩, ⟨.polynomial 54, [5, 4, 14], ⟨areaIndex (0,2,7), true, (5397/15625)⟩⟩, ⟨.polynomial 55, [644, 639, 20], ⟨areaIndex (0,3,4), true, (186569/500000)⟩⟩, ⟨.polynomial 56, [645, 6, 20], ⟨areaIndex (0,3,7), true, (20821/62500)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,3,7), true, (20821/62500)⟩, ⟨areaIndex (0,3,4), true, (186569/500000)⟩, ⟨areaIndex (0,2,7), true, (5397/15625)⟩, ⟨areaIndex (3,4,7), true, (26789/200000)⟩, ⟨areaIndex (2,7,9), false, (57011/100000)⟩, ⟨areaIndex (2,3,7), true, (141961/1000000)⟩, ⟨areaIndex (2,7,8), true, (4267/25000)⟩, ⟨areaIndex (0,6,7), true, (103737/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 58, [49, 10, 593], ⟨areaIndex (0,4,9), true, (390001/1000000)⟩⟩, ⟨.polynomial 60, [624, 620, 26], ⟨areaIndex (2,5,1), true, (71773/200000)⟩⟩, ⟨.polynomial 61, [52, 8, 593], ⟨areaIndex (2,5,8), true, (12071/31250)⟩⟩, ⟨.polynomial 63, [622, 20, 27], ⟨areaIndex (2,1,7), true, (82213/250000)⟩⟩, ⟨.polynomial 83, [26, 610, 35], ⟨areaIndex (3,4,1), true, (212319/500000)⟩⟩, ⟨.polynomial 64, [8, 58, 598], ⟨areaIndex (3,4,9), true, (404519/1000000)⟩⟩, ⟨.polynomial 78, [57, 612, 31], ⟨areaIndex (3,5,1), true, (426811/1000000)⟩⟩, ⟨.polynomial 65, [616, 27, 598], ⟨areaIndex (3,5,8), true, (68999/200000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,5,8), true, (68999/200000)⟩, ⟨areaIndex (3,5,1), true, (426811/1000000)⟩, ⟨areaIndex (3,4,9), true, (404519/1000000)⟩, ⟨areaIndex (3,4,1), true, (212319/500000)⟩, ⟨areaIndex (2,1,7), true, (82213/250000)⟩, ⟨areaIndex (2,5,8), true, (12071/31250)⟩, ⟨areaIndex (2,5,1), true, (71773/200000)⟩, ⟨areaIndex (0,4,9), true, (390001/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 66, [614, 612, 31], ⟨areaIndex (3,1,9), true, (338123/1000000)⟩⟩, ⟨.polynomial 69, [607, 602, 23], ⟨areaIndex (4,1,9), true, (362429/1000000)⟩⟩, ⟨.polynomial 70, [606, 603, 23], ⟨areaIndex (4,6,9), true, (330459/1000000)⟩⟩, ⟨.polynomial 71, [20, 602, 59], ⟨areaIndex (5,1,8), true, (199959/500000)⟩⟩, ⟨.polynomial 73, [561, 644, 649, 19, 23], ⟨areaIndex (0,5,6), true, (77807/500000)⟩⟩, ⟨.polynomial 3, [642, 637, 170, 47, 581], ⟨areaIndex (2,3,4), true, (55651/500000)⟩⟩, ⟨.polynomial 74, [565, 629, 638, 31, 18], ⟨areaIndex (2,4,6), true, (10021/62500)⟩⟩, ⟨.polynomial 9, [10, 608, 9, 613, 576], ⟨areaIndex (3,4,7), true, (133971/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,4,7), true, (133971/1000000)⟩, ⟨areaIndex (2,4,6), true, (10021/62500)⟩, ⟨areaIndex (2,3,4), true, (55651/500000)⟩, ⟨areaIndex (0,5,6), true, (77807/500000)⟩, ⟨areaIndex (5,1,8), true, (199959/500000)⟩, ⟨areaIndex (4,6,9), true, (330459/1000000)⟩, ⟨areaIndex (4,1,9), true, (362429/1000000)⟩, ⟨areaIndex (3,1,9), true, (338123/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 13, [9, 607, 625, 4, 581], ⟨areaIndex (5,1,7), true, (33399/250000)⟩⟩, ⟨.polynomial 14, [667, 7, 651, 643, 586], ⟨areaIndex (0,4,1), true, (129261/1000000)⟩⟩, ⟨.polynomial 15, [51, 10, 655, 647, 589], ⟨areaIndex (0,3,8), true, (6983/50000)⟩⟩, ⟨.polynomial 84, [648, 7, 74, 11, 590], ⟨areaIndex (3,1,8), true, (29767/250000)⟩⟩, ⟨.polynomial 16, [72, 10, 654, 644, 598], ⟨areaIndex (2,1,9), true, (143399/1000000)⟩⟩, ⟨.polynomial 17, [644, 20, 636, 66, 62, 662, 608], ⟨areaIndex (5,6,9), true, (4639/31250)⟩⟩, ⟨.polynomial 75, [12, 668, 13, 663, 16, 41, 51], ⟨areaIndex (0,6,9), true, (3833/25000)⟩⟩, ⟨.polynomial 20, [664, 20, 655, 65, 67, 646, 609], ⟨areaIndex (4,6,8), true, (150881/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,6,8), true, (150881/1000000)⟩, ⟨areaIndex (0,6,9), true, (3833/25000)⟩, ⟨areaIndex (5,6,9), true, (4639/31250)⟩, ⟨areaIndex (2,1,9), true, (143399/1000000)⟩, ⟨areaIndex (3,1,8), true, (29767/250000)⟩, ⟨areaIndex (0,3,8), true, (6983/50000)⟩, ⟨areaIndex (0,4,1), true, (129261/1000000)⟩, ⟨areaIndex (5,1,7), true, (33399/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 81, [16, 674, 661, 54, 5, 22, 607], ⟨areaIndex (2,1,8), true, (181911/1000000)⟩⟩, ⟨.polynomial 21, [17, 33, 662, 206, 6, 648, 608], ⟨areaIndex (2,6,8), true, (158747/1000000)⟩⟩, ⟨.polynomial 23, [625, 31, 67, 10, 650, 635, 601], ⟨areaIndex (3,7,9), true, (44401/250000)⟩⟩, ⟨.polynomial 26, [13, 5, 21, 650, 184, 487, 600], ⟨areaIndex (3,5,6), true, (160959/1000000)⟩⟩, ⟨.polynomial 28, [10, 619, 626, 665, 46, 628, 588], ⟨areaIndex (0,4,7), true, (10323/100000)⟩⟩, ⟨.polynomial 29, [629, 47, 666, 627, 73, 12, 609], ⟨areaIndex (1,7,8), true, (173373/1000000)⟩⟩, ⟨.polynomial 85, [18, 634, 10, 8, 22, 53, 57], ⟨areaIndex (6,8,9), true, (157851/1000000)⟩⟩, ⟨.polynomial 32, [677, 8, 635], ⟨areaIndex (0,3,9), true, (8483/25000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,3,9), true, (8483/25000)⟩, ⟨areaIndex (6,8,9), true, (157851/1000000)⟩, ⟨areaIndex (1,7,8), true, (173373/1000000)⟩, ⟨areaIndex (0,4,7), true, (10323/100000)⟩, ⟨areaIndex (3,5,6), true, (160959/1000000)⟩, ⟨areaIndex (3,7,9), true, (44401/250000)⟩, ⟨areaIndex (2,6,8), true, (158747/1000000)⟩, ⟨areaIndex (2,1,8), true, (181911/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 33, [3, 581, 633], ⟨areaIndex (0,4,5), true, (376973/1000000)⟩⟩, ⟨.polynomial 34, [674, 665, 9], ⟨areaIndex (0,4,8), true, (336881/1000000)⟩⟩, ⟨.polynomial 36, [666, 11, 3], ⟨areaIndex (0,8,9), true, (404171/1000000)⟩⟩, ⟨.polynomial 39, [658, 650, 13], ⟨areaIndex (2,5,9), true, (20903/62500)⟩⟩, ⟨.polynomial 41, [20, 645, 637], ⟨areaIndex (3,4,5), true, (319971/1000000)⟩⟩, ⟨.polynomial 42, [21, 10, 630], ⟨areaIndex (3,4,9), true, (16183/40000)⟩⟩, ⟨.polynomial 80, [10, 644, 63], ⟨areaIndex (3,5,1), true, (53353/125000)⟩⟩, ⟨.polynomial 44, [640, 637, 22], ⟨areaIndex (4,5,1), true, (79899/250000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (4,5,1), true, (79899/250000)⟩, ⟨areaIndex (3,5,1), true, (53353/125000)⟩, ⟨areaIndex (3,4,9), true, (16183/40000)⟩, ⟨areaIndex (3,4,5), true, (319971/1000000)⟩, ⟨areaIndex (2,5,9), true, (20903/62500)⟩, ⟨areaIndex (0,8,9), true, (404171/1000000)⟩, ⟨areaIndex (0,4,8), true, (336881/1000000)⟩, ⟨areaIndex (0,4,5), true, (376973/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 46, [23, 631, 10], ⟨areaIndex (5,1,8), true, (399969/1000000)⟩⟩, ⟨.polynomial 47, [7, 628], ⟨areaIndex (2,4,8), true, (109659/1000000)⟩⟩, ⟨.polynomial 76, [44, 53], ⟨areaIndex (0,2,8), true, (15273/100000)⟩⟩, ⟨.polynomial 48, [7, 629], ⟨areaIndex (0,5,9), true, (108867/1000000)⟩⟩, ⟨.polynomial 82, [33, 605], ⟨areaIndex (4,1,6), true, (144529/1000000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (170101/250000)⟩⟩, ⟨.polynomial 50, [41], ⟨areaIndex (4,5,1), false, (287681/500000)⟩⟩, ⟨.polynomial 51, [10], ⟨areaIndex (3,5,1), false, (680029/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,5,1), false, (680029/1000000)⟩, ⟨areaIndex (4,5,1), false, (287681/500000)⟩, ⟨areaIndex (3,4,1), false, (170101/250000)⟩, ⟨areaIndex (4,1,6), true, (144529/1000000)⟩, ⟨areaIndex (0,5,9), true, (108867/1000000)⟩, ⟨areaIndex (0,2,8), true, (15273/100000)⟩, ⟨areaIndex (2,4,8), true, (109659/1000000)⟩, ⟨areaIndex (5,1,8), true, (399969/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 51, [9], ⟨areaIndex (3,4,5), false, (71647/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [636, 34, 690, 57, 687, 47, 9], ⟨areaIndex (5,1,6), true, (5403/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [637, 35, 691, 58, 68, 46, 648], ⟨areaIndex (1,6,7), true, (128367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [638, 36, 692, 59, 685, 30, 41], ⟨areaIndex (1,6,9), true, (19023/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [638, 675, 39, 60, 53, 38, 15], ⟨areaIndex (3,4,6), true, (187169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [639, 676, 40, 61, 53, 58, 662], ⟨areaIndex (3,6,7), true, (17051/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [629, 655, 104, 605, 683, 665, 46], ⟨areaIndex (3,7,8), true, (39749/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [628, 44, 670, 40, 705, 37, 689], ⟨areaIndex (0,1,6), true, (96847/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,1,6), true, (96847/1000000)⟩, ⟨areaIndex (3,7,8), true, (39749/250000)⟩, ⟨areaIndex (3,6,7), true, (17051/125000)⟩, ⟨areaIndex (3,4,6), true, (187169/1000000)⟩, ⟨areaIndex (1,6,9), true, (19023/125000)⟩, ⟨areaIndex (1,6,7), true, (128367/1000000)⟩, ⟨areaIndex (5,1,6), true, (5403/31250)⟩, ⟨areaIndex (3,4,5), false, (71647/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [629, 649, 72, 607, 706, 38, 690], ⟨areaIndex (0,1,7), true, (21683/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 658, 666, 41, 238, 42, 680], ⟨areaIndex (2,6,7), true, (107507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 659, 667, 42, 12, 10], ⟨areaIndex (3,1,7), false, (569919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 660, 668, 43, 50, 49, 651], ⟨areaIndex (1,7,9), true, (22061/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 661, 669, 44, 664, 49, 38], ⟨areaIndex (6,7,9), true, (18061/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 11, 667, 33, 12, 14], ⟨areaIndex (4,5,6), false, (496121/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [627, 653, 7, 671, 30, 18, 27], ⟨areaIndex (0,7,9), true, (193827/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [628, 654, 8, 672, 24, 22], ⟨areaIndex (5,1,7), true, (66803/500000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (5,1,7), true, (66803/500000)⟩, ⟨areaIndex (0,7,9), true, (193827/1000000)⟩, ⟨areaIndex (4,5,6), false, (496121/1000000)⟩, ⟨areaIndex (6,7,9), true, (18061/125000)⟩, ⟨areaIndex (1,7,9), true, (22061/125000)⟩, ⟨areaIndex (3,1,7), false, (569919/1000000)⟩, ⟨areaIndex (2,6,7), true, (107507/1000000)⟩, ⟨areaIndex (0,1,7), true, (21683/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 13, 10, 670, 717, 714, 66], ⟨areaIndex (0,2,6), true, (33547/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [3, 566, 661, 666, 23, 62, 39], ⟨areaIndex (2,7,8), true, (170713/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [627, 6, 659, 664, 639, 45], ⟨areaIndex (2,7,9), false, (114017/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [628, 7, 660, 665, 62, 29], ⟨areaIndex (3,4,7), true, (6699/50000)⟩⟩, ⟨.polynomial 58, [39, 5, 661], ⟨areaIndex (0,4,9), true, (390057/1000000)⟩⟩, ⟨.polynomial 60, [692, 688, 19], ⟨areaIndex (2,5,1), true, (22431/62500)⟩⟩, ⟨.polynomial 61, [120, 4, 661], ⟨areaIndex (2,5,8), true, (77261/200000)⟩⟩, ⟨.polynomial 83, [18, 677, 26], ⟨areaIndex (3,4,1), true, (212349/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (3,4,1), true, (212349/500000)⟩, ⟨areaIndex (2,5,8), true, (77261/200000)⟩, ⟨areaIndex (2,5,1), true, (22431/62500)⟩, ⟨areaIndex (0,4,9), true, (390057/1000000)⟩, ⟨areaIndex (3,4,7), true, (6699/50000)⟩, ⟨areaIndex (2,7,9), false, (114017/200000)⟩, ⟨areaIndex (2,7,8), true, (170713/1000000)⟩, ⟨areaIndex (0,2,6), true, (33547/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 64, [4, 45, 665], ⟨areaIndex (3,4,9), true, (50573/125000)⟩⟩, ⟨.polynomial 78, [45, 679, 23], ⟨areaIndex (3,5,1), true, (85371/200000)⟩⟩, ⟨.polynomial 65, [683, 19, 665], ⟨areaIndex (3,5,8), true, (86249/250000)⟩⟩, ⟨.polynomial 66, [681, 679, 23], ⟨areaIndex (3,1,9), true, (42273/125000)⟩⟩, ⟨.polynomial 69, [674, 669, 16], ⟨areaIndex (4,1,9), true, (45311/125000)⟩⟩, ⟨.polynomial 70, [673, 670, 16], ⟨areaIndex (4,6,9), true, (41311/125000)⟩⟩, ⟨.polynomial 71, [14, 669, 48], ⟨areaIndex (5,1,8), true, (399979/1000000)⟩⟩, ⟨.polynomial 3, [708, 703, 236, 37, 647], ⟨areaIndex (2,3,4), true, (13913/125000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,3,4), true, (13913/125000)⟩, ⟨areaIndex (5,1,8), true, (399979/1000000)⟩, ⟨areaIndex (4,6,9), true, (41311/125000)⟩, ⟨areaIndex (4,1,9), true, (45311/125000)⟩, ⟨areaIndex (3,1,9), true, (42273/125000)⟩, ⟨areaIndex (3,5,8), true, (86249/250000)⟩, ⟨areaIndex (3,5,1), true, (85371/200000)⟩, ⟨areaIndex (3,4,9), true, (50573/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 74, [631, 695, 704, 22, 13], ⟨areaIndex (2,4,6), true, (80177/500000)⟩⟩, ⟨.polynomial 9, [9, 674, 8, 679, 642], ⟨areaIndex (3,4,7), true, (133991/1000000)⟩⟩, ⟨.polynomial 13, [8, 673, 691, 3, 647], ⟨areaIndex (5,1,7), true, (133613/1000000)⟩⟩, ⟨.polynomial 14, [733, 6, 717, 709, 652], ⟨areaIndex (0,4,1), true, (129271/1000000)⟩⟩, ⟨.polynomial 15, [41, 9, 721, 713, 655], ⟨areaIndex (0,3,8), true, (69837/500000)⟩⟩, ⟨.polynomial 84, [714, 6, 60, 10, 656], ⟨areaIndex (3,1,8), true, (119091/1000000)⟩⟩, ⟨.polynomial 17, [709, 17, 701, 53, 50, 727, 673], ⟨areaIndex (5,6,9), true, (7423/50000)⟩⟩, ⟨.polynomial 75, [10, 733, 11, 728, 14, 31, 41], ⟨areaIndex (0,6,9), true, (153357/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,6,9), true, (153357/1000000)⟩, ⟨areaIndex (5,6,9), true, (7423/50000)⟩, ⟨areaIndex (3,1,8), true, (119091/1000000)⟩, ⟨areaIndex (0,3,8), true, (69837/500000)⟩, ⟨areaIndex (0,4,1), true, (129271/1000000)⟩, ⟨areaIndex (5,1,7), true, (133613/1000000)⟩, ⟨areaIndex (3,4,7), true, (133991/1000000)⟩, ⟨areaIndex (2,4,6), true, (80177/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 20, [729, 17, 720, 130, 54, 711, 674], ⟨areaIndex (4,6,8), true, (150887/1000000)⟩⟩, ⟨.polynomial 21, [14, 24, 726, 270, 4, 712, 672], ⟨areaIndex (2,6,8), true, (79377/500000)⟩⟩, ⟨.polynomial 26, [10, 3, 17, 713, 247, 550, 663], ⟨areaIndex (3,5,6), true, (160967/1000000)⟩⟩, ⟨.polynomial 28, [7, 682, 689, 728, 34, 691, 651], ⟨areaIndex (0,4,7), true, (103233/1000000)⟩⟩, ⟨.polynomial 85, [13, 696, 6, 5, 17, 40, 44], ⟨areaIndex (6,8,9), true, (78953/500000)⟩⟩, ⟨.polynomial 32, [739, 5, 697], ⟨areaIndex (0,3,9), true, (339357/1000000)⟩⟩, ⟨.polynomial 33, [2, 643, 695], ⟨areaIndex (0,4,5), true, (23561/62500)⟩⟩, ⟨.polynomial 34, [736, 727, 6], ⟨areaIndex (0,4,8), true, (336887/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,4,8), true, (336887/1000000)⟩, ⟨areaIndex (0,4,5), true, (23561/62500)⟩, ⟨areaIndex (0,3,9), true, (339357/1000000)⟩, ⟨areaIndex (6,8,9), true, (78953/500000)⟩, ⟨areaIndex (0,4,7), true, (103233/1000000)⟩, ⟨areaIndex (3,5,6), true, (160967/1000000)⟩, ⟨areaIndex (2,6,8), true, (79377/500000)⟩, ⟨areaIndex (4,6,8), true, (150887/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 36, [728, 8, 3], ⟨areaIndex (0,8,9), true, (404263/1000000)⟩⟩, ⟨.polynomial 39, [720, 712, 10], ⟨areaIndex (2,5,9), true, (16723/50000)⟩⟩, ⟨.polynomial 41, [16, 707, 699], ⟨areaIndex (3,4,5), true, (319991/1000000)⟩⟩, ⟨.polynomial 80, [8, 705, 49], ⟨areaIndex (3,5,1), true, (426863/1000000)⟩⟩, ⟨.polynomial 44, [701, 698, 17], ⟨areaIndex (4,5,1), true, (319613/1000000)⟩⟩, ⟨.polynomial 47, [5, 688], ⟨areaIndex (2,4,8), true, (109661/1000000)⟩⟩, ⟨.polynomial 48, [4, 688], ⟨areaIndex (0,5,9), true, (108871/1000000)⟩⟩, ⟨.polynomial 50, [31], ⟨areaIndex (4,5,1), false, (287651/500000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (4,5,1), false, (287651/500000)⟩, ⟨areaIndex (0,5,9), true, (108871/1000000)⟩, ⟨areaIndex (2,4,8), true, (109661/1000000)⟩, ⟨areaIndex (4,5,1), true, (319613/1000000)⟩, ⟨areaIndex (3,5,1), true, (426863/1000000)⟩, ⟨areaIndex (3,4,5), true, (319991/1000000)⟩, ⟨areaIndex (2,5,9), true, (16723/50000)⟩, ⟨areaIndex (0,8,9), true, (404263/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 51, [5], ⟨areaIndex (3,5,1), false, (680009/1000000)⟩⟩, ⟨.polynomial 51, [5], ⟨areaIndex (3,4,5), false, (573137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [693, 25, 747, 41, 744, 36, 5], ⟨areaIndex (5,1,6), true, (43227/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [682, 708, 157, 658, 736, 718, 32], ⟨areaIndex (3,7,8), true, (158997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [2, 709, 717, 26, 32, 31, 700], ⟨areaIndex (1,7,9), true, (176513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [3, 710, 718, 27, 713, 31, 22], ⟨areaIndex (6,7,9), true, (144501/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [5, 3, 716, 19, 4, 6], ⟨areaIndex (4,5,6), false, (62009/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [676, 702, 3, 720, 17, 8, 14], ⟨areaIndex (0,7,9), true, (3877/20000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,7,9), true, (3877/20000)⟩, ⟨areaIndex (4,5,6), false, (62009/125000)⟩, ⟨areaIndex (6,7,9), true, (144501/1000000)⟩, ⟨areaIndex (1,7,9), true, (176513/1000000)⟩, ⟨areaIndex (3,7,8), true, (158997/1000000)⟩, ⟨areaIndex (5,1,6), true, (43227/250000)⟩, ⟨areaIndex (3,4,5), false, (573137/1000000)⟩, ⟨areaIndex (3,5,1), false, (680009/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [1, 613, 708, 713, 10, 41, 22], ⟨areaIndex (2,7,8), true, (170727/1000000)⟩⟩, ⟨.polynomial 58, [21, 1, 706], ⟨areaIndex (0,4,9), true, (390083/1000000)⟩⟩, ⟨.polynomial 61, [164, 1, 705], ⟨areaIndex (2,5,8), true, (386319/1000000)⟩⟩, ⟨.polynomial 65, [724, 7, 706], ⟨areaIndex (3,5,8), true, (344997/1000000)⟩⟩, ⟨.polynomial 69, [714, 709, 7], ⟨areaIndex (4,1,9), true, (362513/1000000)⟩⟩, ⟨.polynomial 70, [713, 710, 7], ⟨areaIndex (4,6,9), true, (330501/1000000)⟩⟩, ⟨.polynomial 17, [741, 4, 733, 23, 20, 759, 705], ⟨areaIndex (5,6,9), true, (29693/200000)⟩⟩, ⟨.polynomial 20, [760, 4, 751, 161, 23, 742, 705], ⟨areaIndex (4,6,8), true, (15089/100000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (4,6,8), true, (15089/100000)⟩, ⟨areaIndex (5,6,9), true, (29693/200000)⟩, ⟨areaIndex (4,6,9), true, (330501/1000000)⟩, ⟨areaIndex (4,1,9), true, (362513/1000000)⟩, ⟨areaIndex (3,5,8), true, (344997/1000000)⟩, ⟨areaIndex (2,5,8), true, (386319/1000000)⟩, ⟨areaIndex (0,4,9), true, (390083/1000000)⟩, ⟨areaIndex (2,7,8), true, (170727/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 34, [761, 752, 0], ⟨areaIndex (0,4,8), true, (33689/100000)⟩⟩, ⟨.polynomial 39, [744, 736, 2], ⟨areaIndex (2,5,9), true, (66893/200000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (2,5,9), true, (66893/200000)⟩, ⟨areaIndex (0,4,8), true, (33689/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-33689/100000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-66893/200000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-344997/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-362513/1000000),[])]
def factor5 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-330501/1000000),[])]
def factor9 : Polynomial := [(1,[2]),(-1,[4])]
def factor10 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (33689/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((33689/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,8), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (66893/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((66893/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (344997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((344997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (362513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((362513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,9), true, (330501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((330501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((213103/500000),(220/251)), ((426199/1000000),(220/251)), ((213103/500000),(220/251)), ((426199/1000000),(220/251)), ((43301/200000),(635101/1000000)), ((43301/200000),(317547/500000)), ((519189/1000000),(838157/1000000)), ((20763/40000),(16763/20000)), ((192793/250000),1), ((31/251),(107921/200000)), ((31/251),(54203/100000)), ((788487/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((212291/500000),(220/251)), ((23343/55000),(220/251)), ((17043/40000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(690253/1000000)), ((43301/200000),(43143/62500)), ((259177/500000),(220/251)), ((258709/500000),(419129/500000)), ((769763/1000000),1), ((31/251),(107921/200000)), ((31/251),(54203/100000)), ((786931/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(107921/200000)⟩, ⟨1,10,true,(10962/15625)⟩, ⟨2,4,true,(17043/40000)⟩, ⟨2,12,false,(54203/100000)⟩, ⟨3,10,true,(769763/1000000)⟩, ⟨4,13,true,(786931/1000000)⟩, ⟨5,8,true,(259177/500000)⟩, ⟨6,9,false,(419129/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((17043/40000),(220/251)), ((425943/1000000),(220/251)), ((426171/1000000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(317667/500000)), ((43301/200000),(317601/500000)), ((259177/500000),(83839/100000)), ((258709/500000),(419129/500000)), ((771083/1000000),1), ((31/251),(107921/200000)), ((31/251),(54203/100000)), ((786931/1000000),1)]
def cutGroup1 : List Cut := [⟨7,8,false,(83839/100000)⟩, ⟨8,7,false,(687459/1000000)⟩, ⟨9,2,true,(17043/40000)⟩, ⟨10,6,false,(317667/500000)⟩, ⟨11,7,false,(317601/500000)⟩, ⟨0,3,true,(425943/1000000)⟩, ⟨2,4,true,(426171/1000000)⟩, ⟨3,10,true,(771083/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((426171/1000000),(220/251)), ((425943/1000000),(220/251)), ((426171/1000000),(220/251)), ((425943/1000000),(220/251)), ((43301/200000),(635223/1000000)), ((43301/200000),(317601/500000)), ((129781/250000),(838279/1000000)), ((8097/15625),(16763/20000)), ((771083/1000000),1), ((31/251),(107921/200000)), ((31/251),(54203/100000)), ((787119/1000000),1)]
def cutGroup2 : List Cut := [⟨4,13,true,(787119/1000000)⟩, ⟨12,9,true,(8097/15625)⟩, ⟨5,8,true,(129781/250000)⟩, ⟨6,9,false,(16763/20000)⟩, ⟨7,8,false,(838279/1000000)⟩, ⟨13,5,true,(425943/1000000)⟩, ⟨9,2,true,(426171/1000000)⟩, ⟨10,6,false,(635223/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((426171/1000000),(220/251)), ((426199/1000000),(220/251)), ((213103/500000),(220/251)), ((425943/1000000),(220/251)), ((43301/200000),(635223/1000000)), ((43301/200000),(317547/500000)), ((519189/1000000),(838157/1000000)), ((20763/40000),(16763/20000)), ((192793/250000),1), ((31/251),(107921/200000)), ((31/251),(54203/100000)), ((788487/1000000),1)]
def cutGroup3 : List Cut := [⟨11,7,false,(317547/500000)⟩, ⟨0,3,true,(426199/1000000)⟩, ⟨2,4,true,(213103/500000)⟩, ⟨3,10,true,(192793/250000)⟩, ⟨4,13,true,(788487/1000000)⟩, ⟨12,9,true,(20763/40000)⟩, ⟨5,8,true,(519189/1000000)⟩, ⟨7,8,false,(838157/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨13,5,true,(426199/1000000)⟩, ⟨9,2,true,(213103/500000)⟩, ⟨10,6,false,(635101/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  exact coordinate_bounds p hbox hs hstate85


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1168238514839/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2193968624667/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((42107667457/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-58419891985361/251000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2481989624667/50200000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((388981239/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((798441827693/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3590244759451/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb10 := (Bracket.fact (6,0,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,0,3) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,0,4) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb13 := (Bracket.fact (3,6,5) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb14 := (Bracket.fact (6,2,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb15 := (Bracket.fact (7,2,5) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,3) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (52864745581/63001000000)⟩, ⟨areaIndex (4,1,9), false, (573801/1000000)⟩, ⟨areaIndex (4,5,1), false, (573801/1000000)⟩, ⟨areaIndex (3,8,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (286897/500000)⟩, ⟨areaIndex (3,4,9), false, (26432345557/31500500000)⟩, ⟨areaIndex (3,4,5), false, (286897/500000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (140297016947/250000000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,8), false, (26432345557/31500500000)⟩, ⟨areaIndex (2,5,1), false, (26438663729/31500500000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (52864745581/63001000000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (5261753543/6300100000)⟩, ⟨areaIndex (0,3,7), false, (45984342617/63001000000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (213103/500000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (426199/1000000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (426199/1000000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (213103/500000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52864745581/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52864745581/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (573801/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((573801/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (573801/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((573801/1000000))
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
    cap_seed hs (3,5,8) false (286897/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((286897/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26432345557/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26432345557/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (286897/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((286897/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (140297016947/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((140297016947/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (26432345557/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((26432345557/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52864745581/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52864745581/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (5261753543/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5261753543/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (45984342617/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((45984342617/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (213103/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-213103/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (426199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-426199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (426199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-426199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (213103/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-213103/500000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [92, 76, 90, 83, 23], ⟨areaIndex (0,2,8), true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [83, 72, 81, 77, 20], ⟨areaIndex (0,5,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 2, [93, 58, 91, 65, 16], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [71, 66, 70, 67, 11], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [70, 58, 67, 66, 14], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [73, 51, 72, 52, 8], ⟨areaIndex (2,3,5), true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [87, 45, 85, 48, 26], ⟨areaIndex (4,1,8), true, (125347/1000000)⟩⟩, ⟨.polynomial 7, [3, 45, 70, 59, 22], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (4,1,8), true, (125347/1000000)⟩, ⟨areaIndex (2,3,5), true, (125347/1000000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (0,5,6), true, (120173/1000000)⟩, ⟨areaIndex (0,2,8), true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 40, 71, 45, 9], ⟨areaIndex (2,4,7), true, (90779/500000)⟩⟩, ⟨.polynomial 9, [60, 41, 1, 46, 10], ⟨areaIndex (3,4,7), true, (116813/1000000)⟩⟩, ⟨.polynomial 10, [96, 40, 86, 58, 15], ⟨areaIndex (0,5,7), true, (181561/1000000)⟩⟩, ⟨.polynomial 11, [88, 50, 87, 53, 31], ⟨areaIndex (5,1,8), true, (9161/31250)⟩⟩, ⟨.polynomial 12, [6, 50, 71, 64, 27], ⟨areaIndex (3,5,9), true, (129707/1000000)⟩⟩, ⟨.polynomial 13, [62, 43, 61, 1, 18], ⟨areaIndex (5,1,7), true, (7287/62500)⟩⟩, ⟨.polynomial 14, [103, 50, 87, 79, 23], ⟨areaIndex (0,4,1), true, (23373/200000)⟩⟩, ⟨.polynomial 15, [14, 62, 91, 83, 26], ⟨areaIndex (0,3,8), true, (111243/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,8), true, (111243/1000000)⟩, ⟨areaIndex (0,4,1), true, (23373/200000)⟩, ⟨areaIndex (5,1,7), true, (7287/62500)⟩, ⟨areaIndex (3,5,9), true, (129707/1000000)⟩, ⟨areaIndex (5,1,8), true, (9161/31250)⟩, ⟨areaIndex (0,5,7), true, (181561/1000000)⟩, ⟨areaIndex (3,4,7), true, (116813/1000000)⟩, ⟨areaIndex (2,4,7), true, (90779/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 52, 89, 79, 34], ⟨areaIndex (2,1,9), true, (111243/1000000)⟩⟩, ⟨.polynomial 17, [79, 95, 71, 99, 76, 97, 43], ⟨areaIndex (5,6,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 18, [54, 106, 1, 98, 81, 93, 32], ⟨areaIndex (0,6,9), true, (115043/1000000)⟩⟩, ⟨.polynomial 19, [53, 3, 62, 98, 11, 90, 35], ⟨areaIndex (3,4,6), true, (12033/125000)⟩⟩, ⟨.polynomial 20, [100, 80, 91, 86, 99, 82, 45], ⟨areaIndex (4,6,8), true, (112813/1000000)⟩⟩, ⟨.polynomial 21, [68, 109, 97, 91, 5, 83, 44], ⟨areaIndex (2,6,8), true, (115043/1000000)⟩⟩, ⟨.polynomial 22, [59, 9, 54, 71, 58, 70, 29], ⟨areaIndex (1,7,9), true, (135321/1000000)⟩⟩, ⟨.polynomial 23, [61, 92, 82, 13, 86, 71, 38], ⟨areaIndex (3,7,9), true, (76653/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,7,9), true, (76653/500000)⟩, ⟨areaIndex (1,7,9), true, (135321/1000000)⟩, ⟨areaIndex (2,6,8), true, (115043/1000000)⟩, ⟨areaIndex (4,6,8), true, (112813/1000000)⟩, ⟨areaIndex (3,4,6), true, (12033/125000)⟩, ⟨areaIndex (0,6,9), true, (115043/1000000)⟩, ⟨areaIndex (5,6,9), true, (112813/1000000)⟩, ⟨areaIndex (2,1,9), true, (111243/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [85, 17, 54, 89, 84, 61, 26], ⟨areaIndex (2,7,8), true, (33653/250000)⟩⟩, ⟨.polynomial 25, [73, 18, 55, 76, 72, 62, 27], ⟨areaIndex (3,7,8), true, (33653/250000)⟩⟩, ⟨.polynomial 26, [22, 8, 18, 88, 93, 67, 39], ⟨areaIndex (3,5,6), true, (33337/250000)⟩⟩, ⟨.polynomial 27, [23, 56, 90, 75, 94, 67, 33], ⟨areaIndex (2,5,7), true, (119281/1000000)⟩⟩, ⟨.polynomial 28, [13, 58, 65, 104, 102, 67, 28], ⟨areaIndex (0,4,7), true, (6261/62500)⟩⟩, ⟨.polynomial 29, [68, 103, 105, 66, 108, 15, 49], ⟨areaIndex (1,7,8), true, (153217/1000000)⟩⟩, ⟨.polynomial 30, [77, 11, 106, 73, 14, 12, 53], ⟨areaIndex (6,8,9), true, (62287/500000)⟩⟩, ⟨.polynomial 31, [116, 111, 11], ⟨areaIndex (0,3,4), true, (35283/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4), true, (35283/125000)⟩, ⟨areaIndex (6,8,9), true, (62287/500000)⟩, ⟨areaIndex (1,7,8), true, (153217/1000000)⟩, ⟨areaIndex (0,4,7), true, (6261/62500)⟩, ⟨areaIndex (2,5,7), true, (119281/1000000)⟩, ⟨areaIndex (3,5,6), true, (33337/250000)⟩, ⟨areaIndex (3,7,8), true, (33653/250000)⟩, ⟨areaIndex (2,7,8), true, (33653/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [117, 13, 75], ⟨areaIndex (0,3,9), true, (301043/1000000)⟩⟩, ⟨.polynomial 33, [4, 22, 73], ⟨areaIndex (0,4,5), true, (374737/1000000)⟩⟩, ⟨.polynomial 34, [114, 105, 13], ⟨areaIndex (0,4,8), true, (298813/1000000)⟩⟩, ⟨.polynomial 35, [24, 52, 65], ⟨areaIndex (0,7,8), false, (300967/500000)⟩⟩, ⟨.polynomial 36, [107, 17, 5], ⟨areaIndex (0,8,9), true, (332617/1000000)⟩⟩, ⟨.polynomial 37, [28, 9, 77], ⟨areaIndex (2,4,5), true, (393839/1000000)⟩⟩, ⟨.polynomial 38, [29, 51, 70], ⟨areaIndex (2,7,9), false, (601937/1000000)⟩⟩, ⟨.polynomial 39, [101, 93, 21], ⟨areaIndex (2,5,9), true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,9), true, (298813/1000000)⟩, ⟨areaIndex (2,7,9), false, (601937/1000000)⟩, ⟨areaIndex (2,4,5), true, (393839/1000000)⟩, ⟨areaIndex (0,8,9), true, (332617/1000000)⟩, ⟨areaIndex (0,7,8), false, (300967/500000)⟩, ⟨areaIndex (0,4,8), true, (298813/1000000)⟩, ⟨areaIndex (0,4,5), true, (374737/1000000)⟩, ⟨areaIndex (0,3,9), true, (301043/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [12, 15, 70], ⟨areaIndex (2,5,8), true, (346893/1000000)⟩⟩, ⟨.polynomial 41, [31, 89, 81], ⟨areaIndex (3,4,5), true, (302813/1000000)⟩⟩, ⟨.polynomial 42, [32, 18, 74], ⟨areaIndex (3,4,9), true, (363119/1000000)⟩⟩, ⟨.polynomial 43, [91, 17, 73], ⟨areaIndex (3,5,8), true, (80153/250000)⟩⟩, ⟨.polynomial 44, [84, 81, 30], ⟨areaIndex (4,5,1), true, (4728/15625)⟩⟩, ⟨.polynomial 45, [82, 77, 22], ⟨areaIndex (4,1,9), true, (321321/1000000)⟩⟩, ⟨.polynomial 46, [32, 76, 16], ⟨areaIndex (5,1,8), true, (362809/1000000)⟩⟩, ⟨.polynomial 47, [12, 73], ⟨areaIndex (2,4,8), true, (97267/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,8), true, (97267/1000000)⟩, ⟨areaIndex (5,1,8), true, (362809/1000000)⟩, ⟨areaIndex (4,1,9), true, (321321/1000000)⟩, ⟨areaIndex (4,5,1), true, (4728/15625)⟩, ⟨areaIndex (3,5,8), true, (80153/250000)⟩, ⟨areaIndex (3,4,9), true, (363119/1000000)⟩, ⟨areaIndex (3,4,5), true, (302813/1000000)⟩, ⟨areaIndex (2,5,8), true, (346893/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [8, 73], ⟨areaIndex (0,5,9), true, (97267/1000000)⟩⟩, ⟨.polynomial 49, [45], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (10897/15625)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (697187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [78, 47, 132, 140, 126, 109, 89], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [78, 115, 51, 141, 21, 49, 11], ⟨areaIndex (3,4,6), true, (154267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [79, 116, 52, 142, 138, 123, 102], ⟨areaIndex (3,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 1, 135, 140, 132, 104, 10], ⟨areaIndex (5,1,6), true, (153143/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,6), true, (153143/1000000)⟩, ⟨areaIndex (3,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,4,6), true, (154267/1000000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,5,1), false, (697187/1000000)⟩, ⟨areaIndex (3,4,1), false, (10897/15625)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (0,5,9), true, (97267/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [80, 2, 136, 141, 129, 100, 10], ⟨areaIndex (1,6,9), true, (138907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [79, 2, 129, 142, 22, 107, 90], ⟨areaIndex (4,6,8), true, (31573/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [79, 101, 39, 143, 47, 106, 87], ⟨areaIndex (5,6,7), true, (102861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [23, 87, 130, 131, 48, 135], ⟨areaIndex (0,5,6), true, (5411/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 29, 41, 131, 152, 128, 127], ⟨areaIndex (2,3,6), true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [76, 101, 33, 52, 129, 111, 17], ⟨areaIndex (3,7,8), true, (15289/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 96, 116, 57, 151, 47, 135], ⟨areaIndex (0,1,6), true, (23883/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 95, 116, 54, 152, 48, 136], ⟨areaIndex (0,1,7), true, (25149/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,7), true, (25149/250000)⟩, ⟨areaIndex (0,1,6), true, (23883/250000)⟩, ⟨areaIndex (3,7,8), true, (15289/100000)⟩, ⟨areaIndex (2,3,6), true, (22547/200000)⟩, ⟨areaIndex (0,5,6), true, (5411/40000)⟩, ⟨areaIndex (5,6,7), true, (102861/1000000)⟩, ⟨areaIndex (4,6,8), true, (31573/250000)⟩, ⟨areaIndex (1,6,9), true, (138907/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [77, 96, 117, 55, 78, 73], ⟨areaIndex (2,1,7), false, (359091/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [77, 9, 123, 127, 61, 23, 116], ⟨areaIndex (3,4,6), true, (80569/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 13, 121, 124, 26, 97, 95], ⟨areaIndex (5,6,9), true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [28, 94, 121, 122, 58, 130], ⟨areaIndex (2,4,6), true, (67637/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [75, 108, 116, 58, 7, 0, 130], ⟨areaIndex (2,6,7), true, (2061/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [76, 109, 117, 59, 136, 132, 29], ⟨areaIndex (2,7,9), true, (43787/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [77, 110, 118, 60, 114, 24, 101], ⟨areaIndex (1,7,9), true, (20019/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [78, 111, 119, 61, 114, 105, 4], ⟨areaIndex (6,7,9), true, (65017/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (6,7,9), true, (65017/500000)⟩, ⟨areaIndex (1,7,9), true, (20019/125000)⟩, ⟨areaIndex (2,7,9), true, (43787/125000)⟩, ⟨areaIndex (2,6,7), true, (2061/20000)⟩, ⟨areaIndex (2,4,6), true, (67637/500000)⟩, ⟨areaIndex (5,6,9), true, (25367/200000)⟩, ⟨areaIndex (3,4,6), true, (80569/500000)⟩, ⟨areaIndex (2,1,7), false, (359091/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [20, 16, 117, 45, 79, 74], ⟨areaIndex (4,5,6), false, (497259/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [78, 103, 11, 121, 57, 90], ⟨areaIndex (0,7,8), false, (287171/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [79, 104, 12, 122, 41, 25, 37], ⟨areaIndex (0,7,9), true, (4211/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [80, 105, 13, 123, 23, 79], ⟨areaIndex (3,1,7), false, (583023/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [81, 106, 14, 124, 125, 29], ⟨areaIndex (5,1,7), true, (63941/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 24, 22, 122, 169, 166, 164], ⟨areaIndex (0,2,6), true, (122669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [80, 1, 115, 118, 158, 18, 15], ⟨areaIndex (0,6,7), true, (50131/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 20, 114, 119, 31, 38, 57], ⟨areaIndex (2,7,8), true, (147277/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,7,8), true, (147277/1000000)⟩, ⟨areaIndex (0,6,7), true, (50131/500000)⟩, ⟨areaIndex (0,2,6), true, (122669/1000000)⟩, ⟨areaIndex (5,1,7), true, (63941/500000)⟩, ⟨areaIndex (3,1,7), false, (583023/1000000)⟩, ⟨areaIndex (0,7,9), true, (4211/25000)⟩, ⟨areaIndex (0,7,8), false, (287171/500000)⟩, ⟨areaIndex (4,5,6), false, (497259/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [81, 9, 112, 117, 76, 30, 147], ⟨areaIndex (2,3,7), true, (5269/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [82, 10, 113, 118, 94, 64], ⟨areaIndex (2,7,9), false, (114869/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [83, 11, 114, 119, 133, 39], ⟨areaIndex (3,4,7), true, (12793/100000)⟩⟩, ⟨.polynomial 52, [5, 163, 15], ⟨areaIndex (0,2,4), true, (350943/1000000)⟩⟩, ⟨.polynomial 53, [6, 24, 146], ⟨areaIndex (0,2,5), true, (10967/31250)⟩⟩, ⟨.polynomial 54, [7, 6, 16], ⟨areaIndex (0,2,7), true, (325981/1000000)⟩⟩, ⟨.polynomial 55, [171, 166, 20], ⟨areaIndex (0,3,4), true, (173569/500000)⟩⟩, ⟨.polynomial 56, [172, 8, 32], ⟨areaIndex (0,3,7), true, (311331/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,7), true, (311331/1000000)⟩, ⟨areaIndex (0,3,4), true, (173569/500000)⟩, ⟨areaIndex (0,2,7), true, (325981/1000000)⟩, ⟨areaIndex (0,2,5), true, (10967/31250)⟩, ⟨areaIndex (0,2,4), true, (350943/1000000)⟩, ⟨areaIndex (3,4,7), true, (12793/100000)⟩, ⟨areaIndex (2,7,9), false, (114869/200000)⟩, ⟨areaIndex (2,3,7), true, (5269/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [168, 159, 30], ⟨areaIndex (0,4,8), true, (78073/250000)⟩⟩, ⟨.polynomial 58, [60, 14, 121], ⟨areaIndex (0,4,9), true, (22601/62500)⟩⟩, ⟨.polynomial 59, [29, 144, 133], ⟨areaIndex (2,3,9), true, (59747/200000)⟩⟩, ⟨.polynomial 60, [153, 149, 35], ⟨areaIndex (2,5,1), true, (339143/1000000)⟩⟩, ⟨.polynomial 61, [64, 12, 122], ⟨areaIndex (2,5,8), true, (179779/500000)⟩⟩, ⟨.polynomial 62, [155, 147, 26], ⟨areaIndex (2,5,9), true, (62567/200000)⟩⟩, ⟨.polynomial 63, [152, 25, 41], ⟨areaIndex (2,1,7), true, (314119/1000000)⟩⟩, ⟨.polynomial 64, [12, 71, 127], ⟨areaIndex (3,4,9), true, (93559/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,9), true, (93559/250000)⟩, ⟨areaIndex (2,1,7), true, (314119/1000000)⟩, ⟨areaIndex (2,5,9), true, (62567/200000)⟩, ⟨areaIndex (2,5,8), true, (179779/500000)⟩, ⟨areaIndex (2,5,1), true, (339143/1000000)⟩, ⟨areaIndex (2,3,9), true, (59747/200000)⟩, ⟨areaIndex (0,4,9), true, (22601/62500)⟩, ⟨areaIndex (0,4,8), true, (78073/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [144, 34, 126], ⟨areaIndex (3,5,8), true, (33889/100000)⟩⟩, ⟨.polynomial 66, [142, 140, 40], ⟨areaIndex (3,1,9), true, (324907/1000000)⟩⟩, ⟨.polynomial 67, [138, 135, 21], ⟨areaIndex (4,5,1), true, (156941/500000)⟩⟩, ⟨.polynomial 68, [139, 134, 40], ⟨areaIndex (4,5,6), true, (288861/1000000)⟩⟩, ⟨.polynomial 69, [137, 132, 29], ⟨areaIndex (4,1,9), true, (43269/125000)⟩⟩, ⟨.polynomial 70, [136, 133, 29], ⟨areaIndex (4,6,9), true, (158017/500000)⟩⟩, ⟨.polynomial 71, [25, 132, 72], ⟨areaIndex (5,1,8), true, (374099/1000000)⟩⟩, ⟨.polynomial 0, [195, 179, 18, 87, 126], ⟨areaIndex (0,2,8), true, (118177/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,8), true, (118177/1000000)⟩, ⟨areaIndex (5,1,8), true, (374099/1000000)⟩, ⟨areaIndex (4,6,9), true, (158017/500000)⟩, ⟨areaIndex (4,1,9), true, (43269/125000)⟩, ⟨areaIndex (4,5,6), true, (288861/1000000)⟩, ⟨areaIndex (4,5,1), true, (156941/500000)⟩, ⟨areaIndex (3,1,9), true, (324907/1000000)⟩, ⟨areaIndex (3,5,8), true, (33889/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [93, 175, 180, 25, 30], ⟨areaIndex (0,5,6), true, (150549/1000000)⟩⟩, ⟨.polynomial 2, [21, 88, 194, 168, 119], ⟨areaIndex (0,2,9), true, (118177/1000000)⟩⟩, ⟨.polynomial 3, [174, 169, 15, 58, 114], ⟨areaIndex (2,3,4), true, (26697/250000)⟩⟩, ⟨.polynomial 73, [98, 161, 170, 38, 25], ⟨areaIndex (2,4,6), true, (153917/1000000)⟩⟩, ⟨.polynomial 6, [93, 147, 19, 9, 128], ⟨areaIndex (4,1,8), true, (157813/1000000)⟩⟩, ⟨.polynomial 9, [160, 141, 13, 146, 110], ⟨areaIndex (3,4,7), true, (32433/250000)⟩⟩, ⟨.polynomial 13, [159, 140, 158, 7, 115], ⟨areaIndex (5,1,7), true, (8107/62500)⟩⟩, ⟨.polynomial 14, [200, 10, 184, 176, 120], ⟨areaIndex (0,4,1), true, (127993/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,1), true, (127993/1000000)⟩, ⟨areaIndex (5,1,7), true, (8107/62500)⟩, ⟨areaIndex (3,4,7), true, (32433/250000)⟩, ⟨areaIndex (4,1,8), true, (157813/1000000)⟩, ⟨areaIndex (2,4,6), true, (153917/1000000)⟩, ⟨areaIndex (2,3,4), true, (26697/250000)⟩, ⟨areaIndex (0,2,9), true, (118177/1000000)⟩, ⟨areaIndex (0,5,6), true, (150549/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [8, 15, 188, 180, 123], ⟨areaIndex (0,3,8), true, (24929/200000)⟩⟩, ⟨.polynomial 16, [7, 12, 186, 176, 131], ⟨areaIndex (2,1,9), true, (125667/1000000)⟩⟩, ⟨.polynomial 17, [176, 24, 168, 80, 20, 194, 140], ⟨areaIndex (5,6,9), true, (35353/250000)⟩⟩, ⟨.polynomial 74, [14, 200, 17, 195, 19, 52, 64], ⟨areaIndex (0,6,9), true, (140749/1000000)⟩⟩, ⟨.polynomial 20, [196, 23, 187, 78, 27, 178, 141], ⟨areaIndex (4,6,8), true, (35909/250000)⟩⟩, ⟨.polynomial 21, [20, 39, 193, 56, 4, 179, 140], ⟨areaIndex (2,6,8), true, (149917/1000000)⟩⟩, ⟨.polynomial 23, [156, 37, 24, 8, 181, 166, 133], ⟨areaIndex (3,7,9), true, (170111/1000000)⟩⟩, ⟨.polynomial 24, [91, 10, 149, 184, 26, 156, 121], ⟨areaIndex (2,7,8), true, (160159/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,7,8), true, (160159/1000000)⟩, ⟨areaIndex (3,7,9), true, (170111/1000000)⟩, ⟨areaIndex (2,6,8), true, (149917/1000000)⟩, ⟨areaIndex (4,6,8), true, (35909/250000)⟩, ⟨areaIndex (0,6,9), true, (140749/1000000)⟩, ⟨areaIndex (5,6,9), true, (35353/250000)⟩, ⟨areaIndex (2,1,9), true, (125667/1000000)⟩, ⟨areaIndex (0,3,8), true, (24929/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [13, 5, 24, 182, 29, 20, 133], ⟨areaIndex (3,5,6), true, (155389/1000000)⟩⟩, ⟨.polynomial 27, [14, 150, 184, 169, 30, 161, 127], ⟨areaIndex (2,5,7), true, (60931/500000)⟩⟩, ⟨.polynomial 28, [10, 152, 159, 198, 58, 161, 122], ⟨areaIndex (0,4,7), true, (25563/250000)⟩⟩, ⟨.polynomial 29, [162, 59, 199, 160, 34, 12, 143], ⟨areaIndex (1,7,8), true, (41451/250000)⟩⟩, ⟨.polynomial 30, [27, 8, 200, 167, 11, 9, 147], ⟨areaIndex (6,8,9), true, (74083/500000)⟩⟩, ⟨.polynomial 32, [210, 9, 168], ⟨areaIndex (0,3,9), true, (326749/1000000)⟩⟩, ⟨.polynomial 33, [3, 115, 166], ⟨areaIndex (0,4,5), true, (376813/1000000)⟩⟩, ⟨.polynomial 34, [207, 198, 10], ⟨areaIndex (0,4,8), true, (82409/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,4,8), true, (82409/250000)⟩, ⟨areaIndex (0,4,5), true, (376813/1000000)⟩, ⟨areaIndex (0,3,9), true, (326749/1000000)⟩, ⟨areaIndex (6,8,9), true, (74083/500000)⟩, ⟨areaIndex (1,7,8), true, (41451/250000)⟩, ⟨areaIndex (0,4,7), true, (25563/250000)⟩, ⟨areaIndex (2,5,7), true, (60931/500000)⟩, ⟨areaIndex (3,5,6), true, (155389/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [199, 12, 3], ⟨areaIndex (0,8,9), true, (76383/200000)⟩⟩, ⟨.polynomial 37, [120, 7, 169], ⟨areaIndex (2,4,5), true, (19821/50000)⟩⟩, ⟨.polynomial 39, [192, 184, 15], ⟨areaIndex (2,5,9), true, (81853/250000)⟩⟩, ⟨.polynomial 40, [9, 11, 161], ⟨areaIndex (2,5,8), true, (375021/1000000)⟩⟩, ⟨.polynomial 41, [22, 180, 172], ⟨areaIndex (3,4,5), true, (78933/250000)⟩⟩, ⟨.polynomial 42, [23, 14, 165], ⟨areaIndex (3,4,9), true, (392843/1000000)⟩⟩, ⟨.polynomial 44, [174, 171, 23], ⟨areaIndex (4,5,1), true, (4933/15625)⟩⟩, ⟨.polynomial 46, [24, 165, 11], ⟨areaIndex (5,1,8), true, (97129/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,1,8), true, (97129/250000)⟩, ⟨areaIndex (4,5,1), true, (4933/15625)⟩, ⟨areaIndex (3,4,9), true, (392843/1000000)⟩, ⟨areaIndex (3,4,5), true, (78933/250000)⟩, ⟨areaIndex (2,5,8), true, (375021/1000000)⟩, ⟨areaIndex (2,5,9), true, (81853/250000)⟩, ⟨areaIndex (2,4,5), true, (19821/50000)⟩, ⟨areaIndex (0,8,9), true, (76383/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [8, 162], ⟨areaIndex (2,4,8), true, (1073/10000)⟩⟩, ⟨.polynomial 75, [51, 63], ⟨areaIndex (0,2,8), true, (28593/200000)⟩⟩, ⟨.polynomial 48, [7, 163], ⟨areaIndex (0,5,9), true, (6661/62500)⟩⟩, ⟨.polynomial 76, [53, 57], ⟨areaIndex (0,2,9), true, (35741/250000)⟩⟩, ⟨.polynomial 49, [33], ⟨areaIndex (2,3,1), true, (26697/250000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (10692/15625)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (171067/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [169, 35, 223, 65, 220, 51, 8], ⟨areaIndex (5,1,6), true, (165769/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,6), true, (165769/1000000)⟩, ⟨areaIndex (3,5,1), false, (171067/250000)⟩, ⟨areaIndex (3,4,1), false, (10692/15625)⟩, ⟨areaIndex (2,3,1), true, (26697/250000)⟩, ⟨areaIndex (0,2,9), true, (35741/250000)⟩, ⟨areaIndex (0,5,9), true, (6661/62500)⟩, ⟨areaIndex (0,2,8), true, (28593/200000)⟩, ⟨areaIndex (2,4,8), true, (1073/10000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [170, 36, 224, 66, 80, 49, 181], ⟨areaIndex (1,6,7), true, (124497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [170, 207, 40, 67, 58, 38, 12], ⟨areaIndex (3,4,6), true, (176329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [171, 208, 41, 68, 58, 65, 194], ⟨areaIndex (3,6,7), true, (32719/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [171, 1, 227, 232, 220, 49, 46], ⟨areaIndex (1,6,9), true, (29349/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [164, 23, 32, 219, 240, 216, 57], ⟨areaIndex (2,3,6), true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [164, 189, 27, 140, 217, 199, 52], ⟨areaIndex (3,7,8), true, (1577/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [163, 48, 204, 42, 239, 38, 223], ⟨areaIndex (0,1,6), true, (12089/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [164, 183, 81, 142, 240, 39, 224], ⟨areaIndex (0,1,7), true, (21397/200000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,1,7), true, (21397/200000)⟩, ⟨areaIndex (0,1,6), true, (12089/125000)⟩, ⟨areaIndex (3,7,8), true, (1577/10000)⟩, ⟨areaIndex (2,3,6), true, (114829/1000000)⟩, ⟨areaIndex (1,6,9), true, (29349/200000)⟩, ⟨areaIndex (3,6,7), true, (32719/250000)⟩, ⟨areaIndex (3,4,6), true, (176329/1000000)⟩, ⟨areaIndex (1,6,7), true, (124497/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [159, 192, 200, 42, 3, 44, 214], ⟨areaIndex (2,6,7), true, (106411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [160, 193, 201, 43, 62, 216, 22], ⟨areaIndex (2,7,9), true, (184641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [161, 194, 202, 44, 12, 11], ⟨areaIndex (3,1,7), false, (4587/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [162, 195, 203, 45, 57, 54, 186], ⟨areaIndex (1,7,9), true, (171617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [163, 196, 204, 46, 199, 54, 41], ⟨areaIndex (6,7,9), true, (70047/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 13, 202, 36, 164, 159], ⟨areaIndex (4,5,6), false, (247907/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [163, 188, 8, 206, 45, 175], ⟨areaIndex (0,7,8), false, (572169/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [164, 189, 9, 207, 33, 20, 30], ⟨areaIndex (0,7,9), true, (23361/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,7,9), true, (23361/125000)⟩, ⟨areaIndex (0,7,8), false, (572169/1000000)⟩, ⟨areaIndex (4,5,6), false, (247907/500000)⟩, ⟨areaIndex (6,7,9), true, (70047/500000)⟩, ⟨areaIndex (1,7,9), true, (171617/1000000)⟩, ⟨areaIndex (3,1,7), false, (4587/8000)⟩, ⟨areaIndex (2,7,9), true, (184641/500000)⟩, ⟨areaIndex (2,6,7), true, (106411/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [165, 190, 10, 208, 209, 24], ⟨areaIndex (5,1,7), true, (132049/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [6, 16, 14, 206, 253, 250, 75], ⟨areaIndex (0,2,6), true, (32697/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [164, 1, 199, 202, 242, 57, 11], ⟨areaIndex (0,6,7), true, (102929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 104, 198, 203, 26, 31, 45], ⟨areaIndex (2,7,8), true, (16551/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [165, 8, 196, 201, 57, 23, 73], ⟨areaIndex (2,3,7), true, (68949/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [166, 9, 197, 202, 178, 51], ⟨areaIndex (2,7,9), false, (71501/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [167, 10, 198, 203, 217, 32], ⟨areaIndex (3,4,7), true, (132747/1000000)⟩⟩, ⟨.polynomial 54, [5, 4, 14], ⟨areaIndex (0,2,7), true, (10629/31250)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,2,7), true, (10629/31250)⟩, ⟨areaIndex (3,4,7), true, (132747/1000000)⟩, ⟨areaIndex (2,7,9), false, (71501/125000)⟩, ⟨areaIndex (2,3,7), true, (68949/500000)⟩, ⟨areaIndex (2,7,8), true, (16551/100000)⟩, ⟨areaIndex (0,6,7), true, (102929/1000000)⟩, ⟨areaIndex (0,2,6), true, (32697/250000)⟩, ⟨areaIndex (5,1,7), true, (132049/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [253, 5, 21], ⟨areaIndex (0,3,7), true, (65361/200000)⟩⟩, ⟨.polynomial 58, [46, 9, 201], ⟨areaIndex (0,4,9), true, (19107/50000)⟩⟩, ⟨.polynomial 59, [21, 224, 213], ⟨areaIndex (2,3,9), true, (300829/1000000)⟩⟩, ⟨.polynomial 60, [233, 229, 27], ⟨areaIndex (2,5,1), true, (351769/1000000)⟩⟩, ⟨.polynomial 61, [50, 8, 202], ⟨areaIndex (2,5,8), true, (95093/250000)⟩⟩, ⟨.polynomial 63, [231, 20, 28], ⟨areaIndex (2,1,7), true, (80977/250000)⟩⟩, ⟨.polynomial 64, [7, 55, 206], ⟨areaIndex (3,4,9), true, (197929/500000)⟩⟩, ⟨.polynomial 65, [223, 25, 205], ⟨areaIndex (3,5,8), true, (3437/10000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,8), true, (3437/10000)⟩, ⟨areaIndex (3,4,9), true, (197929/500000)⟩, ⟨areaIndex (2,1,7), true, (80977/250000)⟩, ⟨areaIndex (2,5,8), true, (95093/250000)⟩, ⟨areaIndex (2,5,1), true, (351769/1000000)⟩, ⟨areaIndex (2,3,9), true, (300829/1000000)⟩, ⟨areaIndex (0,4,9), true, (19107/50000)⟩, ⟨areaIndex (0,3,7), true, (65361/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [221, 219, 28], ⟨areaIndex (3,1,9), true, (66549/200000)⟩⟩, ⟨.polynomial 67, [217, 214, 16], ⟨areaIndex (4,5,1), true, (318049/1000000)⟩⟩, ⟨.polynomial 69, [215, 210, 22], ⟨areaIndex (4,1,9), true, (357617/1000000)⟩⟩, ⟨.polynomial 70, [214, 211, 22], ⟨areaIndex (4,6,9), true, (163047/500000)⟩⟩, ⟨.polynomial 71, [19, 210, 56], ⟨areaIndex (5,1,8), true, (390853/1000000)⟩⟩, ⟨.polynomial 72, [170, 252, 257, 18, 22], ⟨areaIndex (0,5,6), true, (38589/250000)⟩⟩, ⟨.polynomial 3, [250, 245, 11, 45, 190], ⟨areaIndex (2,3,4), true, (110463/1000000)⟩⟩, ⟨.polynomial 73, [174, 237, 246, 30, 17], ⟨areaIndex (2,4,6), true, (158623/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,4,6), true, (158623/1000000)⟩, ⟨areaIndex (2,3,4), true, (110463/1000000)⟩, ⟨areaIndex (0,5,6), true, (38589/250000)⟩, ⟨areaIndex (5,1,8), true, (390853/1000000)⟩, ⟨areaIndex (4,6,9), true, (163047/500000)⟩, ⟨areaIndex (4,1,9), true, (357617/1000000)⟩, ⟨areaIndex (4,5,1), true, (318049/1000000)⟩, ⟨areaIndex (3,1,9), true, (66549/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [72, 223, 56, 6, 204], ⟨areaIndex (4,1,8), true, (169193/1000000)⟩⟩, ⟨.polynomial 9, [236, 217, 10, 222, 186], ⟨areaIndex (3,4,7), true, (33309/250000)⟩⟩, ⟨.polynomial 13, [235, 216, 234, 5, 191], ⟨areaIndex (5,1,7), true, (33107/250000)⟩⟩, ⟨.polynomial 14, [276, 8, 260, 252, 196], ⟨areaIndex (0,4,1), true, (129893/1000000)⟩⟩, ⟨.polynomial 15, [50, 12, 264, 256, 199], ⟨areaIndex (0,3,8), true, (5419/40000)⟩⟩, ⟨.polynomial 16, [49, 10, 262, 252, 207], ⟨areaIndex (2,1,9), true, (68923/500000)⟩⟩, ⟨.polynomial 17, [252, 20, 244, 63, 59, 270, 216], ⟨areaIndex (5,6,9), true, (146423/1000000)⟩⟩, ⟨.polynomial 74, [12, 276, 14, 271, 16, 40, 49], ⟨areaIndex (0,6,9), true, (149773/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,6,9), true, (149773/1000000)⟩, ⟨areaIndex (5,6,9), true, (146423/1000000)⟩, ⟨areaIndex (2,1,9), true, (68923/500000)⟩, ⟨areaIndex (0,3,8), true, (5419/40000)⟩, ⟨areaIndex (0,4,1), true, (129893/1000000)⟩, ⟨areaIndex (5,1,7), true, (33107/250000)⟩, ⟨areaIndex (3,4,7), true, (33309/250000)⟩, ⟨areaIndex (4,1,8), true, (169193/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [272, 19, 263, 62, 64, 254, 217], ⟨areaIndex (4,6,8), true, (149127/1000000)⟩⟩, ⟨.polynomial 21, [17, 31, 269, 44, 4, 255, 216], ⟨areaIndex (2,6,8), true, (156581/1000000)⟩⟩, ⟨.polynomial 23, [232, 29, 63, 8, 257, 242, 209], ⟨areaIndex (3,7,9), true, (175347/1000000)⟩⟩, ⟨.polynomial 24, [73, 10, 225, 260, 22, 232, 197], ⟨areaIndex (2,7,8), true, (166659/1000000)⟩⟩, ⟨.polynomial 26, [13, 5, 21, 258, 25, 96, 209], ⟨areaIndex (3,5,6), true, (79799/500000)⟩⟩, ⟨.polynomial 27, [14, 226, 260, 245, 26, 237, 203], ⟨areaIndex (2,5,7), true, (122501/1000000)⟩⟩, ⟨.polynomial 28, [10, 228, 235, 274, 46, 237, 198], ⟨areaIndex (0,4,7), true, (10317/100000)⟩⟩, ⟨.polynomial 29, [238, 47, 275, 236, 71, 12, 219], ⟨areaIndex (1,7,8), true, (21403/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,7,8), true, (21403/125000)⟩, ⟨areaIndex (0,4,7), true, (10317/100000)⟩, ⟨areaIndex (2,5,7), true, (122501/1000000)⟩, ⟨areaIndex (3,5,6), true, (79799/500000)⟩, ⟨areaIndex (2,7,8), true, (166659/1000000)⟩, ⟨areaIndex (3,7,9), true, (175347/1000000)⟩, ⟨areaIndex (2,6,8), true, (156581/1000000)⟩, ⟨areaIndex (4,6,8), true, (149127/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [24, 8, 276, 243, 11, 9, 223], ⟨areaIndex (6,8,9), true, (77499/500000)⟩⟩, ⟨.polynomial 32, [286, 9, 244], ⟨areaIndex (0,3,9), true, (335773/1000000)⟩⟩, ⟨.polynomial 33, [3, 191, 242], ⟨areaIndex (0,4,5), true, (377731/1000000)⟩⟩, ⟨.polynomial 34, [283, 274, 10], ⟨areaIndex (0,4,8), true, (335127/1000000)⟩⟩, ⟨.polynomial 36, [275, 12, 3], ⟨areaIndex (0,8,9), true, (397771/1000000)⟩⟩, ⟨.polynomial 37, [196, 7, 245], ⟨areaIndex (2,4,5), true, (397059/1000000)⟩⟩, ⟨.polynomial 39, [268, 260, 15], ⟨areaIndex (2,5,9), true, (332423/1000000)⟩⟩, ⟨.polynomial 40, [9, 11, 237], ⟨areaIndex (2,5,8), true, (4777/12500)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,5,8), true, (4777/12500)⟩, ⟨areaIndex (2,5,9), true, (332423/1000000)⟩, ⟨areaIndex (2,4,5), true, (397059/1000000)⟩, ⟨areaIndex (0,8,9), true, (397771/1000000)⟩, ⟨areaIndex (0,4,8), true, (335127/1000000)⟩, ⟨areaIndex (0,4,5), true, (377731/1000000)⟩, ⟨areaIndex (0,3,9), true, (335773/1000000)⟩, ⟨areaIndex (6,8,9), true, (77499/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [22, 256, 248], ⟨areaIndex (3,4,5), true, (79809/250000)⟩⟩, ⟨.polynomial 42, [23, 14, 241], ⟨areaIndex (3,4,9), true, (401583/1000000)⟩⟩, ⟨.polynomial 44, [250, 247, 23], ⟨areaIndex (4,5,1), true, (79607/250000)⟩⟩, ⟨.polynomial 46, [24, 241, 11], ⟨areaIndex (5,1,8), true, (99163/250000)⟩⟩, ⟨.polynomial 47, [8, 238], ⟨areaIndex (2,4,8), true, (3409/31250)⟩⟩, ⟨.polynomial 75, [45, 54], ⟨areaIndex (0,2,8), true, (37473/250000)⟩⟩, ⟨.polynomial 48, [7, 239], ⟨areaIndex (0,5,9), true, (6763/62500)⟩⟩, ⟨.polynomial 76, [47, 49], ⟨areaIndex (0,2,9), true, (74973/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,2,9), true, (74973/500000)⟩, ⟨areaIndex (0,5,9), true, (6763/62500)⟩, ⟨areaIndex (0,2,8), true, (37473/250000)⟩, ⟨areaIndex (2,4,8), true, (3409/31250)⟩, ⟨areaIndex (5,1,8), true, (99163/250000)⟩, ⟨areaIndex (4,5,1), true, (79607/250000)⟩, ⟨areaIndex (3,4,9), true, (401583/1000000)⟩, ⟨areaIndex (3,4,5), true, (79809/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [33], ⟨areaIndex (2,3,1), true, (110463/1000000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (170393/250000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (170191/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [245, 35, 299, 57, 296, 47, 8], ⟨areaIndex (5,1,6), true, (85303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [246, 36, 300, 58, 68, 46, 257], ⟨areaIndex (1,6,7), true, (127337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [247, 37, 301, 59, 294, 31, 42], ⟨areaIndex (1,6,9), true, (74601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [247, 284, 40, 60, 53, 57, 270], ⟨areaIndex (3,6,7), true, (33639/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [239, 22, 31, 294, 315, 291, 52], ⟨areaIndex (2,3,6), true, (115051/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,6), true, (115051/1000000)⟩, ⟨areaIndex (3,6,7), true, (33639/250000)⟩, ⟨areaIndex (1,6,9), true, (74601/500000)⟩, ⟨areaIndex (1,6,7), true, (127337/1000000)⟩, ⟨areaIndex (5,1,6), true, (85303/500000)⟩, ⟨areaIndex (3,5,1), false, (170191/250000)⟩, ⟨areaIndex (3,4,1), false, (170393/250000)⟩, ⟨areaIndex (2,3,1), true, (110463/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [239, 264, 26, 215, 292, 274, 48], ⟨areaIndex (3,7,8), true, (79483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [238, 45, 279, 41, 314, 37, 298], ⟨areaIndex (0,1,6), true, (48457/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [239, 258, 72, 217, 315, 38, 299], ⟨areaIndex (0,1,7), true, (108543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [234, 267, 275, 41, 3, 43, 289], ⟨areaIndex (2,6,7), true, (10721/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [235, 268, 276, 42, 57, 291, 21], ⟨areaIndex (2,7,9), true, (371889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [236, 269, 277, 43, 11, 10], ⟨areaIndex (3,1,7), false, (142729/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [237, 270, 278, 44, 53, 51, 261], ⟨areaIndex (1,7,9), true, (87373/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [238, 271, 279, 45, 274, 51, 40], ⟨areaIndex (6,7,9), true, (8949/62500)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (6,7,9), true, (8949/62500)⟩, ⟨areaIndex (1,7,9), true, (87373/500000)⟩, ⟨areaIndex (3,1,7), false, (142729/250000)⟩, ⟨areaIndex (2,7,9), true, (371889/1000000)⟩, ⟨areaIndex (2,6,7), true, (10721/100000)⟩, ⟨areaIndex (0,1,7), true, (108543/1000000)⟩, ⟨areaIndex (0,1,6), true, (48457/500000)⟩, ⟨areaIndex (3,7,8), true, (79483/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 12, 277, 35, 239, 234], ⟨areaIndex (4,5,6), false, (123853/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [238, 263, 8, 281, 44, 250], ⟨areaIndex (0,7,8), false, (285207/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [239, 264, 9, 282, 32, 19, 29], ⟨areaIndex (0,7,9), true, (192023/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [240, 265, 10, 283, 284, 23], ⟨areaIndex (5,1,7), true, (16671/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [6, 15, 13, 281, 328, 325, 68], ⟨areaIndex (0,2,6), true, (16657/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [239, 1, 274, 277, 317, 55, 11], ⟨areaIndex (0,6,7), true, (51789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 179, 273, 278, 25, 30, 44], ⟨areaIndex (2,7,8), true, (33853/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [240, 8, 271, 276, 56, 22, 68], ⟨areaIndex (2,3,7), true, (35329/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,7), true, (35329/250000)⟩, ⟨areaIndex (2,7,8), true, (33853/200000)⟩, ⟨areaIndex (0,6,7), true, (51789/500000)⟩, ⟨areaIndex (0,2,6), true, (16657/125000)⟩, ⟨areaIndex (5,1,7), true, (16671/125000)⟩, ⟨areaIndex (0,7,9), true, (192023/1000000)⟩, ⟨areaIndex (0,7,8), false, (285207/500000)⟩, ⟨areaIndex (4,5,6), false, (123853/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [241, 9, 272, 277, 253, 50], ⟨areaIndex (2,7,9), false, (285017/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [242, 10, 273, 278, 292, 31], ⟨areaIndex (3,4,7), true, (33541/250000)⟩⟩, ⟨.polynomial 54, [5, 4, 14], ⟨areaIndex (0,2,7), true, (86011/250000)⟩⟩, ⟨.polynomial 56, [328, 5, 20], ⟨areaIndex (0,3,7), true, (165567/500000)⟩⟩, ⟨.polynomial 58, [45, 9, 276], ⟨areaIndex (0,4,9), true, (388193/1000000)⟩⟩, ⟨.polynomial 59, [21, 299, 288], ⟨areaIndex (2,3,9), true, (301051/1000000)⟩⟩, ⟨.polynomial 60, [308, 304, 26], ⟨areaIndex (2,5,1), true, (178303/500000)⟩⟩, ⟨.polynomial 61, [49, 8, 277], ⟨areaIndex (2,5,8), true, (192383/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,8), true, (192383/500000)⟩, ⟨areaIndex (2,5,1), true, (178303/500000)⟩, ⟨areaIndex (2,3,9), true, (301051/1000000)⟩, ⟨areaIndex (0,4,9), true, (388193/1000000)⟩, ⟨areaIndex (0,3,7), true, (165567/500000)⟩, ⟨areaIndex (0,2,7), true, (86011/250000)⟩, ⟨areaIndex (3,4,7), true, (33541/250000)⟩, ⟨areaIndex (2,7,9), false, (285017/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [306, 20, 27], ⟨areaIndex (2,1,7), true, (327547/1000000)⟩⟩, ⟨.polynomial 64, [7, 54, 281], ⟨areaIndex (3,4,9), true, (402511/1000000)⟩⟩, ⟨.polynomial 65, [298, 25, 280], ⟨areaIndex (3,5,8), true, (172483/500000)⟩⟩, ⟨.polynomial 66, [296, 294, 29], ⟨areaIndex (3,1,9), true, (167601/500000)⟩⟩, ⟨.polynomial 69, [289, 284, 21], ⟨areaIndex (4,1,9), true, (180373/500000)⟩⟩, ⟨.polynomial 70, [288, 285, 21], ⟨areaIndex (4,6,9), true, (10287/31250)⟩⟩, ⟨.polynomial 71, [18, 284, 54], ⟨areaIndex (5,1,8), true, (49699/125000)⟩⟩, ⟨.polynomial 72, [244, 326, 331, 17, 21], ⟨areaIndex (0,5,6), true, (7781/50000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,6), true, (7781/50000)⟩, ⟨areaIndex (5,1,8), true, (49699/125000)⟩, ⟨areaIndex (4,6,9), true, (10287/31250)⟩, ⟨areaIndex (4,1,9), true, (180373/500000)⟩, ⟨areaIndex (3,1,9), true, (167601/500000)⟩, ⟨areaIndex (3,5,8), true, (172483/500000)⟩, ⟨areaIndex (3,4,9), true, (402511/1000000)⟩, ⟨areaIndex (2,1,7), true, (327547/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 3, [324, 319, 10, 43, 264], ⟨areaIndex (2,3,4), true, (22221/200000)⟩⟩, ⟨.polynomial 73, [248, 311, 320, 29, 16], ⟨areaIndex (2,4,6), true, (32029/200000)⟩⟩, ⟨.polynomial 9, [309, 290, 8, 295, 259], ⟨areaIndex (3,4,7), true, (67157/500000)⟩⟩, ⟨.polynomial 13, [308, 289, 307, 4, 264], ⟨areaIndex (5,1,7), true, (1669/12500)⟩⟩, ⟨.polynomial 14, [349, 7, 333, 325, 269], ⟨areaIndex (0,4,1), true, (32603/250000)⟩⟩, ⟨.polynomial 15, [47, 10, 337, 329, 272], ⟨areaIndex (0,3,8), true, (138539/1000000)⟩⟩, ⟨.polynomial 16, [46, 9, 335, 325, 280], ⟨areaIndex (2,1,9), true, (141381/1000000)⟩⟩, ⟨.polynomial 17, [325, 18, 317, 60, 56, 343, 289], ⟨areaIndex (5,6,9), true, (74019/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (5,6,9), true, (74019/500000)⟩, ⟨areaIndex (2,1,9), true, (141381/1000000)⟩, ⟨areaIndex (0,3,8), true, (138539/1000000)⟩, ⟨areaIndex (0,4,1), true, (32603/250000)⟩, ⟨areaIndex (5,1,7), true, (1669/12500)⟩, ⟨areaIndex (3,4,7), true, (67157/500000)⟩, ⟨areaIndex (2,4,6), true, (32029/200000)⟩, ⟨areaIndex (2,3,4), true, (22221/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 74, [11, 349, 12, 344, 14, 38, 46], ⟨areaIndex (0,6,9), true, (30439/200000)⟩⟩, ⟨.polynomial 20, [345, 17, 336, 59, 61, 327, 290], ⟨areaIndex (4,6,8), true, (30109/200000)⟩⟩, ⟨.polynomial 21, [15, 29, 342, 42, 4, 328, 289], ⟨areaIndex (2,6,8), true, (79121/500000)⟩⟩, ⟨.polynomial 23, [305, 27, 60, 8, 330, 315, 282], ⟨areaIndex (3,7,9), true, (88647/500000)⟩⟩, ⟨.polynomial 26, [11, 4, 18, 330, 22, 168, 281], ⟨areaIndex (3,5,6), true, (160689/1000000)⟩⟩, ⟨.polynomial 27, [12, 298, 332, 317, 23, 309, 275], ⟨areaIndex (2,5,7), true, (122597/1000000)⟩⟩, ⟨.polynomial 28, [9, 300, 307, 346, 43, 309, 270], ⟨areaIndex (0,4,7), true, (103401/1000000)⟩⟩, ⟨.polynomial 29, [310, 44, 347, 308, 67, 11, 291], ⟨areaIndex (1,7,8), true, (86509/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,7,8), true, (86509/500000)⟩, ⟨areaIndex (0,4,7), true, (103401/1000000)⟩, ⟨areaIndex (2,5,7), true, (122597/1000000)⟩, ⟨areaIndex (3,5,6), true, (160689/1000000)⟩, ⟨areaIndex (3,7,9), true, (88647/500000)⟩, ⟨areaIndex (2,6,8), true, (79121/500000)⟩, ⟨areaIndex (4,6,8), true, (30109/200000)⟩, ⟨areaIndex (0,6,9), true, (30439/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 30, [21, 7, 348, 315, 10, 8, 295], ⟨areaIndex (6,8,9), true, (31387/200000)⟩⟩, ⟨.polynomial 32, [358, 8, 316], ⟨areaIndex (0,3,9), true, (67639/200000)⟩⟩, ⟨.polynomial 33, [3, 263, 314], ⟨areaIndex (0,4,5), true, (188981/500000)⟩⟩, ⟨.polynomial 34, [355, 346, 9], ⟨areaIndex (0,4,8), true, (67309/200000)⟩⟩, ⟨.polynomial 36, [347, 11, 3], ⟨areaIndex (0,8,9), true, (40213/100000)⟩⟩, ⟨.polynomial 37, [268, 7, 317], ⟨areaIndex (2,4,5), true, (79431/200000)⟩⟩, ⟨.polynomial 39, [340, 332, 14], ⟨areaIndex (2,5,9), true, (167019/500000)⟩⟩, ⟨.polynomial 40, [9, 40, 309], ⟨areaIndex (2,5,8), true, (192431/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,5,8), true, (192431/500000)⟩, ⟨areaIndex (2,5,9), true, (167019/500000)⟩, ⟨areaIndex (2,4,5), true, (79431/200000)⟩, ⟨areaIndex (0,8,9), true, (40213/100000)⟩, ⟨areaIndex (0,4,8), true, (67309/200000)⟩, ⟨areaIndex (0,4,5), true, (188981/500000)⟩, ⟨areaIndex (0,3,9), true, (67639/200000)⟩, ⟨areaIndex (6,8,9), true, (31387/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [21, 328, 320], ⟨areaIndex (3,4,5), true, (160157/500000)⟩⟩, ⟨.polynomial 42, [22, 13, 313], ⟨areaIndex (3,4,9), true, (6322/15625)⟩⟩, ⟨.polynomial 44, [322, 319, 22], ⟨areaIndex (4,5,1), true, (1997/6250)⟩⟩, ⟨.polynomial 46, [23, 313, 11], ⟨areaIndex (5,1,8), true, (199769/500000)⟩⟩, ⟨.polynomial 47, [8, 310], ⟨areaIndex (2,4,8), true, (109549/1000000)⟩⟩, ⟨.polynomial 75, [42, 51], ⟨areaIndex (0,2,8), true, (9513/62500)⟩⟩, ⟨.polynomial 48, [7, 311], ⟨areaIndex (0,5,9), true, (108733/1000000)⟩⟩, ⟨.polynomial 76, [44, 46], ⟨areaIndex (0,2,9), true, (9521/62500)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,2,9), true, (9521/62500)⟩, ⟨areaIndex (0,5,9), true, (108733/1000000)⟩, ⟨areaIndex (0,2,8), true, (9513/62500)⟩, ⟨areaIndex (2,4,8), true, (109549/1000000)⟩, ⟨areaIndex (5,1,8), true, (199769/500000)⟩, ⟨areaIndex (4,5,1), true, (1997/6250)⟩, ⟨areaIndex (3,4,9), true, (6322/15625)⟩, ⟨areaIndex (3,4,5), true, (160157/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [31], ⟨areaIndex (2,3,1), true, (22221/200000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (4253/6250)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (339843/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [317, 33, 371, 54, 368, 44, 8], ⟨areaIndex (5,1,6), true, (43069/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [318, 34, 372, 55, 65, 43, 329], ⟨areaIndex (1,6,7), true, (6411/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [319, 35, 373, 56, 366, 30, 40], ⟨areaIndex (1,6,9), true, (151229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [319, 356, 38, 57, 50, 54, 342], ⟨areaIndex (3,6,7), true, (135993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [311, 22, 30, 366, 387, 363, 49], ⟨areaIndex (2,3,6), true, (4603/40000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,6), true, (4603/40000)⟩, ⟨areaIndex (3,6,7), true, (135993/1000000)⟩, ⟨areaIndex (1,6,9), true, (151229/1000000)⟩, ⟨areaIndex (1,6,7), true, (6411/50000)⟩, ⟨areaIndex (5,1,6), true, (43069/250000)⟩, ⟨areaIndex (3,5,1), false, (339843/500000)⟩, ⟨areaIndex (3,4,1), false, (4253/6250)⟩, ⟨areaIndex (2,3,1), true, (22221/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [311, 336, 26, 287, 364, 346, 45], ⟨areaIndex (3,7,8), true, (159299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [310, 43, 351, 39, 386, 36, 370], ⟨areaIndex (0,1,6), true, (96969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [311, 330, 69, 289, 387, 37, 371], ⟨areaIndex (0,1,7), true, (108873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [306, 339, 347, 40, 3, 41, 361], ⟨areaIndex (2,6,7), true, (5373/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [307, 340, 348, 41, 54, 363, 21], ⟨areaIndex (2,7,9), true, (372461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [308, 341, 349, 42, 11, 10], ⟨areaIndex (3,1,7), false, (570003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [309, 342, 350, 43, 50, 49, 333], ⟨areaIndex (1,7,9), true, (175651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [310, 343, 351, 44, 346, 49, 39], ⟨areaIndex (6,7,9), true, (144163/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (6,7,9), true, (144163/1000000)⟩, ⟨areaIndex (1,7,9), true, (175651/1000000)⟩, ⟨areaIndex (3,1,7), false, (570003/1000000)⟩, ⟨areaIndex (2,7,9), true, (372461/1000000)⟩, ⟨areaIndex (2,6,7), true, (5373/50000)⟩, ⟨areaIndex (0,1,7), true, (108873/1000000)⟩, ⟨areaIndex (0,1,6), true, (96969/1000000)⟩, ⟨areaIndex (3,7,8), true, (159299/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 12, 349, 35, 311, 306], ⟨areaIndex (4,5,6), false, (61911/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [14, 13, 350, 36, 15, 22], ⟨areaIndex (4,1,6), false, (47847/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [311, 336, 9, 354, 44, 323], ⟨areaIndex (0,7,8), false, (284959/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [312, 337, 10, 355, 33, 20, 30], ⟨areaIndex (0,7,9), true, (193477/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [313, 338, 11, 356, 357, 24], ⟨areaIndex (5,1,7), true, (26767/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 16, 14, 354, 401, 398, 66], ⟨areaIndex (0,2,6), true, (133959/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [312, 1, 347, 350, 390, 54, 12], ⟨areaIndex (0,6,7), true, (6487/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 252, 346, 351, 26, 31, 44], ⟨areaIndex (2,7,8), true, (170387/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,7,8), true, (170387/1000000)⟩, ⟨areaIndex (0,6,7), true, (6487/62500)⟩, ⟨areaIndex (0,2,6), true, (133959/1000000)⟩, ⟨areaIndex (5,1,7), true, (26767/200000)⟩, ⟨areaIndex (0,7,9), true, (193477/1000000)⟩, ⟨areaIndex (0,7,8), false, (284959/500000)⟩, ⟨areaIndex (4,1,6), false, (47847/125000)⟩, ⟨areaIndex (4,5,6), false, (61911/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [313, 9, 344, 349, 55, 23, 66], ⟨areaIndex (2,3,7), true, (14189/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [314, 10, 345, 350, 326, 50], ⟨areaIndex (2,7,9), false, (569461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [315, 11, 346, 351, 365, 32], ⟨areaIndex (3,4,7), true, (67327/500000)⟩⟩, ⟨.polynomial 54, [5, 4, 15], ⟨areaIndex (0,2,7), true, (345211/1000000)⟩⟩, ⟨.polynomial 56, [401, 5, 21], ⟨areaIndex (0,3,7), true, (66557/200000)⟩⟩, ⟨.polynomial 58, [46, 9, 349], ⟨areaIndex (0,4,9), true, (194939/500000)⟩⟩, ⟨.polynomial 59, [22, 372, 361], ⟨areaIndex (2,3,9), true, (12043/40000)⟩⟩, ⟨.polynomial 60, [381, 377, 27], ⟨areaIndex (2,5,1), true, (89569/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,5,1), true, (89569/250000)⟩, ⟨areaIndex (2,3,9), true, (12043/40000)⟩, ⟨areaIndex (0,4,9), true, (194939/500000)⟩, ⟨areaIndex (0,3,7), true, (66557/200000)⟩, ⟨areaIndex (0,2,7), true, (345211/1000000)⟩, ⟨areaIndex (3,4,7), true, (67327/500000)⟩, ⟨areaIndex (2,7,9), false, (569461/1000000)⟩, ⟨areaIndex (2,3,7), true, (14189/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [50, 8, 350], ⟨areaIndex (2,5,8), true, (6031/15625)⟩⟩, ⟨.polynomial 63, [379, 21, 28], ⟨areaIndex (2,1,7), true, (8217/25000)⟩⟩, ⟨.polynomial 64, [7, 54, 354], ⟨areaIndex (3,4,9), true, (101237/250000)⟩⟩, ⟨.polynomial 65, [371, 26, 353], ⟨areaIndex (3,5,8), true, (345299/1000000)⟩⟩, ⟨.polynomial 66, [369, 367, 30], ⟨areaIndex (3,1,9), true, (337229/1000000)⟩⟩, ⟨.polynomial 69, [362, 357, 22], ⟨areaIndex (4,1,9), true, (361651/1000000)⟩⟩, ⟨.polynomial 70, [361, 358, 22], ⟨areaIndex (4,6,9), true, (330163/1000000)⟩⟩, ⟨.polynomial 71, [18, 357, 55], ⟨areaIndex (5,1,8), true, (399853/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,1,8), true, (399853/1000000)⟩, ⟨areaIndex (4,6,9), true, (330163/1000000)⟩, ⟨areaIndex (4,1,9), true, (361651/1000000)⟩, ⟨areaIndex (3,1,9), true, (337229/1000000)⟩, ⟨areaIndex (3,5,8), true, (345299/1000000)⟩, ⟨areaIndex (3,4,9), true, (101237/250000)⟩, ⟨areaIndex (2,1,7), true, (8217/25000)⟩, ⟨areaIndex (2,5,8), true, (6031/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [317, 399, 404, 17, 21], ⟨areaIndex (0,5,6), true, (9751/62500)⟩⟩, ⟨.polynomial 3, [397, 392, 10, 44, 337], ⟨areaIndex (2,3,4), true, (55633/500000)⟩⟩, ⟨.polynomial 73, [321, 384, 393, 30, 16], ⟨areaIndex (2,4,6), true, (160611/1000000)⟩⟩, ⟨.polynomial 9, [382, 363, 8, 368, 332], ⟨areaIndex (3,4,7), true, (134709/1000000)⟩⟩, ⟨.polynomial 13, [381, 362, 380, 4, 337], ⟨areaIndex (5,1,7), true, (66943/500000)⟩⟩, ⟨.polynomial 14, [422, 7, 406, 398, 342], ⟨areaIndex (0,4,1), true, (65281/500000)⟩⟩, ⟨.polynomial 15, [48, 10, 410, 402, 345], ⟨areaIndex (0,3,8), true, (139551/1000000)⟩⟩, ⟨.polynomial 16, [47, 9, 408, 398, 353], ⟨areaIndex (2,1,9), true, (142573/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,1,9), true, (142573/1000000)⟩, ⟨areaIndex (0,3,8), true, (139551/1000000)⟩, ⟨areaIndex (0,4,1), true, (65281/500000)⟩, ⟨areaIndex (5,1,7), true, (66943/500000)⟩, ⟨areaIndex (3,4,7), true, (134709/1000000)⟩, ⟨areaIndex (2,4,6), true, (160611/1000000)⟩, ⟨areaIndex (2,3,4), true, (55633/500000)⟩, ⟨areaIndex (0,5,6), true, (9751/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 17, [398, 18, 390, 61, 57, 416, 362], ⟨areaIndex (5,6,9), true, (148513/1000000)⟩⟩, ⟨.polynomial 74, [11, 422, 12, 417, 14, 39, 47], ⟨areaIndex (0,6,9), true, (7661/50000)⟩⟩, ⟨.polynomial 20, [418, 17, 409, 60, 62, 400, 363], ⟨areaIndex (4,6,8), true, (150913/1000000)⟩⟩, ⟨.polynomial 77, [15, 428, 415, 50, 4, 19, 362], ⟨areaIndex (2,1,8), true, (45413/250000)⟩⟩, ⟨.polynomial 21, [16, 30, 416, 44, 5, 402, 363], ⟨areaIndex (2,6,8), true, (19837/125000)⟩⟩, ⟨.polynomial 23, [379, 28, 62, 9, 404, 389, 356], ⟨areaIndex (3,7,9), true, (177877/1000000)⟩⟩, ⟨.polynomial 78, [431, 15, 6, 422, 415, 11, 36], ⟨areaIndex (0,2,9), true, (153879/1000000)⟩⟩, ⟨.polynomial 26, [13, 6, 20, 405, 24, 243, 356], ⟨areaIndex (3,5,6), true, (161043/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,6), true, (161043/1000000)⟩, ⟨areaIndex (0,2,9), true, (153879/1000000)⟩, ⟨areaIndex (3,7,9), true, (177877/1000000)⟩, ⟨areaIndex (2,6,8), true, (19837/125000)⟩, ⟨areaIndex (2,1,8), true, (45413/250000)⟩, ⟨areaIndex (4,6,8), true, (150913/1000000)⟩, ⟨areaIndex (0,6,9), true, (7661/50000)⟩, ⟨areaIndex (5,6,9), true, (148513/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 27, [14, 373, 407, 392, 25, 384, 350], ⟨areaIndex (2,5,7), true, (122617/1000000)⟩⟩, ⟨.polynomial 28, [11, 375, 382, 421, 46, 384, 345], ⟨areaIndex (0,4,7), true, (51727/500000)⟩⟩, ⟨.polynomial 29, [385, 47, 422, 383, 70, 13, 366], ⟨areaIndex (1,7,8), true, (34703/200000)⟩⟩, ⟨.polynomial 30, [23, 9, 423, 390, 12, 10, 370], ⟨areaIndex (6,8,9), true, (157643/1000000)⟩⟩, ⟨.polynomial 32, [433, 10, 391], ⟨areaIndex (0,3,9), true, (16961/50000)⟩⟩, ⟨.polynomial 33, [3, 338, 389], ⟨areaIndex (0,4,5), true, (75603/200000)⟩⟩, ⟨.polynomial 34, [430, 421, 11], ⟨areaIndex (0,4,8), true, (336913/1000000)⟩⟩, ⟨.polynomial 36, [422, 13, 3], ⟨areaIndex (0,8,9), true, (403863/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,8,9), true, (403863/1000000)⟩, ⟨areaIndex (0,4,8), true, (336913/1000000)⟩, ⟨areaIndex (0,4,5), true, (75603/200000)⟩, ⟨areaIndex (0,3,9), true, (16961/50000)⟩, ⟨areaIndex (6,8,9), true, (157643/1000000)⟩, ⟨areaIndex (1,7,8), true, (34703/200000)⟩, ⟨areaIndex (0,4,7), true, (51727/500000)⟩, ⟨areaIndex (2,5,7), true, (122617/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [343, 7, 392], ⟨areaIndex (2,4,5), true, (15887/40000)⟩⟩, ⟨.polynomial 39, [415, 407, 16], ⟨areaIndex (2,5,9), true, (334513/1000000)⟩⟩, ⟨.polynomial 40, [9, 42, 384], ⟨areaIndex (2,5,8), true, (96501/250000)⟩⟩, ⟨.polynomial 41, [23, 403, 395], ⟨areaIndex (3,4,5), true, (320709/1000000)⟩⟩, ⟨.polynomial 42, [24, 14, 388], ⟨areaIndex (3,4,9), true, (202793/500000)⟩⟩, ⟨.polynomial 79, [13, 402, 65], ⟨areaIndex (3,5,1), true, (426319/1000000)⟩⟩, ⟨.polynomial 44, [398, 395, 25], ⟨areaIndex (4,5,1), true, (159943/500000)⟩⟩, ⟨.polynomial 46, [26, 389, 12], ⟨areaIndex (5,1,8), true, (400401/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (5,1,8), true, (400401/1000000)⟩, ⟨areaIndex (4,5,1), true, (159943/500000)⟩, ⟨areaIndex (3,5,1), true, (426319/1000000)⟩, ⟨areaIndex (3,4,9), true, (202793/500000)⟩, ⟨areaIndex (3,4,5), true, (320709/1000000)⟩, ⟨areaIndex (2,5,8), true, (96501/250000)⟩, ⟨areaIndex (2,5,9), true, (334513/1000000)⟩, ⟨areaIndex (2,4,5), true, (15887/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [9, 386], ⟨areaIndex (2,4,8), true, (109669/1000000)⟩⟩, ⟨.polynomial 75, [45, 54], ⟨areaIndex (0,2,8), true, (38223/250000)⟩⟩, ⟨.polynomial 48, [8, 387], ⟨areaIndex (0,5,9), true, (13611/125000)⟩⟩, ⟨.polynomial 49, [33], ⟨areaIndex (2,3,1), true, (55633/500000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (340057/500000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (679291/1000000)⟩⟩, ⟨.polynomial 51, [8], ⟨areaIndex (3,4,5), false, (573681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [393, 36, 447, 57, 444, 47, 8], ⟨areaIndex (5,1,6), true, (172803/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,1,6), true, (172803/1000000)⟩, ⟨areaIndex (3,4,5), false, (573681/1000000)⟩, ⟨areaIndex (3,5,1), false, (679291/1000000)⟩, ⟨areaIndex (3,4,1), false, (340057/500000)⟩, ⟨areaIndex (2,3,1), true, (55633/500000)⟩, ⟨areaIndex (0,5,9), true, (13611/125000)⟩, ⟨areaIndex (0,2,8), true, (38223/250000)⟩, ⟨areaIndex (2,4,8), true, (109669/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [394, 37, 448, 58, 69, 46, 405], ⟨areaIndex (1,6,7), true, (6423/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [395, 38, 449, 59, 442, 33, 43], ⟨areaIndex (1,6,9), true, (75919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [395, 432, 41, 60, 53, 57, 418], ⟨areaIndex (3,6,7), true, (136373/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [387, 23, 33, 442, 463, 439, 52], ⟨areaIndex (2,3,6), true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [387, 412, 27, 363, 440, 422, 48], ⟨areaIndex (3,7,8), true, (79693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [386, 46, 427, 42, 462, 39, 446], ⟨areaIndex (0,1,6), true, (19397/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [387, 406, 73, 365, 463, 40, 447], ⟨areaIndex (0,1,7), true, (108961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 415, 423, 43, 3, 44, 437], ⟨areaIndex (2,6,7), true, (107539/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,6,7), true, (107539/1000000)⟩, ⟨areaIndex (0,1,7), true, (108961/1000000)⟩, ⟨areaIndex (0,1,6), true, (19397/200000)⟩, ⟨areaIndex (3,7,8), true, (79693/500000)⟩, ⟨areaIndex (2,3,6), true, (115077/1000000)⟩, ⟨areaIndex (3,6,7), true, (136373/1000000)⟩, ⟨areaIndex (1,6,9), true, (75919/500000)⟩, ⟨areaIndex (1,6,7), true, (6423/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [9, 416, 424, 44, 57, 439, 22], ⟨areaIndex (2,7,9), true, (23289/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 417, 425, 45, 12, 11], ⟨areaIndex (3,1,7), false, (569667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 418, 426, 46, 53, 52, 409], ⟨areaIndex (1,7,9), true, (176143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 419, 427, 47, 422, 52, 42], ⟨areaIndex (6,7,9), true, (72241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 12, 425, 36, 13, 382], ⟨areaIndex (4,5,6), false, (495213/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 13, 426, 37, 16, 22], ⟨areaIndex (4,1,6), false, (381969/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [387, 412, 9, 430, 47, 399], ⟨areaIndex (0,7,8), false, (284877/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [388, 413, 10, 431, 34, 20, 31], ⟨areaIndex (0,7,9), true, (194029/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,7,9), true, (194029/1000000)⟩, ⟨areaIndex (0,7,8), false, (284877/500000)⟩, ⟨areaIndex (4,1,6), false, (381969/1000000)⟩, ⟨areaIndex (4,5,6), false, (495213/1000000)⟩, ⟨areaIndex (6,7,9), true, (72241/500000)⟩, ⟨areaIndex (1,7,9), true, (176143/1000000)⟩, ⟨areaIndex (3,1,7), false, (569667/1000000)⟩, ⟨areaIndex (2,7,9), true, (23289/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [389, 414, 11, 432, 26, 24], ⟨areaIndex (5,1,7), true, (66997/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 16, 14, 430, 477, 474, 69], ⟨areaIndex (0,2,6), true, (67087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [388, 1, 423, 426, 466, 57, 12], ⟨areaIndex (0,6,7), true, (103859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 328, 422, 427, 26, 32, 46], ⟨areaIndex (2,7,8), true, (170771/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [389, 9, 420, 425, 58, 24, 69], ⟨areaIndex (2,3,7), true, (142029/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [390, 10, 421, 426, 402, 53], ⟨areaIndex (2,7,9), false, (569267/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [391, 11, 422, 427, 441, 33], ⟨areaIndex (3,4,7), true, (134813/1000000)⟩⟩, ⟨.polynomial 54, [5, 4, 15], ⟨areaIndex (0,2,7), true, (86393/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,2,7), true, (86393/250000)⟩, ⟨areaIndex (3,4,7), true, (134813/1000000)⟩, ⟨areaIndex (2,7,9), false, (569267/1000000)⟩, ⟨areaIndex (2,3,7), true, (142029/1000000)⟩, ⟨areaIndex (2,7,8), true, (170771/1000000)⟩, ⟨areaIndex (0,6,7), true, (103859/1000000)⟩, ⟨areaIndex (0,2,6), true, (67087/500000)⟩, ⟨areaIndex (5,1,7), true, (66997/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 56, [477, 5, 21], ⟨areaIndex (0,3,7), true, (20827/62500)⟩⟩, ⟨.polynomial 58, [47, 9, 425], ⟨areaIndex (0,4,9), true, (390483/1000000)⟩⟩, ⟨.polynomial 59, [22, 448, 437], ⟨areaIndex (2,3,9), true, (301077/1000000)⟩⟩, ⟨.polynomial 60, [457, 453, 27], ⟨areaIndex (2,5,1), true, (358803/1000000)⟩⟩, ⟨.polynomial 61, [51, 8, 426], ⟨areaIndex (2,5,8), true, (96597/250000)⟩⟩, ⟨.polynomial 63, [455, 21, 28], ⟨areaIndex (2,1,7), true, (328999/1000000)⟩⟩, ⟨.polynomial 64, [7, 56, 430], ⟨areaIndex (3,4,9), true, (40569/100000)⟩⟩, ⟨.polynomial 80, [55, 444, 31], ⟨areaIndex (3,5,1), true, (213423/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,5,1), true, (213423/500000)⟩, ⟨areaIndex (3,4,9), true, (40569/100000)⟩, ⟨areaIndex (2,1,7), true, (328999/1000000)⟩, ⟨areaIndex (2,5,8), true, (96597/250000)⟩, ⟨areaIndex (2,5,1), true, (358803/1000000)⟩, ⟨areaIndex (2,3,9), true, (301077/1000000)⟩, ⟨areaIndex (0,4,9), true, (390483/1000000)⟩, ⟨areaIndex (0,3,7), true, (20827/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 65, [448, 27, 430], ⟨areaIndex (3,5,8), true, (172693/500000)⟩⟩, ⟨.polynomial 66, [446, 444, 31], ⟨areaIndex (3,1,9), true, (168919/500000)⟩⟩, ⟨.polynomial 69, [439, 434, 23], ⟨areaIndex (4,1,9), true, (362143/1000000)⟩⟩, ⟨.polynomial 70, [438, 435, 23], ⟨areaIndex (4,6,9), true, (165241/500000)⟩⟩, ⟨.polynomial 71, [19, 434, 57], ⟨areaIndex (5,1,8), true, (400509/1000000)⟩⟩, ⟨.polynomial 72, [394, 476, 481, 18, 22], ⟨areaIndex (0,5,6), true, (156143/1000000)⟩⟩, ⟨.polynomial 3, [474, 469, 11, 45, 414], ⟨areaIndex (2,3,4), true, (27827/250000)⟩⟩, ⟨.polynomial 73, [398, 461, 470, 31, 17], ⟨areaIndex (2,4,6), true, (80381/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,4,6), true, (80381/500000)⟩, ⟨areaIndex (2,3,4), true, (27827/250000)⟩, ⟨areaIndex (0,5,6), true, (156143/1000000)⟩, ⟨areaIndex (5,1,8), true, (400509/1000000)⟩, ⟨areaIndex (4,6,9), true, (165241/500000)⟩, ⟨areaIndex (4,1,9), true, (362143/1000000)⟩, ⟨areaIndex (3,1,9), true, (168919/500000)⟩, ⟨areaIndex (3,5,8), true, (172693/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 9, [459, 440, 9, 445, 409], ⟨areaIndex (3,4,7), true, (13483/100000)⟩⟩, ⟨.polynomial 13, [9, 439, 457, 4, 414], ⟨areaIndex (5,1,7), true, (8381/62500)⟩⟩, ⟨.polynomial 14, [499, 7, 483, 475, 419], ⟨areaIndex (0,4,1), true, (130643/1000000)⟩⟩, ⟨.polynomial 15, [49, 10, 487, 479, 422], ⟨areaIndex (0,3,8), true, (139849/1000000)⟩⟩, ⟨.polynomial 81, [480, 7, 72, 11, 423], ⟨areaIndex (3,1,8), true, (119159/1000000)⟩⟩, ⟨.polynomial 16, [70, 10, 486, 476, 431], ⟨areaIndex (2,1,9), true, (4479/31250)⟩⟩, ⟨.polynomial 17, [476, 20, 468, 64, 60, 494, 440], ⟨areaIndex (5,6,9), true, (74333/500000)⟩⟩, ⟨.polynomial 74, [12, 500, 13, 495, 16, 41, 50], ⟨areaIndex (0,6,9), true, (4799/31250)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,6,9), true, (4799/31250)⟩, ⟨areaIndex (5,6,9), true, (74333/500000)⟩, ⟨areaIndex (2,1,9), true, (4479/31250)⟩, ⟨areaIndex (3,1,8), true, (119159/1000000)⟩, ⟨areaIndex (0,3,8), true, (139849/1000000)⟩, ⟨areaIndex (0,4,1), true, (130643/1000000)⟩, ⟨areaIndex (5,1,7), true, (8381/62500)⟩, ⟨areaIndex (3,4,7), true, (13483/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 20, [496, 19, 487, 63, 65, 478, 441], ⟨areaIndex (4,6,8), true, (7551/50000)⟩⟩, ⟨.polynomial 77, [16, 506, 493, 53, 5, 21, 440], ⟨areaIndex (2,1,8), true, (36399/200000)⟩⟩, ⟨.polynomial 21, [17, 32, 494, 46, 6, 480, 441], ⟨areaIndex (2,6,8), true, (158827/1000000)⟩⟩, ⟨.polynomial 23, [457, 30, 65, 10, 482, 467, 434], ⟨areaIndex (3,7,9), true, (178047/1000000)⟩⟩, ⟨.polynomial 78, [509, 16, 6, 500, 493, 12, 38], ⟨areaIndex (0,2,9), true, (77251/500000)⟩⟩, ⟨.polynomial 26, [14, 6, 22, 483, 26, 321, 434], ⟨areaIndex (3,5,6), true, (161149/1000000)⟩⟩, ⟨.polynomial 27, [15, 451, 485, 470, 27, 462, 428], ⟨areaIndex (2,5,7), true, (61311/500000)⟩⟩, ⟨.polynomial 28, [12, 453, 460, 499, 48, 462, 423], ⟨areaIndex (0,4,7), true, (6467/62500)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,4,7), true, (6467/62500)⟩, ⟨areaIndex (2,5,7), true, (61311/500000)⟩, ⟨areaIndex (3,5,6), true, (161149/1000000)⟩, ⟨areaIndex (0,2,9), true, (77251/500000)⟩, ⟨areaIndex (3,7,9), true, (178047/1000000)⟩, ⟨areaIndex (2,6,8), true, (158827/1000000)⟩, ⟨areaIndex (2,1,8), true, (36399/200000)⟩, ⟨areaIndex (4,6,8), true, (7551/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [463, 49, 500, 461, 73, 14, 444], ⟨areaIndex (1,7,8), true, (173701/1000000)⟩⟩, ⟨.polynomial 82, [20, 468, 12, 10, 24, 55, 59], ⟨areaIndex (6,8,9), true, (158113/1000000)⟩⟩, ⟨.polynomial 32, [511, 10, 469], ⟨areaIndex (0,3,9), true, (21223/62500)⟩⟩, ⟨.polynomial 33, [3, 416, 467], ⟨areaIndex (0,4,5), true, (378033/1000000)⟩⟩, ⟨.polynomial 34, [508, 499, 11], ⟨areaIndex (0,4,8), true, (16851/50000)⟩⟩, ⟨.polynomial 36, [500, 13, 3], ⟨areaIndex (0,8,9), true, (404681/1000000)⟩⟩, ⟨.polynomial 37, [421, 7, 470], ⟨areaIndex (2,4,5), true, (19859/50000)⟩⟩, ⟨.polynomial 39, [493, 485, 16], ⟨areaIndex (2,5,9), true, (167333/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,5,9), true, (167333/500000)⟩, ⟨areaIndex (2,4,5), true, (19859/50000)⟩, ⟨areaIndex (0,8,9), true, (404681/1000000)⟩, ⟨areaIndex (0,4,8), true, (16851/50000)⟩, ⟨areaIndex (0,4,5), true, (378033/1000000)⟩, ⟨areaIndex (0,3,9), true, (21223/62500)⟩, ⟨areaIndex (6,8,9), true, (158113/1000000)⟩, ⟨areaIndex (1,7,8), true, (173701/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 40, [9, 44, 462], ⟨areaIndex (2,5,8), true, (386393/1000000)⟩⟩, ⟨.polynomial 41, [24, 481, 473], ⟨areaIndex (3,4,5), true, (32083/100000)⟩⟩, ⟨.polynomial 42, [25, 14, 466], ⟨areaIndex (3,4,9), true, (405877/1000000)⟩⟩, ⟨.polynomial 79, [13, 480, 67], ⟨areaIndex (3,5,1), true, (53369/125000)⟩⟩, ⟨.polynomial 44, [476, 473, 26], ⟨areaIndex (4,5,1), true, (10003/31250)⟩⟩, ⟨.polynomial 46, [27, 467, 12], ⟨areaIndex (5,1,8), true, (400797/1000000)⟩⟩, ⟨.polynomial 47, [9, 464], ⟨areaIndex (2,4,8), true, (13713/125000)⟩⟩, ⟨.polynomial 75, [47, 56], ⟨areaIndex (0,2,8), true, (153107/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,2,8), true, (153107/1000000)⟩, ⟨areaIndex (2,4,8), true, (13713/125000)⟩, ⟨areaIndex (5,1,8), true, (400797/1000000)⟩, ⟨areaIndex (4,5,1), true, (10003/31250)⟩, ⟨areaIndex (3,5,1), true, (53369/125000)⟩, ⟨areaIndex (3,4,9), true, (405877/1000000)⟩, ⟨areaIndex (3,4,5), true, (32083/100000)⟩, ⟨areaIndex (2,5,8), true, (386393/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [8, 465], ⟨areaIndex (0,5,9), true, (54469/500000)⟩⟩, ⟨.polynomial 49, [34], ⟨areaIndex (2,3,1), true, (27827/250000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (21247/31250)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (67917/100000)⟩⟩, ⟨.polynomial 51, [8], ⟨areaIndex (3,4,5), false, (71631/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [471, 37, 525, 59, 522, 49, 8], ⟨areaIndex (5,1,6), true, (34597/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [472, 38, 526, 60, 71, 48, 483], ⟨areaIndex (1,6,7), true, (128527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [473, 39, 527, 61, 520, 33, 44], ⟨areaIndex (1,6,9), true, (152119/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (1,6,9), true, (152119/1000000)⟩, ⟨areaIndex (1,6,7), true, (128527/1000000)⟩, ⟨areaIndex (5,1,6), true, (34597/200000)⟩, ⟨areaIndex (3,4,5), false, (71631/125000)⟩, ⟨areaIndex (3,5,1), false, (67917/100000)⟩, ⟨areaIndex (3,4,1), false, (21247/31250)⟩, ⟨areaIndex (2,3,1), true, (27827/250000)⟩, ⟨areaIndex (0,5,9), true, (54469/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [473, 510, 42, 62, 55, 59, 496], ⟨areaIndex (3,6,7), true, (68237/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [464, 489, 26, 440, 517, 499, 48], ⟨areaIndex (3,7,8), true, (159409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [463, 46, 504, 42, 539, 39, 523], ⟨areaIndex (0,1,6), true, (48497/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [464, 483, 74, 442, 540, 40, 524], ⟨areaIndex (0,1,7), true, (109003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [7, 492, 500, 43, 80, 44, 514], ⟨areaIndex (2,6,7), true, (107579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [8, 493, 501, 44, 58, 516, 21], ⟨areaIndex (2,7,9), true, (372747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 494, 502, 45, 11, 10], ⟨areaIndex (3,1,7), false, (56939/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 495, 503, 46, 53, 52, 486], ⟨areaIndex (1,7,9), true, (88207/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,7,9), true, (88207/500000)⟩, ⟨areaIndex (3,1,7), false, (56939/100000)⟩, ⟨areaIndex (2,7,9), true, (372747/1000000)⟩, ⟨areaIndex (2,6,7), true, (107579/1000000)⟩, ⟨areaIndex (0,1,7), true, (109003/1000000)⟩, ⟨areaIndex (0,1,6), true, (48497/500000)⟩, ⟨areaIndex (3,7,8), true, (159409/1000000)⟩, ⟨areaIndex (3,6,7), true, (68237/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 496, 504, 47, 499, 52, 41], ⟨areaIndex (6,7,9), true, (72319/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 11, 502, 35, 12, 459], ⟨areaIndex (4,5,6), false, (247519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [14, 12, 503, 36, 15, 21], ⟨areaIndex (4,1,6), false, (381649/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [464, 489, 9, 507, 47, 476], ⟨areaIndex (0,7,8), false, (113941/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [465, 490, 10, 508, 33, 19, 30], ⟨areaIndex (0,7,9), true, (48563/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [466, 491, 11, 509, 25, 23], ⟨areaIndex (5,1,7), true, (1677/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 15, 13, 507, 554, 551, 70], ⟨areaIndex (0,2,6), true, (134253/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [465, 1, 500, 503, 543, 57, 12], ⟨areaIndex (0,6,7), true, (103881/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,6,7), true, (103881/1000000)⟩, ⟨areaIndex (0,2,6), true, (134253/1000000)⟩, ⟨areaIndex (5,1,7), true, (1677/12500)⟩, ⟨areaIndex (0,7,9), true, (48563/250000)⟩, ⟨areaIndex (0,7,8), false, (113941/200000)⟩, ⟨areaIndex (4,1,6), false, (381649/1000000)⟩, ⟨areaIndex (4,5,6), false, (247519/500000)⟩, ⟨areaIndex (6,7,9), true, (72319/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [6, 405, 499, 504, 25, 31, 45], ⟨areaIndex (2,7,8), true, (5341/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [466, 9, 497, 502, 58, 23, 70], ⟨areaIndex (2,3,7), true, (28413/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [467, 10, 498, 503, 479, 52], ⟨areaIndex (2,7,9), false, (113829/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [468, 11, 499, 504, 518, 32], ⟨areaIndex (3,4,7), true, (6743/50000)⟩⟩, ⟨.polynomial 54, [5, 4, 15], ⟨areaIndex (0,2,7), true, (345713/1000000)⟩⟩, ⟨.polynomial 56, [554, 5, 20], ⟨areaIndex (0,3,7), true, (66671/200000)⟩⟩, ⟨.polynomial 58, [46, 9, 502], ⟨areaIndex (0,4,9), true, (97681/250000)⟩⟩, ⟨.polynomial 60, [533, 529, 25], ⟨areaIndex (2,5,1), true, (71797/200000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,1), true, (71797/200000)⟩, ⟨areaIndex (0,4,9), true, (97681/250000)⟩, ⟨areaIndex (0,3,7), true, (66671/200000)⟩, ⟨areaIndex (0,2,7), true, (345713/1000000)⟩, ⟨areaIndex (3,4,7), true, (6743/50000)⟩, ⟨areaIndex (2,7,9), false, (113829/200000)⟩, ⟨areaIndex (2,3,7), true, (28413/200000)⟩, ⟨areaIndex (2,7,8), true, (5341/31250)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [49, 7, 502], ⟨areaIndex (2,5,8), true, (193267/500000)⟩⟩, ⟨.polynomial 63, [531, 20, 26], ⟨areaIndex (2,1,7), true, (164553/500000)⟩⟩, ⟨.polynomial 64, [6, 54, 506], ⟨areaIndex (3,4,9), true, (405907/1000000)⟩⟩, ⟨.polynomial 80, [53, 520, 29], ⟨areaIndex (3,5,1), true, (213567/500000)⟩⟩, ⟨.polynomial 65, [524, 26, 506], ⟨areaIndex (3,5,8), true, (345409/1000000)⟩⟩, ⟨.polynomial 66, [522, 520, 29], ⟨areaIndex (3,1,9), true, (338119/1000000)⟩⟩, ⟨.polynomial 69, [515, 510, 22], ⟨areaIndex (4,1,9), true, (181207/500000)⟩⟩, ⟨.polynomial 70, [514, 511, 22], ⟨areaIndex (4,6,9), true, (165319/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,6,9), true, (165319/500000)⟩, ⟨areaIndex (4,1,9), true, (181207/500000)⟩, ⟨areaIndex (3,1,9), true, (338119/1000000)⟩, ⟨areaIndex (3,5,8), true, (345409/1000000)⟩, ⟨areaIndex (3,5,1), true, (213567/500000)⟩, ⟨areaIndex (3,4,9), true, (405907/1000000)⟩, ⟨areaIndex (2,1,7), true, (164553/500000)⟩, ⟨areaIndex (2,5,8), true, (193267/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 71, [18, 510, 55], ⟨areaIndex (5,1,8), true, (400861/1000000)⟩⟩, ⟨.polynomial 72, [470, 552, 557, 17, 21], ⟨areaIndex (0,5,6), true, (156183/1000000)⟩⟩, ⟨.polynomial 3, [550, 545, 87, 43, 490], ⟨areaIndex (2,3,4), true, (2783/25000)⟩⟩, ⟨.polynomial 73, [474, 537, 546, 30, 16], ⟨areaIndex (2,4,6), true, (80423/500000)⟩⟩, ⟨.polynomial 9, [535, 516, 9, 521, 485], ⟨areaIndex (3,4,7), true, (26973/200000)⟩⟩, ⟨.polynomial 13, [9, 515, 533, 4, 490], ⟨areaIndex (5,1,7), true, (671/5000)⟩⟩, ⟨.polynomial 14, [575, 7, 559, 551, 495], ⟨areaIndex (0,4,1), true, (2042/15625)⟩⟩, ⟨.polynomial 15, [47, 10, 563, 555, 498], ⟨areaIndex (0,3,8), true, (139941/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,3,8), true, (139941/1000000)⟩, ⟨areaIndex (0,4,1), true, (2042/15625)⟩, ⟨areaIndex (5,1,7), true, (671/5000)⟩, ⟨areaIndex (3,4,7), true, (26973/200000)⟩, ⟨areaIndex (2,4,6), true, (80423/500000)⟩, ⟨areaIndex (2,3,4), true, (2783/25000)⟩, ⟨areaIndex (0,5,6), true, (156183/1000000)⟩, ⟨areaIndex (5,1,8), true, (400861/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 81, [556, 7, 70, 11, 499], ⟨areaIndex (3,1,8), true, (7459/62500)⟩⟩, ⟨.polynomial 16, [68, 10, 562, 552, 507], ⟨areaIndex (2,1,9), true, (143647/1000000)⟩⟩, ⟨.polynomial 17, [552, 19, 544, 62, 58, 570, 516], ⟨areaIndex (5,6,9), true, (74361/500000)⟩⟩, ⟨.polynomial 74, [12, 576, 13, 571, 16, 40, 48], ⟨areaIndex (0,6,9), true, (153727/1000000)⟩⟩, ⟨.polynomial 20, [572, 19, 563, 61, 63, 554, 517], ⟨areaIndex (4,6,8), true, (30211/200000)⟩⟩, ⟨.polynomial 77, [16, 582, 569, 51, 5, 21, 516], ⟨areaIndex (2,1,8), true, (182097/1000000)⟩⟩, ⟨.polynomial 21, [17, 31, 570, 122, 6, 556, 517], ⟨areaIndex (2,6,8), true, (158871/1000000)⟩⟩, ⟨.polynomial 23, [533, 29, 63, 10, 558, 543, 510], ⟨areaIndex (3,7,9), true, (178099/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,7,9), true, (178099/1000000)⟩, ⟨areaIndex (2,6,8), true, (158871/1000000)⟩, ⟨areaIndex (2,1,8), true, (182097/1000000)⟩, ⟨areaIndex (4,6,8), true, (30211/200000)⟩, ⟨areaIndex (0,6,9), true, (153727/1000000)⟩, ⟨areaIndex (5,6,9), true, (74361/500000)⟩, ⟨areaIndex (2,1,9), true, (143647/1000000)⟩, ⟨areaIndex (3,1,8), true, (7459/62500)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 78, [585, 16, 6, 576, 569, 12, 37], ⟨areaIndex (0,2,9), true, (9673/62500)⟩⟩, ⟨.polynomial 26, [14, 6, 22, 559, 102, 397, 510], ⟨areaIndex (3,5,6), true, (161181/1000000)⟩⟩, ⟨.polynomial 27, [15, 527, 561, 546, 103, 538, 504], ⟨areaIndex (2,5,7), true, (1916/15625)⟩⟩, ⟨.polynomial 28, [12, 529, 536, 575, 47, 538, 499], ⟨areaIndex (0,4,7), true, (51741/500000)⟩⟩, ⟨.polynomial 29, [539, 48, 576, 537, 71, 14, 520], ⟨areaIndex (1,7,8), true, (86889/500000)⟩⟩, ⟨.polynomial 82, [20, 544, 12, 10, 24, 53, 57], ⟨areaIndex (6,8,9), true, (39597/250000)⟩⟩, ⟨.polynomial 32, [587, 10, 545], ⟨areaIndex (0,3,9), true, (339727/1000000)⟩⟩, ⟨.polynomial 33, [3, 492, 543], ⟨areaIndex (0,4,5), true, (378043/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,4,5), true, (378043/1000000)⟩, ⟨areaIndex (0,3,9), true, (339727/1000000)⟩, ⟨areaIndex (6,8,9), true, (39597/250000)⟩, ⟨areaIndex (1,7,8), true, (86889/500000)⟩, ⟨areaIndex (0,4,7), true, (51741/500000)⟩, ⟨areaIndex (2,5,7), true, (1916/15625)⟩, ⟨areaIndex (3,5,6), true, (161181/1000000)⟩, ⟨areaIndex (0,2,9), true, (9673/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 34, [584, 575, 11], ⟨areaIndex (0,4,8), true, (67411/200000)⟩⟩, ⟨.polynomial 36, [576, 13, 3], ⟨areaIndex (0,8,9), true, (81023/200000)⟩⟩, ⟨.polynomial 37, [497, 7, 546], ⟨areaIndex (2,4,5), true, (198591/500000)⟩⟩, ⟨.polynomial 39, [569, 561, 16], ⟨areaIndex (2,5,9), true, (167361/500000)⟩⟩, ⟨.polynomial 40, [9, 43, 538], ⟨areaIndex (2,5,8), true, (48317/125000)⟩⟩, ⟨.polynomial 41, [24, 557, 549], ⟨areaIndex (3,4,5), true, (64173/200000)⟩⟩, ⟨.polynomial 42, [25, 14, 542], ⟨areaIndex (3,4,9), true, (101491/250000)⟩⟩, ⟨.polynomial 79, [13, 556, 65], ⟨areaIndex (3,5,1), true, (213583/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (3,5,1), true, (213583/500000)⟩, ⟨areaIndex (3,4,9), true, (101491/250000)⟩, ⟨areaIndex (3,4,5), true, (64173/200000)⟩, ⟨areaIndex (2,5,8), true, (48317/125000)⟩, ⟨areaIndex (2,5,9), true, (167361/500000)⟩, ⟨areaIndex (2,4,5), true, (198591/500000)⟩, ⟨areaIndex (0,8,9), true, (81023/200000)⟩, ⟨areaIndex (0,4,8), true, (67411/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 44, [552, 549, 26], ⟨areaIndex (4,5,1), true, (1601/5000)⟩⟩, ⟨.polynomial 46, [27, 543, 12], ⟨areaIndex (5,1,8), true, (200489/500000)⟩⟩, ⟨.polynomial 47, [9, 540], ⟨areaIndex (2,4,8), true, (21943/200000)⟩⟩, ⟨.polynomial 75, [46, 55], ⟨areaIndex (0,2,8), true, (76593/500000)⟩⟩, ⟨.polynomial 48, [8, 541], ⟨areaIndex (0,5,9), true, (27239/250000)⟩⟩, ⟨.polynomial 49, [34], ⟨areaIndex (2,3,1), true, (2783/25000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (3399/5000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (135827/200000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,5,1), false, (135827/200000)⟩, ⟨areaIndex (3,4,1), false, (3399/5000)⟩, ⟨areaIndex (2,3,1), true, (2783/25000)⟩, ⟨areaIndex (0,5,9), true, (27239/250000)⟩, ⟨areaIndex (0,2,8), true, (76593/500000)⟩, ⟨areaIndex (2,4,8), true, (21943/200000)⟩, ⟨areaIndex (5,1,8), true, (200489/500000)⟩, ⟨areaIndex (4,5,1), true, (1601/5000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [8], ⟨areaIndex (3,4,5), false, (286417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [547, 37, 601, 58, 598, 49, 8], ⟨areaIndex (5,1,6), true, (2704/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [548, 38, 602, 59, 70, 48, 559], ⟨areaIndex (1,6,7), true, (128553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [549, 39, 603, 60, 596, 33, 44], ⟨areaIndex (1,6,9), true, (76123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [549, 586, 42, 61, 54, 58, 572], ⟨areaIndex (3,6,7), true, (136501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [540, 565, 26, 516, 593, 575, 48], ⟨areaIndex (3,7,8), true, (31883/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [539, 46, 580, 42, 615, 39, 599], ⟨areaIndex (0,1,6), true, (48499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [540, 559, 73, 518, 616, 40, 600], ⟨areaIndex (0,1,7), true, (109027/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,1,7), true, (109027/1000000)⟩, ⟨areaIndex (0,1,6), true, (48499/500000)⟩, ⟨areaIndex (3,7,8), true, (31883/200000)⟩, ⟨areaIndex (3,6,7), true, (136501/1000000)⟩, ⟨areaIndex (1,6,9), true, (76123/500000)⟩, ⟨areaIndex (1,6,7), true, (128553/1000000)⟩, ⟨areaIndex (5,1,6), true, (2704/15625)⟩, ⟨areaIndex (3,4,5), false, (286417/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [7, 568, 576, 43, 156, 44, 590], ⟨areaIndex (2,6,7), true, (107599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [8, 569, 577, 44, 134, 592, 21], ⟨areaIndex (2,7,9), true, (372789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 570, 578, 45, 11, 10], ⟨areaIndex (3,1,7), false, (284639/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 571, 579, 46, 53, 52, 562], ⟨areaIndex (1,7,9), true, (88267/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 572, 580, 47, 575, 52, 41], ⟨areaIndex (6,7,9), true, (144699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 11, 578, 35, 12, 535], ⟨areaIndex (4,5,6), false, (494979/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [539, 564, 8, 582, 46, 551], ⟨areaIndex (0,7,8), false, (56969/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [540, 565, 9, 583, 32, 18, 29], ⟨areaIndex (0,7,9), true, (4859/25000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,7,9), true, (4859/25000)⟩, ⟨areaIndex (0,7,8), false, (56969/100000)⟩, ⟨areaIndex (4,5,6), false, (494979/1000000)⟩, ⟨areaIndex (6,7,9), true, (144699/1000000)⟩, ⟨areaIndex (1,7,9), true, (88267/500000)⟩, ⟨areaIndex (3,1,7), false, (284639/500000)⟩, ⟨areaIndex (2,7,9), true, (372789/1000000)⟩, ⟨areaIndex (2,6,7), true, (107599/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [541, 566, 10, 584, 24, 22], ⟨areaIndex (5,1,7), true, (8389/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [6, 14, 12, 582, 629, 626, 68], ⟨areaIndex (0,2,6), true, (33571/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [540, 1, 575, 578, 618, 56, 11], ⟨areaIndex (0,6,7), true, (6493/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 480, 574, 579, 24, 30, 44], ⟨areaIndex (2,7,8), true, (170961/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [541, 8, 572, 577, 57, 22, 145], ⟨areaIndex (2,3,7), true, (5683/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [542, 9, 573, 578, 554, 51], ⟨areaIndex (2,7,9), false, (569093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [543, 10, 574, 579, 593, 31], ⟨areaIndex (3,4,7), true, (67437/500000)⟩⟩, ⟨.polynomial 54, [5, 4, 14], ⟨areaIndex (0,2,7), true, (345771/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,2,7), true, (345771/1000000)⟩, ⟨areaIndex (3,4,7), true, (67437/500000)⟩, ⟨areaIndex (2,7,9), false, (569093/1000000)⟩, ⟨areaIndex (2,3,7), true, (5683/40000)⟩, ⟨areaIndex (2,7,8), true, (170961/1000000)⟩, ⟨areaIndex (0,6,7), true, (6493/62500)⟩, ⟨areaIndex (0,2,6), true, (33571/250000)⟩, ⟨areaIndex (5,1,7), true, (8389/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 56, [629, 5, 19], ⟨areaIndex (0,3,7), true, (333389/1000000)⟩⟩, ⟨.polynomial 58, [45, 9, 577], ⟨areaIndex (0,4,9), true, (195421/500000)⟩⟩, ⟨.polynomial 60, [608, 604, 24], ⟨areaIndex (2,5,1), true, (22441/62500)⟩⟩, ⟨.polynomial 61, [48, 7, 577], ⟨areaIndex (2,5,8), true, (77317/200000)⟩⟩, ⟨.polynomial 63, [606, 19, 25], ⟨areaIndex (2,1,7), true, (5143/15625)⟩⟩, ⟨.polynomial 64, [6, 53, 581], ⟨areaIndex (3,4,9), true, (405973/1000000)⟩⟩, ⟨.polynomial 80, [52, 595, 28], ⟨areaIndex (3,5,1), true, (427237/1000000)⟩⟩, ⟨.polynomial 65, [599, 25, 581], ⟨areaIndex (3,5,8), true, (69083/200000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,5,8), true, (69083/200000)⟩, ⟨areaIndex (3,5,1), true, (427237/1000000)⟩, ⟨areaIndex (3,4,9), true, (405973/1000000)⟩, ⟨areaIndex (2,1,7), true, (5143/15625)⟩, ⟨areaIndex (2,5,8), true, (77317/200000)⟩, ⟨areaIndex (2,5,1), true, (22441/62500)⟩, ⟨areaIndex (0,4,9), true, (195421/500000)⟩, ⟨areaIndex (0,3,7), true, (333389/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 66, [597, 595, 28], ⟨areaIndex (3,1,9), true, (169123/500000)⟩⟩, ⟨.polynomial 69, [590, 585, 21], ⟨areaIndex (4,1,9), true, (181267/500000)⟩⟩, ⟨.polynomial 70, [589, 586, 21], ⟨areaIndex (4,6,9), true, (330699/1000000)⟩⟩, ⟨.polynomial 71, [18, 585, 54], ⟨areaIndex (5,1,8), true, (200501/500000)⟩⟩, ⟨.polynomial 72, [545, 627, 632, 17, 21], ⟨areaIndex (0,5,6), true, (39049/250000)⟩⟩, ⟨.polynomial 3, [625, 620, 162, 42, 565], ⟨areaIndex (2,3,4), true, (111323/1000000)⟩⟩, ⟨.polynomial 73, [549, 612, 621, 29, 16], ⟨areaIndex (2,4,6), true, (32177/200000)⟩⟩, ⟨.polynomial 9, [610, 591, 9, 596, 560], ⟨areaIndex (3,4,7), true, (33719/250000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,4,7), true, (33719/250000)⟩, ⟨areaIndex (2,4,6), true, (32177/200000)⟩, ⟨areaIndex (2,3,4), true, (111323/1000000)⟩, ⟨areaIndex (0,5,6), true, (39049/250000)⟩, ⟨areaIndex (5,1,8), true, (200501/500000)⟩, ⟨areaIndex (4,6,9), true, (330699/1000000)⟩, ⟨areaIndex (4,1,9), true, (181267/500000)⟩, ⟨areaIndex (3,1,9), true, (169123/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 13, [9, 590, 608, 4, 565], ⟨areaIndex (5,1,7), true, (839/6250)⟩⟩, ⟨.polynomial 14, [650, 7, 634, 626, 570], ⟨areaIndex (0,4,1), true, (32677/250000)⟩⟩, ⟨.polynomial 15, [46, 10, 638, 630, 573], ⟨areaIndex (0,3,8), true, (5599/40000)⟩⟩, ⟨.polynomial 81, [631, 7, 69, 11, 574], ⟨areaIndex (3,1,8), true, (119403/1000000)⟩⟩, ⟨.polynomial 16, [67, 10, 637, 627, 582], ⟨areaIndex (2,1,9), true, (17973/125000)⟩⟩, ⟨.polynomial 17, [627, 19, 619, 61, 57, 645, 591], ⟨areaIndex (5,6,9), true, (148747/1000000)⟩⟩, ⟨.polynomial 74, [12, 651, 13, 646, 16, 39, 47], ⟨areaIndex (0,6,9), true, (38449/250000)⟩⟩, ⟨.polynomial 20, [647, 19, 638, 60, 62, 629, 592], ⟨areaIndex (4,6,8), true, (151067/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,6,8), true, (151067/1000000)⟩, ⟨areaIndex (0,6,9), true, (38449/250000)⟩, ⟨areaIndex (5,6,9), true, (148747/1000000)⟩, ⟨areaIndex (2,1,9), true, (17973/125000)⟩, ⟨areaIndex (3,1,8), true, (119403/1000000)⟩, ⟨areaIndex (0,3,8), true, (5599/40000)⟩, ⟨areaIndex (0,4,1), true, (32677/250000)⟩, ⟨areaIndex (5,1,7), true, (839/6250)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 77, [16, 657, 644, 50, 5, 21, 591], ⟨areaIndex (2,1,8), true, (182133/1000000)⟩⟩, ⟨.polynomial 21, [17, 31, 645, 197, 6, 631, 592], ⟨areaIndex (2,6,8), true, (19861/125000)⟩⟩, ⟨.polynomial 23, [608, 29, 62, 10, 633, 618, 585], ⟨areaIndex (3,7,9), true, (178117/1000000)⟩⟩, ⟨.polynomial 26, [13, 5, 21, 633, 176, 471, 584], ⟨areaIndex (3,5,6), true, (20149/125000)⟩⟩, ⟨.polynomial 28, [10, 602, 609, 648, 44, 611, 572], ⟨areaIndex (0,4,7), true, (103487/1000000)⟩⟩, ⟨.polynomial 29, [612, 45, 649, 610, 68, 12, 593], ⟨areaIndex (1,7,8), true, (10863/62500)⟩⟩, ⟨.polynomial 82, [18, 617, 10, 8, 22, 50, 54], ⟨areaIndex (6,8,9), true, (79249/500000)⟩⟩, ⟨.polynomial 32, [660, 8, 618], ⟨areaIndex (0,3,9), true, (84949/250000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,3,9), true, (84949/250000)⟩, ⟨areaIndex (6,8,9), true, (79249/500000)⟩, ⟨areaIndex (1,7,8), true, (10863/62500)⟩, ⟨areaIndex (0,4,7), true, (103487/1000000)⟩, ⟨areaIndex (3,5,6), true, (20149/125000)⟩, ⟨areaIndex (3,7,9), true, (178117/1000000)⟩, ⟨areaIndex (2,6,8), true, (19861/125000)⟩, ⟨areaIndex (2,1,8), true, (182133/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 33, [3, 565, 616], ⟨areaIndex (0,4,5), true, (5907/15625)⟩⟩, ⟨.polynomial 34, [657, 648, 9], ⟨areaIndex (0,4,8), true, (337067/1000000)⟩⟩, ⟨.polynomial 36, [649, 11, 3], ⟨areaIndex (0,8,9), true, (202647/500000)⟩⟩, ⟨.polynomial 39, [641, 633, 13], ⟨areaIndex (2,5,9), true, (334747/1000000)⟩⟩, ⟨.polynomial 41, [20, 628, 620], ⟨areaIndex (3,4,5), true, (80219/250000)⟩⟩, ⟨.polynomial 42, [21, 10, 613], ⟨areaIndex (3,4,9), true, (405993/1000000)⟩⟩, ⟨.polynomial 79, [10, 627, 60], ⟨areaIndex (3,5,1), true, (26703/62500)⟩⟩, ⟨.polynomial 44, [623, 620, 22], ⟨areaIndex (4,5,1), true, (4003/12500)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,5,1), true, (4003/12500)⟩, ⟨areaIndex (3,5,1), true, (26703/62500)⟩, ⟨areaIndex (3,4,9), true, (405993/1000000)⟩, ⟨areaIndex (3,4,5), true, (80219/250000)⟩, ⟨areaIndex (2,5,9), true, (334747/1000000)⟩, ⟨areaIndex (0,8,9), true, (202647/500000)⟩, ⟨areaIndex (0,4,8), true, (337067/1000000)⟩, ⟨areaIndex (0,4,5), true, (5907/15625)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 46, [23, 614, 10], ⟨areaIndex (5,1,8), true, (50131/125000)⟩⟩, ⟨.polynomial 47, [7, 611], ⟨areaIndex (2,4,8), true, (109719/1000000)⟩⟩, ⟨.polynomial 75, [42, 51], ⟨areaIndex (0,2,8), true, (153217/1000000)⟩⟩, ⟨.polynomial 48, [7, 612], ⟨areaIndex (0,5,9), true, (27241/250000)⟩⟩, ⟨.polynomial 50, [4], ⟨areaIndex (3,4,1), false, (8497/12500)⟩⟩, ⟨.polynomial 51, [8], ⟨areaIndex (3,5,1), false, (169781/250000)⟩⟩, ⟨.polynomial 51, [7], ⟨areaIndex (3,4,5), false, (35797/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [617, 32, 671, 53, 668, 44, 7], ⟨areaIndex (5,1,6), true, (173083/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (5,1,6), true, (173083/1000000)⟩, ⟨areaIndex (3,4,5), false, (35797/62500)⟩, ⟨areaIndex (3,5,1), false, (169781/250000)⟩, ⟨areaIndex (3,4,1), false, (8497/12500)⟩, ⟨areaIndex (0,5,9), true, (27241/250000)⟩, ⟨areaIndex (0,2,8), true, (153217/1000000)⟩, ⟨areaIndex (2,4,8), true, (109719/1000000)⟩, ⟨areaIndex (5,1,8), true, (50131/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [618, 33, 672, 54, 64, 43, 629], ⟨areaIndex (1,6,7), true, (64283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [619, 34, 673, 55, 666, 28, 39], ⟨areaIndex (1,6,9), true, (1523/10000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [619, 656, 37, 56, 49, 53, 642], ⟨areaIndex (3,6,7), true, (136509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [610, 635, 96, 586, 663, 645, 43], ⟨areaIndex (3,7,8), true, (159417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [609, 41, 650, 37, 685, 34, 669], ⟨areaIndex (0,1,6), true, (97/1000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [610, 629, 67, 588, 686, 35, 670], ⟨areaIndex (0,1,7), true, (109037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [7, 638, 646, 38, 226, 39, 660], ⟨areaIndex (2,6,7), true, (107607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [8, 639, 647, 39, 10, 9], ⟨areaIndex (3,1,7), false, (113847/200000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,1,7), false, (113847/200000)⟩, ⟨areaIndex (2,6,7), true, (107607/1000000)⟩, ⟨areaIndex (0,1,7), true, (109037/1000000)⟩, ⟨areaIndex (0,1,6), true, (97/1000)⟩, ⟨areaIndex (3,7,8), true, (159417/1000000)⟩, ⟨areaIndex (3,6,7), true, (136509/1000000)⟩, ⟨areaIndex (1,6,9), true, (1523/10000)⟩, ⟨areaIndex (1,6,7), true, (64283/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [9, 640, 648, 40, 47, 46, 631], ⟨areaIndex (1,7,9), true, (88293/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 9, 646, 29, 10, 603], ⟨areaIndex (4,5,6), false, (494957/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [607, 632, 6, 650, 26, 14, 23], ⟨areaIndex (0,7,9), true, (38881/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [608, 633, 7, 651, 20, 18], ⟨areaIndex (5,1,7), true, (134249/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 11, 9, 649, 696, 693, 60], ⟨areaIndex (0,2,6), true, (134297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [3, 546, 640, 645, 19, 57, 35], ⟨areaIndex (2,7,8), true, (170979/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [607, 5, 638, 643, 619, 41], ⟨areaIndex (2,7,9), false, (569071/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [608, 6, 639, 644, 658, 25], ⟨areaIndex (3,4,7), true, (134879/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,4,7), true, (134879/1000000)⟩, ⟨areaIndex (2,7,9), false, (569071/1000000)⟩, ⟨areaIndex (2,7,8), true, (170979/1000000)⟩, ⟨areaIndex (0,2,6), true, (134297/1000000)⟩, ⟨areaIndex (5,1,7), true, (134249/1000000)⟩, ⟨areaIndex (0,7,9), true, (38881/200000)⟩, ⟨areaIndex (4,5,6), false, (494957/1000000)⟩, ⟨areaIndex (1,7,9), true, (88293/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 58, [35, 5, 640], ⟨areaIndex (0,4,9), true, (97723/250000)⟩⟩, ⟨.polynomial 60, [671, 667, 17], ⟨areaIndex (2,5,1), true, (359083/1000000)⟩⟩, ⟨.polynomial 61, [111, 4, 640], ⟨areaIndex (2,5,8), true, (386603/1000000)⟩⟩, ⟨.polynomial 83, [3, 659, 651], ⟨areaIndex (3,4,5), true, (320879/1000000)⟩⟩, ⟨.polynomial 64, [4, 41, 644], ⟨areaIndex (3,4,9), true, (101499/250000)⟩⟩, ⟨.polynomial 80, [41, 658, 21], ⟨areaIndex (3,5,1), true, (17091/40000)⟩⟩, ⟨.polynomial 65, [662, 18, 644], ⟨areaIndex (3,5,8), true, (345417/1000000)⟩⟩, ⟨.polynomial 66, [660, 658, 21], ⟨areaIndex (3,1,9), true, (3383/10000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (3,1,9), true, (3383/10000)⟩, ⟨areaIndex (3,5,8), true, (345417/1000000)⟩, ⟨areaIndex (3,5,1), true, (17091/40000)⟩, ⟨areaIndex (3,4,9), true, (101499/250000)⟩, ⟨areaIndex (3,4,5), true, (320879/1000000)⟩, ⟨areaIndex (2,5,8), true, (386603/1000000)⟩, ⟨areaIndex (2,5,1), true, (359083/1000000)⟩, ⟨areaIndex (0,4,9), true, (97723/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 69, [653, 648, 15], ⟨areaIndex (4,1,9), true, (181293/500000)⟩⟩, ⟨.polynomial 71, [13, 647, 43], ⟨areaIndex (5,1,8), true, (401057/1000000)⟩⟩, ⟨.polynomial 3, [686, 681, 223, 32, 626], ⟨areaIndex (2,3,4), true, (4453/40000)⟩⟩, ⟨.polynomial 73, [610, 673, 682, 20, 12], ⟨areaIndex (2,4,6), true, (160901/1000000)⟩⟩, ⟨.polynomial 13, [6, 650, 668, 2, 625], ⟨areaIndex (5,1,7), true, (26851/200000)⟩⟩, ⟨.polynomial 14, [710, 4, 694, 686, 630], ⟨areaIndex (0,4,1), true, (130717/1000000)⟩⟩, ⟨.polynomial 15, [35, 7, 698, 690, 633], ⟨areaIndex (0,3,8), true, (34997/250000)⟩⟩, ⟨.polynomial 81, [691, 5, 54, 8, 634], ⟨areaIndex (3,1,8), true, (1866/15625)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,1,8), true, (1866/15625)⟩, ⟨areaIndex (0,3,8), true, (34997/250000)⟩, ⟨areaIndex (0,4,1), true, (130717/1000000)⟩, ⟨areaIndex (5,1,7), true, (26851/200000)⟩, ⟨areaIndex (2,4,6), true, (160901/1000000)⟩, ⟨areaIndex (2,3,4), true, (4453/40000)⟩, ⟨areaIndex (5,1,8), true, (401057/1000000)⟩, ⟨areaIndex (4,1,9), true, (181293/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 17, [686, 15, 678, 47, 44, 704, 650], ⟨areaIndex (5,6,9), true, (148757/1000000)⟩⟩, ⟨.polynomial 74, [8, 710, 9, 705, 12, 28, 36], ⟨areaIndex (0,6,9), true, (4807/31250)⟩⟩, ⟨.polynomial 20, [706, 15, 697, 119, 48, 688, 651], ⟨areaIndex (4,6,8), true, (151071/1000000)⟩⟩, ⟨.polynomial 21, [12, 22, 703, 255, 4, 689, 650], ⟨areaIndex (2,6,8), true, (31779/200000)⟩⟩, ⟨.polynomial 26, [9, 3, 15, 690, 233, 528, 641], ⟨areaIndex (3,5,6), true, (40299/250000)⟩⟩, ⟨.polynomial 28, [7, 659, 666, 705, 31, 668, 629], ⟨areaIndex (0,4,7), true, (103489/1000000)⟩⟩, ⟨.polynomial 82, [12, 673, 6, 5, 15, 36, 40], ⟨areaIndex (6,8,9), true, (158543/1000000)⟩⟩, ⟨.polynomial 32, [716, 5, 674], ⟨areaIndex (0,3,9), true, (21239/62500)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,3,9), true, (21239/62500)⟩, ⟨areaIndex (6,8,9), true, (158543/1000000)⟩, ⟨areaIndex (0,4,7), true, (103489/1000000)⟩, ⟨areaIndex (3,5,6), true, (40299/250000)⟩, ⟨areaIndex (2,6,8), true, (31779/200000)⟩, ⟨areaIndex (4,6,8), true, (151071/1000000)⟩, ⟨areaIndex (0,6,9), true, (4807/31250)⟩, ⟨areaIndex (5,6,9), true, (148757/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 33, [2, 621, 672], ⟨areaIndex (0,4,5), true, (7561/20000)⟩⟩, ⟨.polynomial 34, [713, 704, 6], ⟨areaIndex (0,4,8), true, (337071/1000000)⟩⟩, ⟨.polynomial 36, [705, 8, 3], ⟨areaIndex (0,8,9), true, (405367/1000000)⟩⟩, ⟨.polynomial 39, [697, 689, 10], ⟨areaIndex (2,5,9), true, (334757/1000000)⟩⟩, ⟨.polynomial 79, [7, 681, 44], ⟨areaIndex (3,5,1), true, (427279/1000000)⟩⟩, ⟨.polynomial 44, [677, 674, 16], ⟨areaIndex (4,5,1), true, (64051/200000)⟩⟩, ⟨.polynomial 47, [4, 664], ⟨areaIndex (2,4,8), true, (109721/1000000)⟩⟩, ⟨.polynomial 48, [3, 664], ⟨areaIndex (0,5,9), true, (108967/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,5,9), true, (108967/1000000)⟩, ⟨areaIndex (2,4,8), true, (109721/1000000)⟩, ⟨areaIndex (4,5,1), true, (64051/200000)⟩, ⟨areaIndex (3,5,1), true, (427279/1000000)⟩, ⟨areaIndex (2,5,9), true, (334757/1000000)⟩, ⟨areaIndex (0,8,9), true, (405367/1000000)⟩, ⟨areaIndex (0,4,8), true, (337071/1000000)⟩, ⟨areaIndex (0,4,5), true, (7561/20000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 51, [28], ⟨areaIndex (3,5,1), false, (679121/1000000)⟩⟩, ⟨.polynomial 51, [4], ⟨areaIndex (3,4,5), false, (572721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [668, 22, 722, 37, 719, 32, 4], ⟨areaIndex (5,1,6), true, (86547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [1, 683, 691, 35, 27, 26, 674], ⟨areaIndex (1,7,9), true, (5519/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [3, 1, 689, 15, 2, 646], ⟨areaIndex (4,5,6), false, (494949/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [650, 675, 49, 693, 13, 5, 10], ⟨areaIndex (0,7,9), true, (24303/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [1, 587, 681, 686, 7, 35, 18], ⟨areaIndex (2,7,8), true, (85493/500000)⟩⟩, ⟨.polynomial 58, [17, 1, 679], ⟨areaIndex (0,4,9), true, (390913/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,4,9), true, (390913/1000000)⟩, ⟨areaIndex (2,7,8), true, (85493/500000)⟩, ⟨areaIndex (0,7,9), true, (24303/125000)⟩, ⟨areaIndex (4,5,6), false, (494949/1000000)⟩, ⟨areaIndex (1,7,9), true, (5519/31250)⟩, ⟨areaIndex (5,1,6), true, (86547/500000)⟩, ⟨areaIndex (3,4,5), false, (572721/1000000)⟩, ⟨areaIndex (3,5,1), false, (679121/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 61, [149, 1, 678], ⟨areaIndex (2,5,8), true, (38661/100000)⟩⟩, ⟨.polynomial 69, [686, 681, 5], ⟨areaIndex (4,1,9), true, (22663/62500)⟩⟩, ⟨.polynomial 17, [712, 2, 704, 17, 14, 730, 676], ⟨areaIndex (5,6,9), true, (74381/500000)⟩⟩, ⟨.polynomial 20, [731, 2, 722, 144, 17, 713, 676], ⟨areaIndex (4,6,8), true, (4721/31250)⟩⟩, ⟨.polynomial 34, [732, 723, 0], ⟨areaIndex (0,4,8), true, (21067/62500)⟩⟩, ⟨.polynomial 39, [715, 707, 2], ⟨areaIndex (2,5,9), true, (167381/500000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (2,5,9), true, (167381/500000)⟩, ⟨areaIndex (0,4,8), true, (21067/62500)⟩, ⟨areaIndex (4,6,8), true, (4721/31250)⟩, ⟨areaIndex (5,6,9), true, (74381/500000)⟩, ⟨areaIndex (4,1,9), true, (22663/62500)⟩, ⟨areaIndex (2,5,8), true, (38661/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-21067/62500),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-167381/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-345417/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-22663/62500),[])]
def factor4 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[2]),(-1,[4])]
def factor10 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (21067/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((21067/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (167381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((167381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (345417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((345417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (22663/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((22663/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((53369/125000),(220/251)), ((53333/125000),(220/251)), ((53369/125000),(220/251)), ((53333/125000),(220/251)), ((43301/200000),(25401/40000)), ((43301/200000),(158747/250000)), ((51993/100000),(838081/1000000)), ((519611/1000000),(209511/250000)), ((77233/100000),1), ((31/251),(539423/1000000)), ((31/251),(541733/1000000)), ((98647/125000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((213103/500000),(220/251)), ((426453/1000000),(220/251)), ((213421/500000),(220/251)), ((426199/1000000),(220/251)), ((43301/200000),(635101/1000000)), ((43301/200000),(317547/500000)), ((32471/62500),(838157/1000000)), ((51933/100000),(16763/20000)), ((771701/1000000),1), ((31/251),(539423/1000000)), ((31/251),(541733/1000000)), ((394419/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(426453/1000000)⟩, ⟨0,11,false,(539423/1000000)⟩, ⟨1,4,true,(213421/500000)⟩, ⟨1,12,false,(541733/1000000)⟩, ⟨2,10,true,(771701/1000000)⟩, ⟨3,13,true,(394419/500000)⟩, ⟨4,9,true,(51933/100000)⟩, ⟨5,8,true,(32471/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((213421/500000),(220/251)), ((85311/200000),(220/251)), ((106727/250000),(220/251)), ((426453/1000000),(220/251)), ((43301/200000),(127013/200000)), ((43301/200000),(158759/250000)), ((32471/62500),(838121/1000000)), ((51933/100000),(209523/250000)), ((771701/1000000),1), ((31/251),(539423/1000000)), ((31/251),(541733/1000000)), ((394419/500000),1)]
def cutGroup1 : List Cut := [⟨6,9,false,(209523/250000)⟩, ⟨7,8,false,(838121/1000000)⟩, ⟨8,5,true,(426453/1000000)⟩, ⟨9,2,true,(213421/500000)⟩, ⟨10,6,false,(127013/200000)⟩, ⟨11,7,false,(158759/250000)⟩, ⟨0,3,true,(85311/200000)⟩, ⟨1,4,true,(106727/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((106727/250000),(220/251)), ((85311/200000),(220/251)), ((106727/250000),(220/251)), ((85311/200000),(220/251)), ((43301/200000),(127013/200000)), ((43301/200000),(158759/250000)), ((129969/250000),(52381/62500)), ((103901/200000),(209511/250000)), ((772267/1000000),1), ((31/251),(539423/1000000)), ((31/251),(541733/1000000)), ((789073/1000000),1)]
def cutGroup2 : List Cut := [⟨2,10,true,(772267/1000000)⟩, ⟨3,13,true,(789073/1000000)⟩, ⟨4,9,true,(103901/200000)⟩, ⟨5,8,true,(129969/250000)⟩, ⟨6,9,false,(209511/250000)⟩, ⟨7,8,false,(52381/62500)⟩, ⟨8,5,true,(85311/200000)⟩, ⟨9,2,true,(106727/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((106727/250000),(220/251)), ((53333/125000),(220/251)), ((53369/125000),(220/251)), ((85311/200000),(220/251)), ((43301/200000),(3969/6250)), ((43301/200000),(158747/250000)), ((51993/100000),(52381/62500)), ((519611/1000000),(209511/250000)), ((77233/100000),1), ((31/251),(539423/1000000)), ((31/251),(541733/1000000)), ((98647/125000),1)]
def cutGroup3 : List Cut := [⟨10,6,false,(3969/6250)⟩, ⟨11,7,false,(158747/250000)⟩, ⟨0,3,true,(53333/125000)⟩, ⟨1,4,true,(53369/125000)⟩, ⟨2,10,true,(77233/100000)⟩, ⟨3,13,true,(98647/125000)⟩, ⟨4,9,true,(519611/1000000)⟩, ⟨5,8,true,(51993/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨7,8,false,(838081/1000000)⟩, ⟨8,5,true,(53333/125000)⟩, ⟨9,2,true,(53369/125000)⟩, ⟨10,6,false,(25401/40000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmppmmm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmmppmmmp
