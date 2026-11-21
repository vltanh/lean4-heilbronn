module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmppmmm

/-! The scalar contradiction of the AB/EF route Rpmmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,8) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf6 : SFact.Holds W (Bracket.fact (7,0,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (5,0,8)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,8) true
    change 0 < sarea (W 7) (W 0) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,0,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,0,3) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,0,4) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb10 := (Bracket.fact (3,6,5) false) :: tb9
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
  have hf12 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,2,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,2,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,5) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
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
  have hf18 : SFact.Holds W (Bracket.fact (7,9,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 3) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,8)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,8) true
    change 0 < sarea (W 7) (W 9) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (4,8,9), false, (5575104149/7875125000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,8), false, (83063857/172562500)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,4,9), false, (26438663729/31500500000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (72232979/125500000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (1245447789/2200000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (26438663729/31500500000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (2,3,7), false, (158455143/251000000)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (143750243/251000000)⟩, ⟨areaIndex (0,2,7), false, (905217119729863/1380500000000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,8,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,8,9), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (53267021/125500000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,8,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (128407532043/302500000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,8,9) false (5575104149/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((5575104149/7875125000))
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (83063857/172562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((83063857/172562500))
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
    cap_seed hs (3,4,9) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (158455143/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((158455143/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,2,7) true (905217119729863/1380500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((905217119729863/1380500000000000))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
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
def rel : Relation := Relation.plucker ⟨2,4,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 5 6 2 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (1,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (7,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (3,4,5,6,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (9,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.supportPent (1,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.supportPent (9,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨9,2,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.supportPent (0,6,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.supportPent (2,6,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C107

namespace C108
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨9,2,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.supportPent (3,7,5,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 4 5 6 2 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,6) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,6,9,1,0) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel false (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,5,6,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 40, 29], ⟨areaIndex (4,7,8), false, (73839/250000)⟩⟩, ⟨.polynomial 1, [90, 59, 89, 64, 15], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [73, 63, 69, 68, 15], ⟨areaIndex (2,3,5), true, (29603/250000)⟩⟩, ⟨.polynomial 3, [71, 66, 70, 67, 12], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [70, 59, 67, 66, 15], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [71, 59, 69, 66, 18], ⟨areaIndex (2,5,8), true, (29603/250000)⟩⟩, ⟨.polynomial 6, [2, 44, 69, 59, 21], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩, ⟨.polynomial 7, [3, 38, 70, 58, 13], ⟨areaIndex (2,4,8), true, (111217/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,8), true, (111217/1000000)⟩, ⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (2,5,8), true, (29603/250000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (2,3,5), true, (29603/250000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (4,7,8), false, (73839/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 46, 71, 47, 23], ⟨areaIndex (4,8,9), true, (295607/1000000)⟩⟩, ⟨.polynomial 9, [74, 41, 72, 46, 11], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 10, [62, 49, 61, 52, 18], ⟨areaIndex (4,1,8), true, (50163/200000)⟩⟩, ⟨.polynomial 11, [63, 43, 4, 48, 13], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩, ⟨.polynomial 12, [9, 50, 73, 65, 27], ⟨areaIndex (3,5,9), true, (32193/250000)⟩⟩, ⟨.polynomial 13, [7, 51, 74, 52, 28], ⟨areaIndex (5,8,9), true, (32193/250000)⟩⟩, ⟨.polynomial 14, [64, 54, 63, 56, 22], ⟨areaIndex (5,1,7), true, (56831/500000)⟩⟩, ⟨.polynomial 15, [103, 51, 90, 80, 25], ⟨areaIndex (0,4,1), true, (28889/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,1), true, (28889/250000)⟩, ⟨areaIndex (5,1,7), true, (56831/500000)⟩, ⟨areaIndex (5,8,9), true, (32193/250000)⟩, ⟨areaIndex (3,5,9), true, (32193/250000)⟩, ⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (4,1,8), true, (50163/200000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (4,8,9), true, (295607/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [96, 45, 88, 56, 15], ⟨areaIndex (0,5,7), true, (117133/1000000)⟩⟩, ⟨.polynomial 17, [15, 53, 92, 80, 38], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩, ⟨.polynomial 18, [80, 97, 73, 100, 79, 99, 44], ⟨areaIndex (5,6,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 19, [55, 106, 1, 100, 82, 96, 33], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 20, [73, 97, 62, 104, 70, 101, 27], ⟨areaIndex (0,5,6), true, (104241/1000000)⟩⟩, ⟨.polynomial 21, [50, 84, 7, 11, 49, 13, 36], ⟨areaIndex (7,8,9), true, (71127/500000)⟩⟩, ⟨.polynomial 22, [102, 9, 54, 107, 101, 71, 30], ⟨areaIndex (0,7,9), true, (134477/1000000)⟩⟩, ⟨.polynomial 23, [60, 10, 55, 73, 59, 72, 31], ⟨areaIndex (1,7,9), true, (134469/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,7,9), true, (134469/1000000)⟩, ⟨areaIndex (0,7,9), true, (134477/1000000)⟩, ⟨areaIndex (7,8,9), true, (71127/500000)⟩, ⟨areaIndex (0,5,6), true, (104241/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (5,6,9), true, (112813/1000000)⟩, ⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (0,5,7), true, (117133/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 68, 15, 94, 87, 69, 33], ⟨areaIndex (3,4,6), true, (58401/500000)⟩⟩, ⟨.polynomial 25, [63, 94, 86, 13, 88, 74, 40], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩, ⟨.polynomial 26, [18, 7, 17, 88, 80, 67, 39], ⟨areaIndex (5,6,8), true, (134489/1000000)⟩⟩, ⟨.polynomial 27, [19, 55, 81, 67, 90, 56, 28], ⟨areaIndex (2,5,7), true, (14243/100000)⟩⟩, ⟨.polynomial 28, [63, 14, 60, 1, 62, 57, 32], ⟨areaIndex (6,7,9), true, (104767/1000000)⟩⟩, ⟨.polynomial 29, [25, 7, 92, 72, 96, 62, 35], ⟨areaIndex (2,7,8), true, (125311/1000000)⟩⟩, ⟨.polynomial 30, [68, 0, 91, 63, 93, 59, 45], ⟨areaIndex (7,8,9), true, (148033/1000000)⟩⟩, ⟨.polynomial 31, [115, 112, 6], ⟨areaIndex (0,3,4), true, (151401/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4), true, (151401/500000)⟩, ⟨areaIndex (7,8,9), true, (148033/1000000)⟩, ⟨areaIndex (2,7,8), true, (125311/1000000)⟩, ⟨areaIndex (6,7,9), true, (104767/1000000)⟩, ⟨areaIndex (2,5,7), true, (14243/100000)⟩, ⟨areaIndex (5,6,8), true, (134489/1000000)⟩, ⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (3,4,6), true, (58401/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [112, 15, 72], ⟨areaIndex (0,4,5), true, (303133/1000000)⟩⟩, ⟨.polynomial 33, [113, 10, 65], ⟨areaIndex (0,4,9), true, (320477/1000000)⟩⟩, ⟨.polynomial 34, [13, 107, 7], ⟨areaIndex (0,5,8), true, (33173/100000)⟩⟩, ⟨.polynomial 35, [108, 15, 62], ⟨areaIndex (0,8,9), true, (3763/12500)⟩⟩, ⟨.polynomial 36, [26, 8, 76], ⟨areaIndex (2,4,5), true, (416139/1000000)⟩⟩, ⟨.polynomial 37, [27, 50, 69], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 38, [100, 93, 19], ⟨areaIndex (2,5,9), true, (298813/1000000)⟩⟩, ⟨.polynomial 39, [96, 94, 10], ⟨areaIndex (2,7,9), true, (290767/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,7,9), true, (290767/1000000)⟩, ⟨areaIndex (2,5,9), true, (298813/1000000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (416139/1000000)⟩, ⟨areaIndex (0,8,9), true, (3763/12500)⟩, ⟨areaIndex (0,5,8), true, (33173/100000)⟩, ⟨areaIndex (0,4,9), true, (320477/1000000)⟩, ⟨areaIndex (0,4,5), true, (303133/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [28, 89, 80], ⟨areaIndex (3,4,5), true, (75541/250000)⟩⟩, ⟨.polynomial 41, [29, 15, 73], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩, ⟨.polynomial 42, [82, 79, 27], ⟨areaIndex (4,5,1), true, (149831/500000)⟩⟩, ⟨.polynomial 43, [80, 75, 19], ⟨areaIndex (4,1,9), true, (320469/1000000)⟩⟩, ⟨.polynomial 44, [79, 76, 15], ⟨areaIndex (4,6,9), true, (290767/1000000)⟩⟩, ⟨.polynomial 45, [78, 77, 14], ⟨areaIndex (4,8,9), true, (334033/1000000)⟩⟩, ⟨.polynomial 46, [7, 71], ⟨areaIndex (0,5,9), true, (97267/1000000)⟩⟩, ⟨.polynomial 47, [2, 49], ⟨areaIndex (4,1,6), true, (127169/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,1,6), true, (127169/1000000)⟩, ⟨areaIndex (0,5,9), true, (97267/1000000)⟩, ⟨areaIndex (4,8,9), true, (334033/1000000)⟩, ⟨areaIndex (4,6,9), true, (290767/1000000)⟩, ⟨areaIndex (4,1,9), true, (320469/1000000)⟩, ⟨areaIndex (4,5,1), true, (149831/500000)⟩, ⟨areaIndex (3,4,9), true, (11319/31250)⟩, ⟨areaIndex (3,4,5), true, (75541/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [113, 51], ⟨areaIndex (2,1,8), true, (112021/1000000)⟩⟩, ⟨.polynomial 49, [39, 48], ⟨areaIndex (2,7,8), true, (25707/200000)⟩⟩, ⟨.polynomial 50, [117, 12], ⟨areaIndex (2,3,7), true, (114603/1000000)⟩⟩, ⟨.polynomial 51, [92, 55], ⟨areaIndex (5,6,8), true, (147721/1000000)⟩⟩, ⟨.polynomial 52, [48], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 53, [10], ⟨areaIndex (3,4,1), false, (350169/500000)⟩⟩, ⟨.polynomial 54, [13], ⟨areaIndex (3,5,1), false, (174459/250000)⟩⟩, ⟨.polynomial 55, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (174459/250000)⟩, ⟨areaIndex (3,4,1), false, (350169/500000)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (5,6,8), true, (147721/1000000)⟩, ⟨areaIndex (2,3,7), true, (114603/1000000)⟩, ⟨areaIndex (2,7,8), true, (25707/200000)⟩, ⟨areaIndex (2,1,8), true, (112021/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.polynomial 57, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.polynomial 58, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [85, 54, 140, 146, 135, 118, 96], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [85, 122, 39, 147, 28, 56, 19], ⟨areaIndex (3,4,6), true, (39237/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [86, 123, 40, 148, 144, 10, 110], ⟨areaIndex (3,6,7), true, (121333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 7,8, true⟩, [87, 124, 41, 149, 134, 12, 91], ⟨areaIndex (6,7,8), true, (123437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [87, 120, 137, 150, 7, 80], ⟨areaIndex (2,3,6), false, (487539/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,6), false, (487539/1000000)⟩, ⟨areaIndex (6,7,8), true, (123437/1000000)⟩, ⟨areaIndex (3,6,7), true, (121333/1000000)⟩, ⟨areaIndex (3,4,6), true, (39237/250000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [86, 3, 145, 148, 142, 114, 21], ⟨areaIndex (5,1,6), true, (76311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [87, 4, 146, 149, 140, 111, 21], ⟨areaIndex (1,6,9), true, (138813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [86, 93, 46, 139, 156, 134, 133], ⟨areaIndex (2,3,6), true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [83, 111, 122, 0, 39, 116, 95], ⟨areaIndex (5,6,7), true, (3097/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [82, 20, 128, 63, 29, 106, 98], ⟨areaIndex (5,6,9), true, (122861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [82, 24, 124, 64, 157, 53, 144], ⟨areaIndex (0,1,6), true, (95393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [83, 102, 30, 60, 96, 93], ⟨areaIndex (0,2,7), false, (296303/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [84, 103, 31, 61, 159, 55, 146], ⟨areaIndex (0,1,7), true, (50241/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,7), true, (50241/500000)⟩, ⟨areaIndex (0,2,7), false, (296303/500000)⟩, ⟨areaIndex (0,1,6), true, (95393/1000000)⟩, ⟨areaIndex (5,6,9), true, (122861/1000000)⟩, ⟨areaIndex (5,6,7), true, (3097/31250)⟩, ⟨areaIndex (2,3,6), true, (22547/200000)⟩, ⟨areaIndex (1,6,9), true, (138813/1000000)⟩, ⟨areaIndex (5,1,6), true, (76311/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [85, 104, 32, 62, 86, 82], ⟨areaIndex (2,1,7), false, (359751/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [85, 8, 133, 135, 69, 32, 125], ⟨areaIndex (3,4,6), true, (160869/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [85, 5, 129, 136, 37, 137], ⟨areaIndex (2,4,6), true, (13711/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [86, 6, 130, 137, 67, 114, 29], ⟨areaIndex (4,6,8), true, (159459/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [3, 16, 133, 136, 37, 106, 104], ⟨areaIndex (5,6,9), true, (126773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [85, 117, 126, 65, 96, 95], ⟨areaIndex (2,3,7), false, (616293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [86, 118, 127, 66, 11, 3, 140], ⟨areaIndex (2,6,7), true, (25829/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [87, 119, 128, 67, 25, 24], ⟨areaIndex (3,1,7), false, (36667/62500)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,7), false, (36667/62500)⟩, ⟨areaIndex (2,6,7), true, (25829/250000)⟩, ⟨areaIndex (2,3,7), false, (616293/1000000)⟩, ⟨areaIndex (5,6,9), true, (126773/1000000)⟩, ⟨areaIndex (4,6,8), true, (159459/1000000)⟩, ⟨areaIndex (2,4,6), true, (13711/100000)⟩, ⟨areaIndex (3,4,6), true, (160869/1000000)⟩, ⟨areaIndex (2,1,7), false, (359751/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [88, 120, 129, 68, 130, 37], ⟨areaIndex (5,1,7), true, (117001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [89, 121, 130, 69, 127, 37, 111], ⟨areaIndex (1,7,9), true, (2497/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [28, 34, 130, 8, 28], ⟨areaIndex (3,4,6), false, (480169/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 23, 21, 131, 173, 171, 169], ⟨areaIndex (0,2,6), true, (30621/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [89, 3, 121, 124, 27, 26], ⟨areaIndex (5,7,9), false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [89, 114, 118, 125, 52, 50], ⟨areaIndex (0,5,7), true, (61329/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [90, 115, 119, 126, 52, 39, 50], ⟨areaIndex (0,7,9), true, (89881/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [91, 116, 120, 127, 150, 48, 141], ⟨areaIndex (2,7,9), true, (363007/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,7,9), true, (363007/1000000)⟩, ⟨areaIndex (0,7,9), true, (89881/500000)⟩, ⟨areaIndex (0,5,7), true, (61329/500000)⟩, ⟨areaIndex (5,7,9), false, (3262/15625)⟩, ⟨areaIndex (0,2,6), true, (30621/250000)⟩, ⟨areaIndex (3,4,6), false, (480169/1000000)⟩, ⟨areaIndex (1,7,9), true, (2497/15625)⟩, ⟨areaIndex (5,1,7), true, (117001/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [92, 117, 121, 128, 43, 11, 115], ⟨areaIndex (6,7,9), true, (68867/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [91, 7, 121, 126, 170, 19, 69], ⟨areaIndex (0,6,7), true, (96947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [92, 8, 122, 127, 86, 37, 157], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [93, 9, 123, 128, 105, 101], ⟨areaIndex (2,1,7), false, (171181/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [94, 10, 124, 129, 84, 43, 146], ⟨areaIndex (2,7,8), true, (17307/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [95, 11, 125, 130, 106, 75], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [96, 12, 126, 131, 146, 52], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [97, 13, 127, 132, 84, 49], ⟨areaIndex (4,7,8), true, (94497/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,7,8), true, (94497/1000000)⟩, ⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,7,8), true, (17307/125000)⟩, ⟨areaIndex (2,1,7), false, (171181/250000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩, ⟨areaIndex (0,6,7), true, (96947/1000000)⟩, ⟨areaIndex (6,7,9), true, (68867/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 1,8, true⟩, [98, 14, 128, 133, 99, 96], ⟨areaIndex (1,7,8), false, (621147/1000000)⟩⟩, ⟨.polynomial 59, [14, 33], ⟨areaIndex (2,3,4), false, (326021/500000)⟩⟩, ⟨.polynomial 60, [161, 99], ⟨areaIndex (2,8,9), true, (156643/500000)⟩⟩, ⟨.polynomial 61, [15, 180, 24], ⟨areaIndex (0,2,4), true, (176297/500000)⟩⟩, ⟨.polynomial 62, [16, 10, 21], ⟨areaIndex (0,2,7), true, (322747/1000000)⟩⟩, ⟨.polynomial 63, [185, 182, 27], ⟨areaIndex (0,3,4), true, (346869/1000000)⟩⟩, ⟨.polynomial 64, [186, 12, 40], ⟨areaIndex (0,3,7), true, (3891/12500)⟩⟩, ⟨.polynomial 65, [183, 17, 143], ⟨areaIndex (0,4,5), true, (154329/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,5), true, (154329/500000)⟩, ⟨areaIndex (0,3,7), true, (3891/12500)⟩, ⟨areaIndex (0,3,4), true, (346869/1000000)⟩, ⟨areaIndex (0,2,7), true, (322747/1000000)⟩, ⟨areaIndex (0,2,4), true, (176297/500000)⟩, ⟨areaIndex (2,8,9), true, (156643/500000)⟩, ⟨areaIndex (2,3,4), false, (326021/500000)⟩, ⟨areaIndex (1,7,8), false, (621147/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [185, 177, 28], ⟨areaIndex (0,4,8), true, (345459/1000000)⟩⟩, ⟨.polynomial 67, [185, 18, 137], ⟨areaIndex (0,4,9), true, (182881/500000)⟩⟩, ⟨.polynomial 68, [85, 179, 54], ⟨areaIndex (0,5,8), true, (172481/500000)⟩⟩, ⟨.polynomial 69, [17, 180, 44], ⟨areaIndex (0,7,8), true, (39173/125000)⟩⟩, ⟨.polynomial 70, [41, 163, 152], ⟨areaIndex (2,3,9), true, (59747/200000)⟩⟩, ⟨.polynomial 71, [171, 169, 44], ⟨areaIndex (2,5,1), true, (169311/500000)⟩⟩, ⟨.polynomial 72, [172, 165, 33], ⟨areaIndex (2,5,9), true, (312773/1000000)⟩⟩, ⟨.polynomial 73, [171, 32, 51], ⟨areaIndex (2,1,7), true, (62877/200000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,7), true, (62877/200000)⟩, ⟨areaIndex (2,5,9), true, (312773/1000000)⟩, ⟨areaIndex (2,5,1), true, (169311/500000)⟩, ⟨areaIndex (2,3,9), true, (59747/200000)⟩, ⟨areaIndex (0,7,8), true, (39173/125000)⟩, ⟨areaIndex (0,5,8), true, (172481/500000)⟩, ⟨areaIndex (0,4,9), true, (182881/500000)⟩, ⟨areaIndex (0,4,8), true, (345459/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [17, 161, 152], ⟨areaIndex (3,4,5), true, (313099/1000000)⟩⟩, ⟨.polynomial 75, [18, 87, 145], ⟨areaIndex (3,4,9), true, (373143/1000000)⟩⟩, ⟨.polynomial 76, [162, 158, 48], ⟨areaIndex (3,1,9), true, (324813/1000000)⟩⟩, ⟨.polynomial 77, [155, 152, 34], ⟨areaIndex (4,5,1), true, (303001/1000000)⟩⟩, ⟨.polynomial 78, [156, 151, 48], ⟨areaIndex (4,5,6), true, (17819/62500)⟩⟩, ⟨.polynomial 0, [157, 21, 146], ⟨areaIndex (4,5,8), true, (280497/1000000)⟩⟩, ⟨.polynomial 79, [155, 150, 36], ⟨areaIndex (4,1,9), true, (21613/62500)⟩⟩, ⟨.polynomial 80, [154, 151, 30], ⟨areaIndex (4,6,9), true, (161867/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,6,9), true, (161867/500000)⟩, ⟨areaIndex (4,1,9), true, (21613/62500)⟩, ⟨areaIndex (4,5,8), true, (280497/1000000)⟩, ⟨areaIndex (4,5,6), true, (17819/62500)⟩, ⟨areaIndex (4,5,1), true, (303001/1000000)⟩, ⟨areaIndex (3,1,9), true, (324813/1000000)⟩, ⟨areaIndex (3,4,9), true, (373143/1000000)⟩, ⟨areaIndex (3,4,5), true, (313099/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [24, 152, 89], ⟨areaIndex (4,8,9), true, (33553/100000)⟩⟩, ⟨.polynomial 1, [21, 103, 209, 184, 135], ⟨areaIndex (0,2,9), true, (947/8000)⟩⟩, ⟨.polynomial 3, [190, 185, 13, 114, 131], ⟨areaIndex (2,3,4), true, (55771/500000)⟩⟩, ⟨.polynomial 82, [191, 9, 14, 174, 25], ⟨areaIndex (3,8,9), true, (95829/1000000)⟩⟩, ⟨.polynomial 83, [11, 171, 175, 174, 70], ⟨areaIndex (3,5,8), true, (97939/1000000)⟩⟩, ⟨.polynomial 84, [2, 7, 88, 176, 133], ⟨areaIndex (2,4,8), true, (121599/1000000)⟩⟩, ⟨.polynomial 10, [178, 8, 177, 10, 134], ⟨areaIndex (4,1,8), true, (255797/1000000)⟩⟩, ⟨.polynomial 11, [179, 159, 13, 164, 129], ⟨areaIndex (3,4,7), true, (64433/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,7), true, (64433/500000)⟩, ⟨areaIndex (4,1,8), true, (255797/1000000)⟩, ⟨areaIndex (2,4,8), true, (121599/1000000)⟩, ⟨areaIndex (3,5,8), true, (97939/1000000)⟩, ⟨areaIndex (3,8,9), true, (95829/1000000)⟩, ⟨areaIndex (2,3,4), true, (55771/500000)⟩, ⟨areaIndex (0,2,9), true, (947/8000)⟩, ⟨areaIndex (4,8,9), true, (33553/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [165, 7, 1, 160, 130], ⟨areaIndex (4,7,8), true, (11943/125000)⟩⟩, ⟨.polynomial 15, [217, 10, 204, 194, 139], ⟨areaIndex (0,4,1), true, (126531/1000000)⟩⟩, ⟨.polynomial 17, [8, 11, 205, 193, 151], ⟨areaIndex (2,1,9), true, (31417/250000)⟩⟩, ⟨.polynomial 18, [193, 25, 186, 27, 20, 212, 157], ⟨areaIndex (5,6,9), true, (2079/15625)⟩⟩, ⟨.polynomial 20, [19, 62, 16, 216, 182, 213, 78], ⟨areaIndex (0,5,6), true, (69623/500000)⟩⟩, ⟨.polynomial 86, [14, 217, 18, 214, 19, 63, 79], ⟨areaIndex (0,6,9), true, (139879/1000000)⟩⟩, ⟨.polynomial 87, [97, 182, 17, 81, 196, 186, 79], ⟨areaIndex (2,4,6), true, (154199/1000000)⟩⟩, ⟨.polynomial 25, [173, 44, 24, 7, 198, 184, 150], ⟨areaIndex (3,7,9), true, (33939/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,7,9), true, (33939/200000)⟩, ⟨areaIndex (2,4,6), true, (154199/1000000)⟩, ⟨areaIndex (0,6,9), true, (139879/1000000)⟩, ⟨areaIndex (0,5,6), true, (69623/500000)⟩, ⟨areaIndex (5,6,9), true, (2079/15625)⟩, ⟨areaIndex (2,1,9), true, (31417/250000)⟩, ⟨areaIndex (0,4,1), true, (126531/1000000)⟩, ⟨areaIndex (4,7,8), true, (11943/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [181, 17, 12, 88, 180, 9, 82], ⟨areaIndex (6,8,9), true, (97289/1000000)⟩⟩, ⟨.polynomial 89, [166, 31, 29, 175, 30, 169, 138], ⟨areaIndex (0,5,7), true, (67267/500000)⟩⟩, ⟨.polynomial 90, [28, 170, 26, 176, 110, 19, 151], ⟨areaIndex (5,1,7), true, (3137/25000)⟩⟩, ⟨.polynomial 26, [13, 7, 18, 201, 40, 22, 152], ⟨areaIndex (5,6,8), true, (31193/200000)⟩⟩, ⟨.polynomial 27, [14, 168, 41, 180, 203, 169, 141], ⟨areaIndex (2,5,7), true, (74149/500000)⟩⟩, ⟨.polynomial 30, [179, 48, 30, 12, 204, 170, 156], ⟨areaIndex (7,8,9), true, (15551/100000)⟩⟩, ⟨.polynomial 91, [58, 223, 7], ⟨areaIndex (0,2,4), true, (369683/1000000)⟩⟩, ⟨.polynomial 32, [223, 5, 183], ⟨areaIndex (0,4,5), true, (160267/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,5), true, (160267/500000)⟩, ⟨areaIndex (0,2,4), true, (369683/1000000)⟩, ⟨areaIndex (7,8,9), true, (15551/100000)⟩, ⟨areaIndex (2,5,7), true, (74149/500000)⟩, ⟨areaIndex (5,6,8), true, (31193/200000)⟩, ⟨areaIndex (5,1,7), true, (3137/25000)⟩, ⟨areaIndex (0,5,7), true, (67267/500000)⟩, ⟨areaIndex (6,8,9), true, (97289/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [11, 217, 4], ⟨areaIndex (0,5,8), true, (388211/1000000)⟩⟩, ⟨.polynomial 35, [218, 11, 8], ⟨areaIndex (0,8,9), true, (41271/125000)⟩⟩, ⟨.polynomial 36, [136, 5, 186], ⟨areaIndex (2,4,5), true, (422007/1000000)⟩⟩, ⟨.polynomial 38, [209, 202, 15], ⟨areaIndex (2,5,9), true, (19941/62500)⟩⟩, ⟨.polynomial 92, [7, 54, 63], ⟨areaIndex (2,5,9), false, (127151/200000)⟩⟩, ⟨.polynomial 40, [21, 198, 189], ⟨areaIndex (3,4,5), true, (157433/500000)⟩⟩, ⟨.polynomial 41, [22, 14, 182], ⟨areaIndex (3,4,9), true, (391561/1000000)⟩⟩, ⟨.polynomial 42, [191, 188, 12], ⟨areaIndex (4,5,1), true, (7787/25000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,1), true, (7787/25000)⟩, ⟨areaIndex (3,4,9), true, (391561/1000000)⟩, ⟨areaIndex (3,4,5), true, (157433/500000)⟩, ⟨areaIndex (2,5,9), false, (127151/200000)⟩, ⟨areaIndex (2,5,9), true, (19941/62500)⟩, ⟨areaIndex (2,4,5), true, (422007/1000000)⟩, ⟨areaIndex (0,8,9), true, (41271/125000)⟩, ⟨areaIndex (0,5,8), true, (388211/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 93, [192, 23, 181], ⟨areaIndex (4,5,8), true, (35193/125000)⟩⟩, ⟨.polynomial 45, [24, 185, 11], ⟨areaIndex (4,8,9), true, (172027/500000)⟩⟩, ⟨.polynomial 46, [6, 179], ⟨areaIndex (0,5,9), true, (6491/62500)⟩⟩, ⟨.polynomial 94, [54, 61], ⟨areaIndex (0,2,9), true, (141249/1000000)⟩⟩, ⟨.polynomial 47, [36, 158], ⟨areaIndex (4,1,6), true, (141587/1000000)⟩⟩, ⟨.polynomial 95, [45, 60], ⟨areaIndex (2,1,8), true, (15437/125000)⟩⟩, ⟨.polynomial 96, [38, 159], ⟨areaIndex (6,8,9), true, (49851/500000)⟩⟩, ⟨.polynomial 52, [36], ⟨areaIndex (2,3,1), true, (55771/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,1), true, (55771/500000)⟩, ⟨areaIndex (6,8,9), true, (49851/500000)⟩, ⟨areaIndex (2,1,8), true, (15437/125000)⟩, ⟨areaIndex (4,1,6), true, (141587/1000000)⟩, ⟨areaIndex (0,2,9), true, (141249/1000000)⟩, ⟨areaIndex (0,5,9), true, (6491/62500)⟩, ⟨areaIndex (4,8,9), true, (172027/500000)⟩, ⟨areaIndex (4,5,8), true, (35193/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [8], ⟨areaIndex (3,4,1), false, (17213/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [187, 26, 242, 77, 239, 51, 9], ⟨areaIndex (5,1,6), true, (20611/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [188, 27, 243, 78, 90, 50, 199], ⟨areaIndex (1,6,7), true, (12451/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [188, 225, 30, 79, 61, 40, 13], ⟨areaIndex (3,4,6), true, (22419/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [189, 226, 31, 80, 61, 73, 213], ⟨areaIndex (3,6,7), true, (130217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [190, 227, 32, 81, 60, 39, 12], ⟨areaIndex (4,6,8), true, (180163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 7,8, true⟩, [191, 228, 33, 82, 58, 73, 195], ⟨areaIndex (6,7,8), true, (131877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [96, 88, 77, 83, 111, 89], ⟨areaIndex (2,3,6), false, (451437/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,6), false, (451437/1000000)⟩, ⟨areaIndex (6,7,8), true, (131877/1000000)⟩, ⟨areaIndex (4,6,8), true, (180163/1000000)⟩, ⟨areaIndex (3,6,7), true, (130217/1000000)⟩, ⟨areaIndex (3,4,6), true, (22419/125000)⟩, ⟨areaIndex (1,6,7), true, (12451/100000)⟩, ⟨areaIndex (5,1,6), true, (20611/125000)⟩, ⟨areaIndex (3,4,1), false, (17213/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [190, 4, 249, 252, 243, 53, 49], ⟨areaIndex (1,6,9), true, (146697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [189, 10, 35, 242, 259, 237, 60], ⟨areaIndex (2,3,6), true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [186, 214, 225, 0, 29, 219, 198], ⟨areaIndex (5,6,7), true, (99829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [184, 51, 226, 36, 259, 41, 246], ⟨areaIndex (0,1,6), true, (96557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [185, 204, 84, 162, 260, 42, 247], ⟨areaIndex (0,1,7), true, (106887/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [24, 41, 228, 235, 26, 236], ⟨areaIndex (2,4,6), true, (40813/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [25, 42, 229, 236, 51, 24, 23], ⟨areaIndex (3,4,6), true, (91123/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [26, 43, 230, 237, 243, 50, 51], ⟨areaIndex (3,6,8), true, (11767/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,6,8), true, (11767/125000)⟩, ⟨areaIndex (3,4,6), true, (91123/500000)⟩, ⟨areaIndex (2,4,6), true, (40813/250000)⟩, ⟨areaIndex (0,1,7), true, (106887/1000000)⟩, ⟨areaIndex (0,1,6), true, (96557/1000000)⟩, ⟨areaIndex (5,6,7), true, (99829/1000000)⟩, ⟨areaIndex (2,3,6), true, (114829/1000000)⟩, ⟨areaIndex (1,6,9), true, (146697/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [84, 13, 97, 236, 28, 206, 204], ⟨areaIndex (5,6,9), true, (26821/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [185, 217, 226, 49, 7, 3, 239], ⟨areaIndex (2,6,7), true, (53939/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [186, 218, 227, 50, 63, 59, 208], ⟨areaIndex (1,7,9), true, (34261/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 22, 227, 4, 269, 36, 267], ⟨areaIndex (0,2,6), true, (32593/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 23, 228, 5, 19], ⟨areaIndex (3,4,6), false, (453933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [185, 210, 52, 221, 37, 36], ⟨areaIndex (0,5,7), true, (34233/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [186, 211, 53, 222, 76, 27, 36], ⟨areaIndex (0,7,9), true, (198181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [187, 212, 54, 223, 246, 35, 84], ⟨areaIndex (2,7,9), true, (193993/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,7,9), true, (193993/500000)⟩, ⟨areaIndex (0,7,9), true, (198181/1000000)⟩, ⟨areaIndex (0,5,7), true, (34233/250000)⟩, ⟨areaIndex (3,4,6), false, (453933/1000000)⟩, ⟨areaIndex (0,2,6), true, (32593/250000)⟩, ⟨areaIndex (1,7,9), true, (34261/200000)⟩, ⟨areaIndex (2,6,7), true, (53939/500000)⟩, ⟨areaIndex (5,6,9), true, (26821/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [188, 213, 55, 224, 64, 7, 25], ⟨areaIndex (6,7,9), true, (74907/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [187, 6, 217, 222, 266, 13, 51], ⟨areaIndex (0,6,7), true, (101149/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [188, 7, 218, 223, 63, 26, 77], ⟨areaIndex (2,3,7), true, (141787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [189, 8, 219, 224, 61, 29, 88], ⟨areaIndex (2,7,8), true, (152877/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [190, 9, 220, 225, 201, 57], ⟨areaIndex (2,7,9), false, (572949/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [191, 10, 221, 226, 241, 38], ⟨areaIndex (3,4,7), true, (65921/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [192, 11, 222, 227, 63, 36], ⟨areaIndex (4,7,8), true, (96921/1000000)⟩⟩, ⟨.polynomial 59, [10, 23], ⟨areaIndex (2,3,4), false, (600499/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,4), false, (600499/1000000)⟩, ⟨areaIndex (4,7,8), true, (96921/1000000)⟩, ⟨areaIndex (3,4,7), true, (65921/500000)⟩, ⟨areaIndex (2,7,9), false, (572949/1000000)⟩, ⟨areaIndex (2,7,8), true, (152877/1000000)⟩, ⟨areaIndex (2,3,7), true, (141787/1000000)⟩, ⟨areaIndex (0,6,7), true, (101149/1000000)⟩, ⟨areaIndex (6,7,9), true, (74907/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [12, 6, 14], ⟨areaIndex (0,2,7), true, (339399/1000000)⟩⟩, ⟨.polynomial 63, [277, 274, 18], ⟨areaIndex (0,3,4), true, (184123/500000)⟩⟩, ⟨.polynomial 64, [278, 8, 29], ⟨areaIndex (0,3,7), true, (162183/500000)⟩⟩, ⟨.polynomial 65, [275, 13, 235], ⟨areaIndex (0,4,5), true, (80733/250000)⟩⟩, ⟨.polynomial 66, [277, 269, 30], ⟨areaIndex (0,4,8), true, (366163/1000000)⟩⟩, ⟨.polynomial 67, [277, 14, 229], ⟨areaIndex (0,4,9), true, (384181/1000000)⟩⟩, ⟨.polynomial 69, [12, 271, 31], ⟨areaIndex (0,7,8), true, (163013/500000)⟩⟩, ⟨.polynomial 70, [29, 254, 243], ⟨areaIndex (2,3,9), true, (300829/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,9), true, (300829/1000000)⟩, ⟨areaIndex (0,7,8), true, (163013/500000)⟩, ⟨areaIndex (0,4,9), true, (384181/1000000)⟩, ⟨areaIndex (0,4,8), true, (366163/1000000)⟩, ⟨areaIndex (0,4,5), true, (80733/250000)⟩, ⟨areaIndex (0,3,7), true, (162183/500000)⟩, ⟨areaIndex (0,3,4), true, (184123/500000)⟩, ⟨areaIndex (0,2,7), true, (339399/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [262, 260, 38], ⟨areaIndex (2,5,1), true, (43861/125000)⟩⟩, ⟨.polynomial 72, [263, 256, 24], ⟨areaIndex (2,5,9), true, (64021/200000)⟩⟩, ⟨.polynomial 73, [262, 24, 39], ⟨areaIndex (2,1,7), true, (81347/250000)⟩⟩, ⟨.polynomial 74, [13, 252, 243], ⟨areaIndex (3,4,5), true, (158921/500000)⟩⟩, ⟨.polynomial 75, [14, 68, 236], ⟨areaIndex (3,4,9), true, (394537/1000000)⟩⟩, ⟨.polynomial 76, [253, 249, 36], ⟨areaIndex (3,1,9), true, (332697/1000000)⟩⟩, ⟨.polynomial 78, [246, 241, 35], ⟨areaIndex (4,5,6), true, (285829/1000000)⟩⟩, ⟨.polynomial 0, [247, 16, 236], ⟨areaIndex (4,5,8), true, (282921/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,5,8), true, (282921/1000000)⟩, ⟨areaIndex (4,5,6), true, (285829/1000000)⟩, ⟨areaIndex (3,1,9), true, (332697/1000000)⟩, ⟨areaIndex (3,4,9), true, (394537/1000000)⟩, ⟨areaIndex (3,4,5), true, (158921/500000)⟩, ⟨areaIndex (2,1,7), true, (81347/250000)⟩, ⟨areaIndex (2,5,9), true, (64021/200000)⟩, ⟨areaIndex (2,5,1), true, (43861/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [245, 240, 29], ⟨areaIndex (4,1,9), true, (71461/200000)⟩⟩, ⟨.polynomial 80, [244, 241, 24], ⟨areaIndex (4,6,9), true, (167907/500000)⟩⟩, ⟨.polynomial 81, [19, 242, 68], ⟨areaIndex (4,8,9), true, (345431/1000000)⟩⟩, ⟨.polynomial 3, [279, 274, 11, 85, 220], ⟨areaIndex (2,3,4), true, (115371/1000000)⟩⟩, ⟨.polynomial 82, [280, 7, 12, 263, 20], ⟨areaIndex (3,8,9), true, (26923/250000)⟩⟩, ⟨.polynomial 84, [1, 5, 66, 264, 221], ⟨areaIndex (2,4,8), true, (124899/1000000)⟩⟩, ⟨.polynomial 10, [266, 6, 265, 62, 222], ⟨areaIndex (4,1,8), true, (129477/500000)⟩⟩, ⟨.polynomial 11, [267, 247, 10, 252, 217], ⟨areaIndex (3,4,7), true, (132323/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,4,7), true, (132323/1000000)⟩, ⟨areaIndex (4,1,8), true, (129477/500000)⟩, ⟨areaIndex (2,4,8), true, (124899/1000000)⟩, ⟨areaIndex (3,8,9), true, (26923/250000)⟩, ⟨areaIndex (2,3,4), true, (115371/1000000)⟩, ⟨areaIndex (4,8,9), true, (345431/1000000)⟩, ⟨areaIndex (4,6,9), true, (167907/500000)⟩, ⟨areaIndex (4,1,9), true, (71461/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 85, [253, 5, 1, 248, 218], ⟨areaIndex (4,7,8), true, (97653/1000000)⟩⟩, ⟨.polynomial 15, [305, 8, 292, 282, 227], ⟨areaIndex (0,4,1), true, (6421/50000)⟩⟩, ⟨.polynomial 97, [42, 8, 262, 52, 37], ⟨areaIndex (6,8,9), true, (106551/1000000)⟩⟩, ⟨.polynomial 17, [63, 10, 294, 282, 240], ⟨areaIndex (2,1,9), true, (137027/1000000)⟩⟩, ⟨.polynomial 98, [20, 258, 18, 15, 233], ⟨areaIndex (3,5,9), true, (22001/125000)⟩⟩, ⟨.polynomial 99, [1, 253, 37, 12, 234], ⟨areaIndex (1,7,9), true, (86351/500000)⟩⟩, ⟨.polynomial 18, [284, 24, 277, 26, 20, 303, 248], ⟨areaIndex (5,6,9), true, (138451/1000000)⟩⟩, ⟨.polynomial 20, [19, 51, 71, 307, 273, 304, 62], ⟨areaIndex (0,5,6), true, (5759/40000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,6), true, (5759/40000)⟩, ⟨areaIndex (5,6,9), true, (138451/1000000)⟩, ⟨areaIndex (1,7,9), true, (86351/500000)⟩, ⟨areaIndex (3,5,9), true, (22001/125000)⟩, ⟨areaIndex (2,1,9), true, (137027/1000000)⟩, ⟨areaIndex (6,8,9), true, (106551/1000000)⟩, ⟨areaIndex (0,4,1), true, (6421/50000)⟩, ⟨areaIndex (4,7,8), true, (97653/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 86, [15, 308, 18, 305, 19, 52, 63], ⟨areaIndex (0,6,9), true, (148529/1000000)⟩⟩, ⟨.polynomial 25, [263, 38, 23, 9, 288, 274, 240], ⟨areaIndex (3,7,9), true, (43509/250000)⟩⟩, ⟨.polynomial 89, [255, 28, 27, 264, 81, 258, 227], ⟨areaIndex (0,5,7), true, (18037/125000)⟩⟩, ⟨.polynomial 90, [26, 259, 24, 265, 86, 18, 240], ⟨areaIndex (5,1,7), true, (13221/100000)⟩⟩, ⟨.polynomial 100, [16, 5, 23, 290, 28, 21, 241], ⟨areaIndex (3,5,6), true, (158187/1000000)⟩⟩, ⟨.polynomial 26, [15, 6, 18, 291, 130, 22, 242], ⟨areaIndex (5,6,8), true, (9909/62500)⟩⟩, ⟨.polynomial 27, [16, 258, 131, 270, 293, 259, 231], ⟨areaIndex (2,5,7), true, (37183/250000)⟩⟩, ⟨.polynomial 30, [269, 43, 29, 14, 294, 260, 246], ⟨areaIndex (7,8,9), true, (159447/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (7,8,9), true, (159447/1000000)⟩, ⟨areaIndex (2,5,7), true, (37183/250000)⟩, ⟨areaIndex (5,6,8), true, (9909/62500)⟩, ⟨areaIndex (3,5,6), true, (158187/1000000)⟩, ⟨areaIndex (5,1,7), true, (13221/100000)⟩, ⟨areaIndex (0,5,7), true, (18037/125000)⟩, ⟨areaIndex (3,7,9), true, (43509/250000)⟩, ⟨areaIndex (0,6,9), true, (148529/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [312, 5, 272], ⟨areaIndex (0,4,5), true, (41287/125000)⟩⟩, ⟨.polynomial 34, [9, 306, 3], ⟨areaIndex (0,5,8), true, (395519/1000000)⟩⟩, ⟨.polynomial 35, [307, 9, 15], ⟨areaIndex (0,8,9), true, (4351/12500)⟩⟩, ⟨.polynomial 36, [225, 4, 275], ⟨areaIndex (2,4,5), true, (422441/1000000)⟩⟩, ⟨.polynomial 38, [298, 291, 13], ⟨areaIndex (2,5,9), true, (324451/1000000)⟩⟩, ⟨.polynomial 92, [6, 48, 152], ⟨areaIndex (2,5,9), false, (126597/200000)⟩⟩, ⟨.polynomial 40, [22, 287, 278], ⟨areaIndex (3,4,5), true, (318323/1000000)⟩⟩, ⟨.polynomial 41, [23, 13, 271], ⟨areaIndex (3,4,9), true, (399359/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,9), true, (399359/1000000)⟩, ⟨areaIndex (3,4,5), true, (318323/1000000)⟩, ⟨areaIndex (2,5,9), false, (126597/200000)⟩, ⟨areaIndex (2,5,9), true, (324451/1000000)⟩, ⟨areaIndex (2,4,5), true, (422441/1000000)⟩, ⟨areaIndex (0,8,9), true, (4351/12500)⟩, ⟨areaIndex (0,5,8), true, (395519/1000000)⟩, ⟨areaIndex (0,4,5), true, (41287/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 42, [280, 277, 12], ⟨areaIndex (4,5,1), true, (31821/100000)⟩⟩, ⟨.polynomial 93, [281, 24, 270], ⟨areaIndex (4,5,8), true, (283653/1000000)⟩⟩, ⟨.polynomial 43, [279, 274, 20], ⟨areaIndex (4,1,9), true, (179351/500000)⟩⟩, ⟨.polynomial 45, [26, 275, 11], ⟨areaIndex (4,8,9), true, (3501/10000)⟩⟩, ⟨.polynomial 101, [64, 188], ⟨areaIndex (0,3,6), true, (98639/1000000)⟩⟩, ⟨.polynomial 46, [8, 270], ⟨areaIndex (0,5,9), true, (105613/1000000)⟩⟩, ⟨.polynomial 102, [66, 187], ⟨areaIndex (2,1,6), true, (98639/1000000)⟩⟩, ⟨.polynomial 94, [54, 58], ⟨areaIndex (0,2,9), true, (2333/15625)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,2,9), true, (2333/15625)⟩, ⟨areaIndex (2,1,6), true, (98639/1000000)⟩, ⟨areaIndex (0,5,9), true, (105613/1000000)⟩, ⟨areaIndex (0,3,6), true, (98639/1000000)⟩, ⟨areaIndex (4,8,9), true, (3501/10000)⟩, ⟨areaIndex (4,1,9), true, (179351/500000)⟩, ⟨areaIndex (4,5,8), true, (283653/1000000)⟩, ⟨areaIndex (4,5,1), true, (31821/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [38, 250], ⟨areaIndex (4,1,6), true, (146871/1000000)⟩⟩, ⟨.polynomial 95, [46, 152], ⟨areaIndex (2,1,8), true, (63909/500000)⟩⟩, ⟨.polynomial 52, [38], ⟨areaIndex (2,3,1), true, (115371/1000000)⟩⟩, ⟨.polynomial 53, [10], ⟨areaIndex (3,4,1), false, (68179/100000)⟩⟩, ⟨.polynomial 54, [13], ⟨areaIndex (3,5,1), false, (681677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [279, 79, 334, 73, 197, 61], ⟨areaIndex (2,3,6), false, (436399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [280, 80, 335, 74, 332, 53, 13], ⟨areaIndex (5,1,6), true, (170311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [281, 81, 336, 75, 82, 52, 292], ⟨areaIndex (1,6,7), true, (127607/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,6,7), true, (127607/1000000)⟩, ⟨areaIndex (5,1,6), true, (170311/1000000)⟩, ⟨areaIndex (2,3,6), false, (436399/1000000)⟩, ⟨areaIndex (3,5,1), false, (681677/1000000)⟩, ⟨areaIndex (3,4,1), false, (68179/100000)⟩, ⟨areaIndex (2,3,1), true, (115371/1000000)⟩, ⟨areaIndex (2,1,8), true, (63909/500000)⟩, ⟨areaIndex (4,1,6), true, (146871/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [281, 318, 32, 76, 62, 44, 17], ⟨areaIndex (3,4,6), true, (939/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [282, 319, 33, 77, 62, 70, 306], ⟨areaIndex (3,6,7), true, (134363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [283, 320, 34, 78, 61, 44, 16], ⟨areaIndex (4,6,8), true, (46853/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 7,8, true⟩, [284, 321, 35, 79, 60, 71, 288], ⟨areaIndex (6,7,8), true, (136901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [282, 3, 341, 15, 335, 54, 17], ⟨areaIndex (1,6,9), true, (2356/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [281, 42, 36, 334, 351, 329, 61], ⟨areaIndex (2,3,6), true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [278, 306, 317, 0, 31, 311, 290], ⟨areaIndex (5,6,7), true, (99883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [276, 53, 318, 89, 351, 45, 338], ⟨areaIndex (0,1,6), true, (48379/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,1,6), true, (48379/500000)⟩, ⟨areaIndex (5,6,7), true, (99883/1000000)⟩, ⟨areaIndex (2,3,6), true, (115051/1000000)⟩, ⟨areaIndex (1,6,9), true, (2356/15625)⟩, ⟨areaIndex (6,7,8), true, (136901/1000000)⟩, ⟨areaIndex (4,6,8), true, (46853/250000)⟩, ⟨areaIndex (3,6,7), true, (134363/1000000)⟩, ⟨areaIndex (3,4,6), true, (939/5000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [277, 296, 80, 254, 352, 46, 339], ⟨areaIndex (0,1,7), true, (54339/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [278, 297, 81, 255, 333, 316, 52], ⟨areaIndex (3,7,8), true, (96029/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [28, 43, 321, 328, 30, 329], ⟨areaIndex (2,4,6), true, (16403/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [78, 82, 322, 89, 335, 1, 54], ⟨areaIndex (3,6,8), true, (96257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [276, 308, 317, 52, 6, 1, 330], ⟨areaIndex (2,6,7), true, (2701/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [277, 309, 318, 53, 17, 16], ⟨areaIndex (3,1,7), false, (1429/2500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [278, 310, 319, 54, 64, 27, 300], ⟨areaIndex (1,7,9), true, (174663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 22, 319, 14, 19], ⟨areaIndex (3,4,6), false, (441919/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,6), false, (441919/1000000)⟩, ⟨areaIndex (1,7,9), true, (174663/1000000)⟩, ⟨areaIndex (3,1,7), false, (1429/2500)⟩, ⟨areaIndex (2,6,7), true, (2701/25000)⟩, ⟨areaIndex (3,6,8), true, (96257/1000000)⟩, ⟨areaIndex (2,4,6), true, (16403/100000)⟩, ⟨areaIndex (3,7,8), true, (96029/1000000)⟩, ⟨areaIndex (0,1,7), true, (54339/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 17, 320, 43, 20, 31], ⟨areaIndex (4,1,6), false, (387149/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 17, 15, 321, 363, 361, 80], ⟨areaIndex (0,2,6), true, (133089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [278, 303, 57, 314, 76, 28, 39], ⟨areaIndex (0,7,9), true, (206279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [279, 304, 58, 315, 338, 38, 176], ⟨areaIndex (2,7,9), true, (194553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [280, 305, 59, 316, 36, 55, 63], ⟨areaIndex (3,7,9), true, (88951/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [281, 306, 60, 317, 67, 54, 58], ⟨areaIndex (6,7,9), true, (157317/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [280, 7, 310, 315, 359, 14, 53], ⟨areaIndex (0,6,7), true, (102579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [281, 8, 311, 316, 67, 28, 79], ⟨areaIndex (2,3,7), true, (18167/125000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,7), true, (18167/125000)⟩, ⟨areaIndex (0,6,7), true, (102579/1000000)⟩, ⟨areaIndex (6,7,9), true, (157317/1000000)⟩, ⟨areaIndex (3,7,9), true, (88951/500000)⟩, ⟨areaIndex (2,7,9), true, (194553/500000)⟩, ⟨areaIndex (0,7,9), true, (206279/1000000)⟩, ⟨areaIndex (0,2,6), true, (133089/1000000)⟩, ⟨areaIndex (4,1,6), false, (387149/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [282, 9, 312, 317, 66, 30, 181], ⟨areaIndex (2,7,8), true, (155809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [283, 10, 313, 318, 294, 61], ⟨areaIndex (2,7,9), false, (285557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [284, 11, 314, 319, 334, 42], ⟨areaIndex (3,4,7), true, (66551/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [285, 12, 315, 320, 68, 39], ⟨areaIndex (4,7,8), true, (12301/125000)⟩⟩, ⟨.polynomial 59, [12, 30], ⟨areaIndex (2,3,4), false, (115677/200000)⟩⟩, ⟨.polynomial 62, [11, 6, 16], ⟨areaIndex (0,2,7), true, (85927/250000)⟩⟩, ⟨.polynomial 63, [41, 367, 29], ⟨areaIndex (0,3,4), true, (379439/1000000)⟩⟩, ⟨.polynomial 64, [42, 8, 29], ⟨areaIndex (0,3,7), true, (335581/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,7), true, (335581/1000000)⟩, ⟨areaIndex (0,3,4), true, (379439/1000000)⟩, ⟨areaIndex (0,2,7), true, (85927/250000)⟩, ⟨areaIndex (2,3,4), false, (115677/200000)⟩, ⟨areaIndex (4,7,8), true, (12301/125000)⟩, ⟨areaIndex (3,4,7), true, (66551/500000)⟩, ⟨areaIndex (2,7,9), false, (285557/500000)⟩, ⟨areaIndex (2,7,8), true, (155809/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [369, 361, 29], ⟨areaIndex (0,4,8), true, (93353/250000)⟩⟩, ⟨.polynomial 67, [369, 14, 321], ⟨areaIndex (0,4,9), true, (392279/1000000)⟩⟩, ⟨.polynomial 69, [11, 363, 30], ⟨areaIndex (0,7,8), true, (1039/3125)⟩⟩, ⟨.polynomial 70, [29, 346, 335], ⟨areaIndex (2,3,9), true, (301051/1000000)⟩⟩, ⟨.polynomial 71, [354, 45, 37], ⟨areaIndex (2,5,1), true, (7239/20000)⟩⟩, ⟨.polynomial 73, [46, 24, 37], ⟨areaIndex (2,1,7), true, (167143/500000)⟩⟩, ⟨.polynomial 74, [11, 343, 334], ⟨areaIndex (3,4,5), true, (159551/500000)⟩⟩, ⟨.polynomial 103, [38, 343, 46], ⟨areaIndex (3,4,1), true, (427671/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,1), true, (427671/1000000)⟩, ⟨areaIndex (3,4,5), true, (159551/500000)⟩, ⟨areaIndex (2,1,7), true, (167143/500000)⟩, ⟨areaIndex (2,5,1), true, (7239/20000)⟩, ⟨areaIndex (2,3,9), true, (301051/1000000)⟩, ⟨areaIndex (0,7,8), true, (1039/3125)⟩, ⟨areaIndex (0,4,9), true, (392279/1000000)⟩, ⟨areaIndex (0,4,8), true, (93353/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 75, [13, 19, 328], ⟨areaIndex (3,4,9), true, (101001/250000)⟩⟩, ⟨.polynomial 76, [345, 341, 36], ⟨areaIndex (3,1,9), true, (21049/62500)⟩⟩, ⟨.polynomial 78, [338, 333, 35], ⟨areaIndex (4,5,6), true, (285883/1000000)⟩⟩, ⟨.polynomial 0, [339, 15, 328], ⟨areaIndex (4,5,8), true, (35551/125000)⟩⟩, ⟨.polynomial 79, [337, 332, 29], ⟨areaIndex (4,1,9), true, (360663/1000000)⟩⟩, ⟨.polynomial 80, [336, 333, 23], ⟨areaIndex (4,6,9), true, (343317/1000000)⟩⟩, ⟨.polynomial 81, [18, 334, 70], ⟨areaIndex (4,8,9), true, (70171/200000)⟩⟩, ⟨.polynomial 3, [371, 366, 11, 89, 312], ⟨areaIndex (2,3,4), true, (23307/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,4), true, (23307/200000)⟩, ⟨areaIndex (4,8,9), true, (70171/200000)⟩, ⟨areaIndex (4,6,9), true, (343317/1000000)⟩, ⟨areaIndex (4,1,9), true, (360663/1000000)⟩, ⟨areaIndex (4,5,8), true, (35551/125000)⟩, ⟨areaIndex (4,5,6), true, (285883/1000000)⟩, ⟨areaIndex (3,1,9), true, (21049/62500)⟩, ⟨areaIndex (3,4,9), true, (101001/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 82, [372, 7, 12, 355, 19], ⟨areaIndex (3,8,9), true, (113367/1000000)⟩⟩, ⟨.polynomial 84, [1, 5, 69, 356, 313], ⟨areaIndex (2,4,8), true, (125843/1000000)⟩⟩, ⟨.polynomial 10, [10, 6, 357, 65, 314], ⟨areaIndex (4,1,8), true, (131373/500000)⟩⟩, ⟨.polynomial 11, [11, 339, 10, 344, 309], ⟨areaIndex (3,4,7), true, (67189/500000)⟩⟩, ⟨.polynomial 85, [345, 5, 1, 340, 310], ⟨areaIndex (4,7,8), true, (49571/500000)⟩⟩, ⟨.polynomial 15, [397, 8, 384, 374, 319], ⟨areaIndex (0,4,1), true, (128971/1000000)⟩⟩, ⟨.polynomial 97, [42, 8, 354, 51, 38], ⟨areaIndex (6,8,9), true, (114219/1000000)⟩⟩, ⟨.polynomial 17, [63, 10, 386, 374, 332], ⟨areaIndex (2,1,9), true, (141057/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,1,9), true, (141057/1000000)⟩, ⟨areaIndex (6,8,9), true, (114219/1000000)⟩, ⟨areaIndex (0,4,1), true, (128971/1000000)⟩, ⟨areaIndex (4,7,8), true, (49571/500000)⟩, ⟨areaIndex (3,4,7), true, (67189/500000)⟩, ⟨areaIndex (4,1,8), true, (131373/500000)⟩, ⟨areaIndex (2,4,8), true, (125843/1000000)⟩, ⟨areaIndex (3,8,9), true, (113367/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 98, [20, 350, 75, 15, 325], ⟨areaIndex (3,5,9), true, (45373/250000)⟩⟩, ⟨.polynomial 99, [1, 345, 37, 12, 326], ⟨areaIndex (1,7,9), true, (175077/1000000)⟩⟩, ⟨.polynomial 18, [376, 24, 369, 81, 77, 395, 340], ⟨areaIndex (5,6,9), true, (441/3125)⟩⟩, ⟨.polynomial 20, [20, 51, 74, 70, 365, 396, 63], ⟨areaIndex (0,5,6), true, (149219/1000000)⟩⟩, ⟨.polynomial 86, [15, 71, 18, 397, 19, 52, 64], ⟨areaIndex (0,6,9), true, (155453/1000000)⟩⟩, ⟨.polynomial 87, [81, 365, 18, 66, 379, 21, 64], ⟨areaIndex (2,4,6), true, (164363/1000000)⟩⟩, ⟨.polynomial 104, [406, 16, 6, 399, 393, 0, 45], ⟨areaIndex (0,2,9), true, (77919/500000)⟩⟩, ⟨.polynomial 89, [348, 29, 28, 357, 85, 351, 320], ⟨areaIndex (0,5,7), true, (147167/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,7), true, (147167/1000000)⟩, ⟨areaIndex (0,2,9), true, (77919/500000)⟩, ⟨areaIndex (2,4,6), true, (164363/1000000)⟩, ⟨areaIndex (0,6,9), true, (155453/1000000)⟩, ⟨areaIndex (0,5,6), true, (149219/1000000)⟩, ⟨areaIndex (5,6,9), true, (441/3125)⟩, ⟨areaIndex (1,7,9), true, (175077/1000000)⟩, ⟨areaIndex (3,5,9), true, (45373/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 90, [27, 352, 26, 358, 89, 19, 333], ⟨areaIndex (5,1,7), true, (67537/500000)⟩⟩, ⟨.polynomial 100, [17, 6, 24, 383, 29, 22, 334], ⟨areaIndex (3,5,6), true, (79911/500000)⟩⟩, ⟨.polynomial 27, [16, 350, 223, 362, 385, 351, 323], ⟨areaIndex (2,5,7), true, (18607/125000)⟩⟩, ⟨.polynomial 30, [361, 42, 86, 14, 386, 352, 338], ⟨areaIndex (7,8,9), true, (161157/1000000)⟩⟩, ⟨.polynomial 32, [404, 4, 364], ⟨areaIndex (0,4,5), true, (333167/1000000)⟩⟩, ⟨.polynomial 35, [398, 8, 14], ⟨areaIndex (0,8,9), true, (22667/62500)⟩⟩, ⟨.polynomial 36, [316, 3, 366], ⟨areaIndex (2,4,5), true, (84513/200000)⟩⟩, ⟨.polynomial 38, [389, 382, 12], ⟨areaIndex (2,5,9), true, (4089/12500)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,5,9), true, (4089/12500)⟩, ⟨areaIndex (2,4,5), true, (84513/200000)⟩, ⟨areaIndex (0,8,9), true, (22667/62500)⟩, ⟨areaIndex (0,4,5), true, (333167/1000000)⟩, ⟨areaIndex (7,8,9), true, (161157/1000000)⟩, ⟨areaIndex (2,5,7), true, (18607/125000)⟩, ⟨areaIndex (3,5,6), true, (79911/500000)⟩, ⟨areaIndex (5,1,7), true, (67537/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 92, [5, 46, 243], ⟨areaIndex (2,5,9), false, (315513/500000)⟩⟩, ⟨.polynomial 40, [21, 378, 369], ⟨areaIndex (3,4,5), true, (160189/500000)⟩⟩, ⟨.polynomial 41, [22, 53, 362], ⟨areaIndex (3,4,9), true, (2533/6250)⟩⟩, ⟨.polynomial 42, [371, 368, 10], ⟨areaIndex (4,5,1), true, (160537/500000)⟩⟩, ⟨.polynomial 93, [372, 23, 361], ⟨areaIndex (4,5,8), true, (142571/500000)⟩⟩, ⟨.polynomial 43, [370, 365, 19], ⟨areaIndex (4,1,9), true, (361077/1000000)⟩⟩, ⟨.polynomial 45, [25, 366, 10], ⟨areaIndex (4,8,9), true, (353299/1000000)⟩⟩, ⟨.polynomial 101, [61, 279], ⟨areaIndex (0,3,6), true, (50347/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,6), true, (50347/500000)⟩, ⟨areaIndex (4,8,9), true, (353299/1000000)⟩, ⟨areaIndex (4,1,9), true, (361077/1000000)⟩, ⟨areaIndex (4,5,8), true, (142571/500000)⟩, ⟨areaIndex (4,5,1), true, (160537/500000)⟩, ⟨areaIndex (3,4,9), true, (2533/6250)⟩, ⟨areaIndex (3,4,5), true, (160189/500000)⟩, ⟨areaIndex (2,5,9), false, (315513/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [8, 361], ⟨areaIndex (0,5,9), true, (106481/1000000)⟩⟩, ⟨.polynomial 102, [63, 278], ⟨areaIndex (2,1,6), true, (50347/500000)⟩⟩, ⟨.polynomial 47, [36, 340], ⟨areaIndex (4,1,6), true, (18769/125000)⟩⟩, ⟨.polynomial 95, [45, 242], ⟨areaIndex (2,1,8), true, (131313/1000000)⟩⟩, ⟨.polynomial 52, [36], ⟨areaIndex (2,3,1), true, (23307/200000)⟩⟩, ⟨.polynomial 53, [9], ⟨areaIndex (3,4,1), false, (339463/500000)⟩⟩, ⟨.polynomial 53, [46], ⟨areaIndex (4,5,1), false, (572329/1000000)⟩⟩, ⟨.polynomial 54, [13], ⟨areaIndex (3,5,1), false, (339811/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,1), false, (339811/500000)⟩, ⟨areaIndex (4,5,1), false, (572329/1000000)⟩, ⟨areaIndex (3,4,1), false, (339463/500000)⟩, ⟨areaIndex (2,3,1), true, (23307/200000)⟩, ⟨areaIndex (2,1,8), true, (131313/1000000)⟩, ⟨areaIndex (4,1,6), true, (18769/125000)⟩, ⟨areaIndex (2,1,6), true, (50347/500000)⟩, ⟨areaIndex (0,5,9), true, (106481/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [370, 26, 425, 70, 288, 59], ⟨areaIndex (2,3,6), false, (421967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [371, 27, 426, 71, 423, 52, 13], ⟨areaIndex (5,1,6), true, (173241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [372, 28, 427, 72, 81, 52, 383], ⟨areaIndex (1,6,7), true, (25851/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [372, 409, 31, 73, 60, 43, 17], ⟨areaIndex (3,4,6), true, (191287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [373, 410, 32, 74, 60, 68, 397], ⟨areaIndex (3,6,7), true, (137013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [374, 411, 33, 75, 60, 43, 16], ⟨areaIndex (4,6,8), true, (189937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [372, 2, 431, 14, 425, 52, 16], ⟨areaIndex (1,6,9), true, (152173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [371, 40, 34, 424, 441, 419, 59], ⟨areaIndex (2,3,6), true, (4603/40000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,3,6), true, (4603/40000)⟩, ⟨areaIndex (1,6,9), true, (152173/1000000)⟩, ⟨areaIndex (4,6,8), true, (189937/1000000)⟩, ⟨areaIndex (3,6,7), true, (137013/1000000)⟩, ⟨areaIndex (3,4,6), true, (191287/1000000)⟩, ⟨areaIndex (1,6,7), true, (25851/200000)⟩, ⟨areaIndex (5,1,6), true, (173241/1000000)⟩, ⟨areaIndex (2,3,6), false, (421967/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [365, 50, 407, 34, 440, 42, 427], ⟨areaIndex (0,1,6), true, (6051/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [366, 385, 77, 343, 441, 43, 428], ⟨areaIndex (0,1,7), true, (13621/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [367, 386, 78, 344, 422, 405, 49], ⟨areaIndex (3,7,8), true, (97199/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [26, 40, 410, 417, 28, 418], ⟨areaIndex (2,4,6), true, (82279/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [74, 78, 411, 87, 424, 1, 51], ⟨areaIndex (3,6,8), true, (1524/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,7, true⟩, [366, 46, 412, 413, 34, 386, 385], ⟨areaIndex (5,6,7), true, (50139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [366, 398, 407, 50, 6, 2, 420], ⟨areaIndex (2,6,7), true, (108129/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [367, 399, 408, 51, 17, 15], ⟨areaIndex (3,1,7), false, (17803/31250)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,1,7), false, (17803/31250)⟩, ⟨areaIndex (2,6,7), true, (108129/1000000)⟩, ⟨areaIndex (5,6,7), true, (50139/500000)⟩, ⟨areaIndex (3,6,8), true, (1524/15625)⟩, ⟨areaIndex (2,4,6), true, (82279/500000)⟩, ⟨areaIndex (3,7,8), true, (97199/1000000)⟩, ⟨areaIndex (0,1,7), true, (13621/125000)⟩, ⟨areaIndex (0,1,6), true, (6051/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [368, 400, 409, 52, 62, 26, 390], ⟨areaIndex (1,7,9), true, (175707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 22, 409, 13, 19], ⟨areaIndex (3,4,6), false, (217887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [18, 16, 410, 40, 20, 30], ⟨areaIndex (4,1,6), false, (382427/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 16, 14, 411, 453, 451, 77], ⟨areaIndex (0,2,6), true, (66963/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [21, 43, 401, 404, 307, 306], ⟨areaIndex (5,7,9), false, (10427/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [369, 394, 56, 405, 75, 28, 39], ⟨areaIndex (0,7,9), true, (42239/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [370, 395, 57, 406, 429, 38, 267], ⟨areaIndex (2,7,9), true, (38969/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [371, 396, 58, 407, 36, 54, 62], ⟨areaIndex (3,7,9), true, (183797/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,7,9), true, (183797/1000000)⟩, ⟨areaIndex (2,7,9), true, (38969/100000)⟩, ⟨areaIndex (0,7,9), true, (42239/200000)⟩, ⟨areaIndex (5,7,9), false, (10427/50000)⟩, ⟨areaIndex (0,2,6), true, (66963/500000)⟩, ⟨areaIndex (4,1,6), false, (382427/1000000)⟩, ⟨areaIndex (3,4,6), false, (217887/500000)⟩, ⟨areaIndex (1,7,9), true, (175707/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [372, 397, 59, 408, 66, 53, 57], ⟨areaIndex (6,7,9), true, (82011/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [371, 8, 401, 406, 450, 16, 52], ⟨areaIndex (0,6,7), true, (103707/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [372, 9, 402, 407, 66, 29, 78], ⟨areaIndex (2,3,7), true, (36587/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [373, 10, 403, 408, 65, 31, 272], ⟨areaIndex (2,7,8), true, (157013/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [374, 11, 404, 409, 385, 60], ⟨areaIndex (2,7,9), false, (570463/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [375, 12, 405, 410, 77, 42], ⟨areaIndex (3,4,7), true, (16823/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [376, 13, 406, 411, 67, 39], ⟨areaIndex (4,7,8), true, (99537/1000000)⟩⟩, ⟨.polynomial 59, [13, 30], ⟨areaIndex (2,3,4), false, (564577/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,4), false, (564577/1000000)⟩, ⟨areaIndex (4,7,8), true, (99537/1000000)⟩, ⟨areaIndex (3,4,7), true, (16823/125000)⟩, ⟨areaIndex (2,7,9), false, (570463/1000000)⟩, ⟨areaIndex (2,7,8), true, (157013/1000000)⟩, ⟨areaIndex (2,3,7), true, (36587/250000)⟩, ⟨areaIndex (0,6,7), true, (103707/1000000)⟩, ⟨areaIndex (6,7,9), true, (82011/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 62, [12, 6, 17], ⟨areaIndex (0,2,7), true, (172881/500000)⟩⟩, ⟨.polynomial 63, [41, 458, 29], ⟨areaIndex (0,3,4), true, (384981/1000000)⟩⟩, ⟨.polynomial 64, [42, 8, 29], ⟨areaIndex (0,3,7), true, (170707/500000)⟩⟩, ⟨.polynomial 66, [460, 452, 29], ⟨areaIndex (0,4,8), true, (375937/1000000)⟩⟩, ⟨.polynomial 67, [460, 14, 412], ⟨areaIndex (0,4,9), true, (79439/200000)⟩⟩, ⟨.polynomial 70, [29, 436, 425], ⟨areaIndex (2,3,9), true, (12043/40000)⟩⟩, ⟨.polynomial 71, [444, 44, 36], ⟨areaIndex (2,5,1), true, (73387/200000)⟩⟩, ⟨.polynomial 73, [45, 24, 36], ⟨areaIndex (2,1,7), true, (169039/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,1,7), true, (169039/500000)⟩, ⟨areaIndex (2,5,1), true, (73387/200000)⟩, ⟨areaIndex (2,3,9), true, (12043/40000)⟩, ⟨areaIndex (0,4,9), true, (79439/200000)⟩, ⟨areaIndex (0,4,8), true, (375937/1000000)⟩, ⟨areaIndex (0,3,7), true, (170707/500000)⟩, ⟨areaIndex (0,3,4), true, (384981/1000000)⟩, ⟨areaIndex (0,2,7), true, (172881/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 74, [10, 433, 424], ⟨areaIndex (3,4,5), true, (40073/125000)⟩⟩, ⟨.polynomial 103, [37, 433, 46], ⟨areaIndex (3,4,1), true, (434439/1000000)⟩⟩, ⟨.polynomial 75, [12, 18, 418], ⟨areaIndex (3,4,9), true, (411381/1000000)⟩⟩, ⟨.polynomial 105, [65, 435, 41], ⟨areaIndex (3,5,1), true, (426063/1000000)⟩⟩, ⟨.polynomial 76, [436, 432, 37], ⟨areaIndex (3,1,9), true, (338173/1000000)⟩⟩, ⟨.polynomial 78, [429, 424, 31], ⟨areaIndex (4,5,6), true, (143139/500000)⟩⟩, ⟨.polynomial 0, [430, 15, 419], ⟨areaIndex (4,5,8), true, (285537/1000000)⟩⟩, ⟨.polynomial 79, [428, 423, 30], ⟨areaIndex (4,1,9), true, (361707/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (4,1,9), true, (361707/1000000)⟩, ⟨areaIndex (4,5,8), true, (285537/1000000)⟩, ⟨areaIndex (4,5,6), true, (143139/500000)⟩, ⟨areaIndex (3,1,9), true, (338173/1000000)⟩, ⟨areaIndex (3,5,1), true, (426063/1000000)⟩, ⟨areaIndex (3,4,9), true, (411381/1000000)⟩, ⟨areaIndex (3,4,1), true, (434439/1000000)⟩, ⟨areaIndex (3,4,5), true, (40073/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 80, [427, 424, 23], ⟨areaIndex (4,6,9), true, (175011/500000)⟩⟩, ⟨.polynomial 81, [18, 425, 69], ⟨areaIndex (4,8,9), true, (176847/500000)⟩⟩, ⟨.polynomial 3, [462, 457, 12, 88, 403], ⟨areaIndex (2,3,4), true, (116863/1000000)⟩⟩, ⟨.polynomial 82, [463, 8, 13, 446, 19], ⟨areaIndex (3,8,9), true, (117359/1000000)⟩⟩, ⟨.polynomial 106, [11, 39, 447, 74, 34], ⟨areaIndex (3,5,8), true, (52931/500000)⟩⟩, ⟨.polynomial 84, [2, 6, 70, 448, 405], ⟨areaIndex (2,4,8), true, (63127/500000)⟩⟩, ⟨.polynomial 10, [12, 7, 449, 66, 406], ⟨areaIndex (4,1,8), true, (53481/200000)⟩⟩, ⟨.polynomial 11, [13, 431, 12, 436, 401], ⟨areaIndex (3,4,7), true, (136663/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,4,7), true, (136663/1000000)⟩, ⟨areaIndex (4,1,8), true, (53481/200000)⟩, ⟨areaIndex (2,4,8), true, (63127/500000)⟩, ⟨areaIndex (3,5,8), true, (52931/500000)⟩, ⟨areaIndex (3,8,9), true, (117359/1000000)⟩, ⟨areaIndex (2,3,4), true, (116863/1000000)⟩, ⟨areaIndex (4,8,9), true, (176847/500000)⟩, ⟨areaIndex (4,6,9), true, (175011/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [437, 6, 1, 432, 402], ⟨areaIndex (4,7,8), true, (50177/500000)⟩⟩, ⟨.polynomial 15, [489, 9, 476, 466, 411], ⟨areaIndex (0,4,1), true, (129143/1000000)⟩⟩, ⟨.polynomial 97, [45, 9, 446, 52, 40], ⟨areaIndex (6,8,9), true, (118877/1000000)⟩⟩, ⟨.polynomial 17, [84, 11, 478, 466, 424], ⟨areaIndex (2,1,9), true, (28811/200000)⟩⟩, ⟨.polynomial 98, [22, 442, 76, 17, 417], ⟨areaIndex (3,5,9), true, (92739/500000)⟩⟩, ⟨.polynomial 99, [1, 437, 38, 13, 418], ⟨areaIndex (1,7,9), true, (1761/10000)⟩⟩, ⟨.polynomial 18, [468, 25, 461, 81, 78, 487, 432], ⟨areaIndex (5,6,9), true, (14253/100000)⟩⟩, ⟨.polynomial 20, [22, 54, 75, 71, 19, 488, 65], ⟨areaIndex (0,5,6), true, (75849/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,5,6), true, (75849/500000)⟩, ⟨areaIndex (5,6,9), true, (14253/100000)⟩, ⟨areaIndex (1,7,9), true, (1761/10000)⟩, ⟨areaIndex (3,5,9), true, (92739/500000)⟩, ⟨areaIndex (2,1,9), true, (28811/200000)⟩, ⟨areaIndex (6,8,9), true, (118877/1000000)⟩, ⟨areaIndex (0,4,1), true, (129143/1000000)⟩, ⟨areaIndex (4,7,8), true, (50177/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 86, [16, 72, 19, 489, 21, 55, 66], ⟨areaIndex (0,6,9), true, (158633/1000000)⟩⟩, ⟨.polynomial 87, [82, 457, 19, 68, 471, 23, 65], ⟨areaIndex (2,4,6), true, (166361/1000000)⟩⟩, ⟨.polynomial 104, [498, 17, 6, 491, 485, 0, 47], ⟨areaIndex (0,2,9), true, (160607/1000000)⟩⟩, ⟨.polynomial 90, [28, 443, 27, 449, 88, 19, 424], ⟨areaIndex (5,1,7), true, (68117/500000)⟩⟩, ⟨.polynomial 100, [17, 5, 25, 474, 30, 22, 425], ⟨areaIndex (3,5,6), true, (160989/1000000)⟩⟩, ⟨.polynomial 107, [33, 441, 87, 453, 32, 442, 414], ⟨areaIndex (0,5,7), true, (149207/1000000)⟩⟩, ⟨.polynomial 27, [16, 442, 315, 454, 477, 443, 415], ⟨areaIndex (2,5,7), true, (14891/100000)⟩⟩, ⟨.polynomial 30, [453, 43, 87, 14, 478, 444, 430], ⟨areaIndex (7,8,9), true, (81139/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (7,8,9), true, (81139/500000)⟩, ⟨areaIndex (2,5,7), true, (14891/100000)⟩, ⟨areaIndex (0,5,7), true, (149207/1000000)⟩, ⟨areaIndex (3,5,6), true, (160989/1000000)⟩, ⟨areaIndex (5,1,7), true, (68117/500000)⟩, ⟨areaIndex (0,2,9), true, (160607/1000000)⟩, ⟨areaIndex (2,4,6), true, (166361/1000000)⟩, ⟨areaIndex (0,6,9), true, (158633/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 32, [496, 2, 456], ⟨areaIndex (0,4,5), true, (335207/1000000)⟩⟩, ⟨.polynomial 35, [490, 8, 14], ⟨areaIndex (0,8,9), true, (37051/100000)⟩⟩, ⟨.polynomial 36, [408, 3, 458], ⟨areaIndex (2,4,5), true, (422619/1000000)⟩⟩, ⟨.polynomial 38, [481, 474, 12], ⟨areaIndex (2,5,9), true, (32853/100000)⟩⟩, ⟨.polynomial 92, [5, 47, 55], ⟨areaIndex (2,5,9), false, (630093/1000000)⟩⟩, ⟨.polynomial 40, [21, 470, 461], ⟨areaIndex (3,4,5), true, (322663/1000000)⟩⟩, ⟨.polynomial 41, [22, 54, 454], ⟨areaIndex (3,4,9), true, (20673/50000)⟩⟩, ⟨.polynomial 108, [10, 471, 77], ⟨areaIndex (3,5,1), true, (42723/100000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,5,1), true, (42723/100000)⟩, ⟨areaIndex (3,4,9), true, (20673/50000)⟩, ⟨areaIndex (3,4,5), true, (322663/1000000)⟩, ⟨areaIndex (2,5,9), false, (630093/1000000)⟩, ⟨areaIndex (2,5,9), true, (32853/100000)⟩, ⟨areaIndex (2,4,5), true, (422619/1000000)⟩, ⟨areaIndex (0,8,9), true, (37051/100000)⟩, ⟨areaIndex (0,4,5), true, (335207/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 42, [464, 461, 12], ⟨areaIndex (4,5,1), true, (161117/500000)⟩⟩, ⟨.polynomial 93, [465, 24, 454], ⟨areaIndex (4,5,8), true, (143177/500000)⟩⟩, ⟨.polynomial 43, [463, 458, 20], ⟨areaIndex (4,1,9), true, (3621/10000)⟩⟩, ⟨.polynomial 45, [26, 459, 11], ⟨areaIndex (4,8,9), true, (22227/62500)⟩⟩, ⟨.polynomial 101, [64, 372], ⟨areaIndex (0,3,6), true, (6333/62500)⟩⟩, ⟨.polynomial 46, [9, 454], ⟨areaIndex (0,5,9), true, (5347/50000)⟩⟩, ⟨.polynomial 102, [66, 371], ⟨areaIndex (2,1,6), true, (6333/62500)⟩⟩, ⟨.polynomial 47, [38, 433], ⟨areaIndex (4,1,6), true, (30617/200000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,1,6), true, (30617/200000)⟩, ⟨areaIndex (2,1,6), true, (6333/62500)⟩, ⟨areaIndex (0,5,9), true, (5347/50000)⟩, ⟨areaIndex (0,3,6), true, (6333/62500)⟩, ⟨areaIndex (4,8,9), true, (22227/62500)⟩, ⟨areaIndex (4,1,9), true, (3621/10000)⟩, ⟨areaIndex (4,5,8), true, (143177/500000)⟩, ⟨areaIndex (4,5,1), true, (161117/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 95, [48, 335], ⟨areaIndex (2,1,8), true, (132803/1000000)⟩⟩, ⟨.polynomial 52, [38], ⟨areaIndex (2,3,1), true, (116863/1000000)⟩⟩, ⟨.polynomial 53, [9], ⟨areaIndex (3,4,1), false, (338883/500000)⟩⟩, ⟨.polynomial 53, [49], ⟨areaIndex (4,5,1), false, (565561/1000000)⟩⟩, ⟨.polynomial 54, [14], ⟨areaIndex (3,5,1), false, (677337/1000000)⟩⟩, ⟨.polynomial 54, [13], ⟨areaIndex (3,4,5), false, (57277/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [464, 28, 519, 74, 382, 62], ⟨areaIndex (2,3,6), false, (103099/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [465, 29, 520, 75, 517, 56, 14], ⟨areaIndex (5,1,6), true, (87207/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (5,1,6), true, (87207/500000)⟩, ⟨areaIndex (2,3,6), false, (103099/250000)⟩, ⟨areaIndex (3,4,5), false, (57277/100000)⟩, ⟨areaIndex (3,5,1), false, (677337/1000000)⟩, ⟨areaIndex (4,5,1), false, (565561/1000000)⟩, ⟨areaIndex (3,4,1), false, (338883/500000)⟩, ⟨areaIndex (2,3,1), true, (116863/1000000)⟩, ⟨areaIndex (2,1,8), true, (132803/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [466, 30, 521, 76, 86, 56, 477], ⟨areaIndex (1,6,7), true, (64941/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [466, 503, 33, 77, 63, 46, 19], ⟨areaIndex (3,4,6), true, (38589/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [467, 504, 34, 78, 63, 71, 491], ⟨areaIndex (3,6,7), true, (13821/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [468, 505, 35, 79, 63, 45, 17], ⟨areaIndex (4,6,8), true, (190981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [466, 2, 525, 15, 519, 55, 17], ⟨areaIndex (1,6,9), true, (38163/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [465, 42, 36, 518, 535, 513, 63], ⟨areaIndex (2,3,6), true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,7, true⟩, [466, 43, 37, 519, 32, 475, 474], ⟨areaIndex (5,6,7), true, (100623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [460, 54, 502, 37, 535, 45, 522], ⟨areaIndex (0,1,6), true, (48417/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,1,6), true, (48417/500000)⟩, ⟨areaIndex (5,6,7), true, (100623/1000000)⟩, ⟨areaIndex (2,3,6), true, (115077/1000000)⟩, ⟨areaIndex (1,6,9), true, (38163/250000)⟩, ⟨areaIndex (4,6,8), true, (190981/1000000)⟩, ⟨areaIndex (3,6,7), true, (13821/100000)⟩, ⟨areaIndex (3,4,6), true, (38589/200000)⟩, ⟨areaIndex (1,6,7), true, (64941/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [461, 480, 81, 438, 536, 46, 523], ⟨areaIndex (0,1,7), true, (109069/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [28, 42, 504, 511, 517, 52, 53], ⟨areaIndex (3,6,8), true, (98493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [12, 490, 499, 50, 4, 40, 512], ⟨areaIndex (2,6,7), true, (6781/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [13, 491, 500, 51, 16, 14], ⟨areaIndex (3,1,7), false, (8869/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 492, 501, 52, 63, 25, 482], ⟨areaIndex (1,7,9), true, (176501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 21, 501, 11, 18], ⟨areaIndex (3,4,6), false, (431681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [17, 14, 502, 41, 19, 29], ⟨areaIndex (4,1,6), false, (379373/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 14, 12, 503, 545, 543, 78], ⟨areaIndex (0,2,6), true, (134413/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,2,6), true, (134413/1000000)⟩, ⟨areaIndex (4,1,6), false, (379373/1000000)⟩, ⟨areaIndex (3,4,6), false, (431681/1000000)⟩, ⟨areaIndex (1,7,9), true, (176501/1000000)⟩, ⟨areaIndex (3,1,7), false, (8869/15625)⟩, ⟨areaIndex (2,6,7), true, (6781/62500)⟩, ⟨areaIndex (3,6,8), true, (98493/1000000)⟩, ⟨areaIndex (0,1,7), true, (109069/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [20, 44, 493, 496, 21, 19], ⟨areaIndex (3,1,7), false, (113249/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [21, 45, 494, 497, 400, 399], ⟨areaIndex (5,7,9), false, (41611/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [462, 487, 57, 498, 77, 28, 40], ⟨areaIndex (0,7,9), true, (213941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [463, 488, 58, 499, 522, 39, 360], ⟨areaIndex (2,7,9), true, (390019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [464, 489, 59, 500, 37, 55, 64], ⟨areaIndex (3,7,9), true, (5899/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [465, 490, 60, 501, 68, 54, 58], ⟨areaIndex (6,7,9), true, (84233/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [464, 9, 494, 499, 543, 14, 53], ⟨areaIndex (0,6,7), true, (3257/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [465, 10, 495, 500, 68, 29, 81], ⟨areaIndex (2,3,7), true, (146627/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,3,7), true, (146627/1000000)⟩, ⟨areaIndex (0,6,7), true, (3257/31250)⟩, ⟨areaIndex (6,7,9), true, (84233/500000)⟩, ⟨areaIndex (3,7,9), true, (5899/31250)⟩, ⟨areaIndex (2,7,9), true, (390019/1000000)⟩, ⟨areaIndex (0,7,9), true, (213941/1000000)⟩, ⟨areaIndex (5,7,9), false, (41611/200000)⟩, ⟨areaIndex (3,1,7), false, (113249/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [466, 11, 496, 501, 66, 31, 365], ⟨areaIndex (2,7,8), true, (157531/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [467, 12, 497, 502, 478, 61], ⟨areaIndex (2,7,9), false, (569979/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [468, 13, 498, 503, 80, 43], ⟨areaIndex (3,4,7), true, (136999/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [469, 14, 499, 504, 68, 39], ⟨areaIndex (4,7,8), true, (100667/1000000)⟩⟩, ⟨.polynomial 59, [14, 29], ⟨areaIndex (2,3,4), false, (555549/1000000)⟩⟩, ⟨.polynomial 62, [13, 6, 18], ⟨areaIndex (0,2,7), true, (347133/1000000)⟩⟩, ⟨.polynomial 63, [41, 551, 28], ⟨areaIndex (0,3,4), true, (387273/1000000)⟩⟩, ⟨.polynomial 64, [42, 8, 28], ⟨areaIndex (0,3,7), true, (171881/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,3,7), true, (171881/500000)⟩, ⟨areaIndex (0,3,4), true, (387273/1000000)⟩, ⟨areaIndex (0,2,7), true, (347133/1000000)⟩, ⟨areaIndex (2,3,4), false, (555549/1000000)⟩, ⟨areaIndex (4,7,8), true, (100667/1000000)⟩, ⟨areaIndex (3,4,7), true, (136999/1000000)⟩, ⟨areaIndex (2,7,9), false, (569979/1000000)⟩, ⟨areaIndex (2,7,8), true, (157531/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 66, [553, 545, 28], ⟨areaIndex (0,4,8), true, (376981/1000000)⟩⟩, ⟨.polynomial 67, [553, 14, 505], ⟨areaIndex (0,4,9), true, (399941/1000000)⟩⟩, ⟨.polynomial 70, [28, 529, 518], ⟨areaIndex (2,3,9), true, (301077/1000000)⟩⟩, ⟨.polynomial 71, [537, 44, 35], ⟨areaIndex (2,5,1), true, (184371/500000)⟩⟩, ⟨.polynomial 73, [45, 25, 35], ⟨areaIndex (2,1,7), true, (169853/500000)⟩⟩, ⟨.polynomial 74, [10, 526, 517], ⟨areaIndex (3,4,5), true, (322999/1000000)⟩⟩, ⟨.polynomial 103, [36, 526, 46], ⟨areaIndex (3,4,1), true, (43903/100000)⟩⟩, ⟨.polynomial 75, [12, 18, 511], ⟨areaIndex (3,4,9), true, (418767/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,4,9), true, (418767/1000000)⟩, ⟨areaIndex (3,4,1), true, (43903/100000)⟩, ⟨areaIndex (3,4,5), true, (322999/1000000)⟩, ⟨areaIndex (2,1,7), true, (169853/500000)⟩, ⟨areaIndex (2,5,1), true, (184371/500000)⟩, ⟨areaIndex (2,3,9), true, (301077/1000000)⟩, ⟨areaIndex (0,4,9), true, (399941/1000000)⟩, ⟨areaIndex (0,4,8), true, (376981/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 105, [67, 528, 40], ⟨areaIndex (3,5,1), true, (428403/1000000)⟩⟩, ⟨.polynomial 76, [529, 525, 36], ⟨areaIndex (3,1,9), true, (84663/250000)⟩⟩, ⟨.polynomial 78, [522, 517, 35], ⟨areaIndex (4,5,6), true, (286623/1000000)⟩⟩, ⟨.polynomial 0, [523, 15, 512], ⟨areaIndex (4,5,8), true, (286667/1000000)⟩⟩, ⟨.polynomial 79, [521, 516, 31], ⟨areaIndex (4,1,9), true, (362501/1000000)⟩⟩, ⟨.polynomial 80, [520, 517, 23], ⟨areaIndex (4,6,9), true, (177233/500000)⟩⟩, ⟨.polynomial 81, [18, 518, 70], ⟨areaIndex (4,8,9), true, (71189/200000)⟩⟩, ⟨.polynomial 3, [555, 550, 12, 89, 496], ⟨areaIndex (2,3,4), true, (29251/250000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,3,4), true, (29251/250000)⟩, ⟨areaIndex (4,8,9), true, (71189/200000)⟩, ⟨areaIndex (4,6,9), true, (177233/500000)⟩, ⟨areaIndex (4,1,9), true, (362501/1000000)⟩, ⟨areaIndex (4,5,8), true, (286667/1000000)⟩, ⟨areaIndex (4,5,6), true, (286623/1000000)⟩, ⟨areaIndex (3,1,9), true, (84663/250000)⟩, ⟨areaIndex (3,5,1), true, (428403/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 82, [556, 8, 13, 539, 19], ⟨areaIndex (3,8,9), true, (120503/1000000)⟩⟩, ⟨.polynomial 106, [11, 39, 540, 76, 35], ⟨areaIndex (3,5,8), true, (54189/500000)⟩⟩, ⟨.polynomial 84, [2, 6, 71, 541, 52], ⟨areaIndex (2,4,8), true, (127179/1000000)⟩⟩, ⟨.polynomial 10, [12, 7, 542, 66, 53], ⟨areaIndex (4,1,8), true, (272051/1000000)⟩⟩, ⟨.polynomial 11, [13, 524, 12, 529, 494], ⟨areaIndex (3,4,7), true, (138599/1000000)⟩⟩, ⟨.polynomial 85, [530, 6, 1, 525, 495], ⟨areaIndex (4,7,8), true, (25367/250000)⟩⟩, ⟨.polynomial 15, [582, 9, 569, 559, 504], ⟨areaIndex (0,4,1), true, (129273/1000000)⟩⟩, ⟨.polynomial 97, [45, 9, 539, 51, 41], ⟨areaIndex (6,8,9), true, (122019/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (6,8,9), true, (122019/1000000)⟩, ⟨areaIndex (0,4,1), true, (129273/1000000)⟩, ⟨areaIndex (4,7,8), true, (25367/250000)⟩, ⟨areaIndex (3,4,7), true, (138599/1000000)⟩, ⟨areaIndex (4,1,8), true, (272051/1000000)⟩, ⟨areaIndex (2,4,8), true, (127179/1000000)⟩, ⟨areaIndex (3,5,8), true, (54189/500000)⟩, ⟨areaIndex (3,8,9), true, (120503/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 17, [85, 11, 571, 559, 517], ⟨areaIndex (2,1,9), true, (73131/500000)⟩⟩, ⟨.polynomial 98, [22, 535, 77, 17, 510], ⟨areaIndex (3,5,9), true, (188909/1000000)⟩⟩, ⟨.polynomial 99, [1, 530, 38, 13, 511], ⟨areaIndex (1,7,9), true, (176823/1000000)⟩⟩, ⟨.polynomial 18, [561, 25, 554, 82, 79, 580, 525], ⟨areaIndex (5,6,9), true, (28673/200000)⟩⟩, ⟨.polynomial 20, [22, 52, 75, 71, 19, 581, 65], ⟨areaIndex (0,5,6), true, (76553/500000)⟩⟩, ⟨.polynomial 86, [16, 72, 19, 582, 21, 53, 66], ⟨areaIndex (0,6,9), true, (160493/1000000)⟩⟩, ⟨.polynomial 87, [83, 550, 19, 68, 564, 23, 65], ⟨areaIndex (2,4,6), true, (83879/500000)⟩⟩, ⟨.polynomial 104, [591, 17, 6, 584, 578, 0, 48], ⟨areaIndex (0,2,9), true, (163873/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,2,9), true, (163873/1000000)⟩, ⟨areaIndex (2,4,6), true, (83879/500000)⟩, ⟨areaIndex (0,6,9), true, (160493/1000000)⟩, ⟨areaIndex (0,5,6), true, (76553/500000)⟩, ⟨areaIndex (5,6,9), true, (28673/200000)⟩, ⟨areaIndex (1,7,9), true, (176823/1000000)⟩, ⟨areaIndex (3,5,9), true, (188909/1000000)⟩, ⟨areaIndex (2,1,9), true, (73131/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 90, [28, 536, 27, 542, 89, 19, 517], ⟨areaIndex (5,1,7), true, (27351/200000)⟩⟩, ⟨.polynomial 100, [17, 5, 25, 567, 30, 22, 518], ⟨areaIndex (3,5,6), true, (81013/500000)⟩⟩, ⟨.polynomial 107, [33, 534, 88, 546, 32, 535, 507], ⟨areaIndex (0,5,7), true, (30147/200000)⟩⟩, ⟨.polynomial 27, [16, 535, 408, 547, 570, 536, 508], ⟨areaIndex (2,5,7), true, (149031/1000000)⟩⟩, ⟨.polynomial 30, [546, 43, 88, 14, 571, 537, 523], ⟨areaIndex (7,8,9), true, (163083/1000000)⟩⟩, ⟨.polynomial 35, [582, 7, 13], ⟨areaIndex (0,8,9), true, (46939/125000)⟩⟩, ⟨.polynomial 36, [500, 2, 550], ⟨areaIndex (2,4,5), true, (21137/50000)⟩⟩, ⟨.polynomial 38, [573, 566, 11], ⟨areaIndex (2,5,9), true, (65873/200000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,5,9), true, (65873/200000)⟩, ⟨areaIndex (2,4,5), true, (21137/50000)⟩, ⟨areaIndex (0,8,9), true, (46939/125000)⟩, ⟨areaIndex (7,8,9), true, (163083/1000000)⟩, ⟨areaIndex (2,5,7), true, (149031/1000000)⟩, ⟨areaIndex (0,5,7), true, (30147/200000)⟩, ⟨areaIndex (3,5,6), true, (81013/500000)⟩, ⟨areaIndex (5,1,7), true, (27351/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [4, 46, 54], ⟨areaIndex (2,5,9), false, (629003/1000000)⟩⟩, ⟨.polynomial 40, [20, 562, 553], ⟨areaIndex (3,4,5), true, (324599/1000000)⟩⟩, ⟨.polynomial 41, [21, 53, 546], ⟨areaIndex (3,4,9), true, (420367/1000000)⟩⟩, ⟨.polynomial 108, [9, 563, 75], ⟨areaIndex (3,5,1), true, (1342/3125)⟩⟩, ⟨.polynomial 42, [556, 553, 11], ⟨areaIndex (4,5,1), true, (64551/200000)⟩⟩, ⟨.polynomial 93, [557, 23, 546], ⟨areaIndex (4,5,8), true, (71867/250000)⟩⟩, ⟨.polynomial 43, [555, 550, 19], ⟨areaIndex (4,1,9), true, (362823/1000000)⟩⟩, ⟨.polynomial 45, [25, 551, 10], ⟨areaIndex (4,8,9), true, (357551/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,8,9), true, (357551/1000000)⟩, ⟨areaIndex (4,1,9), true, (362823/1000000)⟩, ⟨areaIndex (4,5,8), true, (71867/250000)⟩, ⟨areaIndex (4,5,1), true, (64551/200000)⟩, ⟨areaIndex (3,5,1), true, (1342/3125)⟩, ⟨areaIndex (3,4,9), true, (420367/1000000)⟩, ⟨areaIndex (3,4,5), true, (324599/1000000)⟩, ⟨areaIndex (2,5,9), false, (629003/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 101, [64, 464], ⟨areaIndex (0,3,6), true, (1589/15625)⟩⟩, ⟨.polynomial 46, [9, 546], ⟨areaIndex (0,5,9), true, (26803/250000)⟩⟩, ⟨.polynomial 102, [66, 463], ⟨areaIndex (2,1,6), true, (1589/15625)⟩⟩, ⟨.polynomial 47, [37, 525], ⟨areaIndex (4,1,6), true, (38757/250000)⟩⟩, ⟨.polynomial 95, [47, 427], ⟨areaIndex (2,1,8), true, (66721/500000)⟩⟩, ⟨.polynomial 52, [37], ⟨areaIndex (2,3,1), true, (29251/250000)⟩⟩, ⟨.polynomial 53, [9], ⟨areaIndex (3,4,1), false, (135449/200000)⟩⟩, ⟨.polynomial 53, [48], ⟨areaIndex (4,5,1), false, (56097/100000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,5,1), false, (56097/100000)⟩, ⟨areaIndex (3,4,1), false, (135449/200000)⟩, ⟨areaIndex (2,3,1), true, (29251/250000)⟩, ⟨areaIndex (2,1,8), true, (66721/500000)⟩, ⟨areaIndex (4,1,6), true, (38757/250000)⟩, ⟨areaIndex (2,1,6), true, (1589/15625)⟩, ⟨areaIndex (0,5,9), true, (26803/250000)⟩, ⟨areaIndex (0,3,6), true, (1589/15625)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 54, [14], ⟨areaIndex (3,5,1), false, (675401/1000000)⟩⟩, ⟨.polynomial 54, [13], ⟨areaIndex (3,4,5), false, (1783/3125)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [556, 27, 611, 74, 474, 61], ⟨areaIndex (2,3,6), false, (406141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [557, 28, 612, 75, 609, 55, 14], ⟨areaIndex (5,1,6), true, (174921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [558, 29, 613, 76, 83, 55, 569], ⟨areaIndex (1,6,7), true, (65079/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [558, 595, 32, 77, 62, 45, 19], ⟨areaIndex (3,4,6), true, (193871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [559, 596, 33, 78, 62, 70, 583], ⟨areaIndex (3,6,7), true, (138697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [560, 597, 34, 79, 62, 44, 17], ⟨areaIndex (4,6,8), true, (24009/125000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (4,6,8), true, (24009/125000)⟩, ⟨areaIndex (3,6,7), true, (138697/1000000)⟩, ⟨areaIndex (3,4,6), true, (193871/1000000)⟩, ⟨areaIndex (1,6,7), true, (65079/500000)⟩, ⟨areaIndex (5,1,6), true, (174921/1000000)⟩, ⟨areaIndex (2,3,6), false, (406141/1000000)⟩, ⟨areaIndex (3,4,5), false, (1783/3125)⟩, ⟨areaIndex (3,5,1), false, (675401/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [558, 2, 617, 15, 611, 54, 17], ⟨areaIndex (1,6,9), true, (152911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,7, true⟩, [557, 41, 35, 610, 30, 566, 565], ⟨areaIndex (5,6,7), true, (101037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [551, 52, 593, 35, 626, 43, 613], ⟨areaIndex (0,1,6), true, (6053/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [552, 571, 79, 529, 627, 44, 614], ⟨areaIndex (0,1,7), true, (5457/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [27, 40, 595, 602, 608, 50, 51], ⟨areaIndex (3,6,8), true, (4967/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [11, 581, 590, 48, 95, 38, 603], ⟨areaIndex (2,6,7), true, (108783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 582, 591, 49, 60, 23, 572], ⟨areaIndex (1,7,9), true, (177021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 19, 591, 9, 16], ⟨areaIndex (3,4,6), false, (429217/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (3,4,6), false, (429217/1000000)⟩, ⟨areaIndex (1,7,9), true, (177021/1000000)⟩, ⟨areaIndex (2,6,7), true, (108783/1000000)⟩, ⟨areaIndex (3,6,8), true, (4967/50000)⟩, ⟨areaIndex (0,1,7), true, (5457/50000)⟩, ⟨areaIndex (0,1,6), true, (6053/62500)⟩, ⟨areaIndex (5,6,7), true, (101037/1000000)⟩, ⟨areaIndex (1,6,9), true, (152911/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 20, 592, 10, 30, 15], ⟨areaIndex (3,5,6), false, (15339/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 13, 593, 39, 18, 28], ⟨areaIndex (4,1,6), false, (377081/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [89, 13, 11, 594, 636, 634, 76], ⟨areaIndex (0,2,6), true, (67369/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [19, 42, 584, 587, 20, 18], ⟨areaIndex (3,1,7), false, (564663/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, false⟩, [20, 43, 585, 588, 4, 3, 596], ⟨areaIndex (3,6,7), false, (335059/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [21, 44, 586, 589, 492, 491], ⟨areaIndex (5,7,9), false, (5193/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [554, 579, 56, 590, 76, 28, 40], ⟨areaIndex (0,7,9), true, (43121/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [555, 580, 57, 591, 614, 39, 452], ⟨areaIndex (2,7,9), true, (390231/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,7,9), true, (390231/1000000)⟩, ⟨areaIndex (0,7,9), true, (43121/200000)⟩, ⟨areaIndex (5,7,9), false, (5193/25000)⟩, ⟨areaIndex (3,6,7), false, (335059/1000000)⟩, ⟨areaIndex (3,1,7), false, (564663/1000000)⟩, ⟨areaIndex (0,2,6), true, (67369/500000)⟩, ⟨areaIndex (4,1,6), false, (377081/1000000)⟩, ⟨areaIndex (3,5,6), false, (15339/40000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [556, 581, 58, 592, 37, 54, 63], ⟨areaIndex (3,7,9), true, (192857/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [557, 582, 59, 593, 67, 53, 57], ⟨areaIndex (6,7,9), true, (42857/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [556, 11, 586, 591, 635, 15, 52], ⟨areaIndex (0,6,7), true, (52263/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [557, 12, 587, 592, 67, 29, 80], ⟨areaIndex (2,3,7), true, (29349/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [558, 13, 588, 593, 65, 31, 457], ⟨areaIndex (2,7,8), true, (158261/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [559, 14, 589, 594, 570, 60], ⟨areaIndex (2,7,9), false, (284811/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [560, 15, 590, 595, 79, 43], ⟨areaIndex (3,4,7), true, (138857/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [561, 16, 591, 596, 67, 39], ⟨areaIndex (4,7,8), true, (3179/31250)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (4,7,8), true, (3179/31250)⟩, ⟨areaIndex (3,4,7), true, (138857/1000000)⟩, ⟨areaIndex (2,7,9), false, (284811/500000)⟩, ⟨areaIndex (2,7,8), true, (158261/1000000)⟩, ⟨areaIndex (2,3,7), true, (29349/200000)⟩, ⟨areaIndex (0,6,7), true, (52263/500000)⟩, ⟨areaIndex (6,7,9), true, (42857/250000)⟩, ⟨areaIndex (3,7,9), true, (192857/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 59, [16, 29], ⟨areaIndex (2,3,4), false, (109997/200000)⟩⟩, ⟨.polynomial 61, [14, 642, 58], ⟨areaIndex (0,2,4), true, (49437/125000)⟩⟩, ⟨.polynomial 62, [15, 7, 20], ⟨areaIndex (0,2,7), true, (348047/1000000)⟩⟩, ⟨.polynomial 63, [42, 644, 29], ⟨areaIndex (0,3,4), true, (388567/1000000)⟩⟩, ⟨.polynomial 64, [43, 9, 29], ⟨areaIndex (0,3,7), true, (344919/1000000)⟩⟩, ⟨.polynomial 66, [646, 638, 29], ⟨areaIndex (0,4,8), true, (47259/125000)⟩⟩, ⟨.polynomial 67, [646, 15, 598], ⟨areaIndex (0,4,9), true, (80321/200000)⟩⟩, ⟨.polynomial 109, [64, 44, 43], ⟨areaIndex (2,4,1), true, (212241/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,4,1), true, (212241/500000)⟩, ⟨areaIndex (0,4,9), true, (80321/200000)⟩, ⟨areaIndex (0,4,8), true, (47259/125000)⟩, ⟨areaIndex (0,3,7), true, (344919/1000000)⟩, ⟨areaIndex (0,3,4), true, (388567/1000000)⟩, ⟨areaIndex (0,2,7), true, (348047/1000000)⟩, ⟨areaIndex (0,2,4), true, (49437/125000)⟩, ⟨areaIndex (2,3,4), false, (109997/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 71, [630, 45, 36], ⟨areaIndex (2,5,1), true, (369617/1000000)⟩⟩, ⟨.polynomial 73, [46, 27, 36], ⟨areaIndex (2,1,7), true, (340637/1000000)⟩⟩, ⟨.polynomial 74, [11, 619, 610], ⟨areaIndex (3,4,5), true, (324857/1000000)⟩⟩, ⟨.polynomial 103, [37, 619, 47], ⟨areaIndex (3,4,1), true, (441899/1000000)⟩⟩, ⟨.polynomial 75, [13, 19, 604], ⟨areaIndex (3,4,9), true, (212357/500000)⟩⟩, ⟨.polynomial 105, [67, 621, 41], ⟨areaIndex (3,5,1), true, (429947/1000000)⟩⟩, ⟨.polynomial 76, [622, 618, 37], ⟨areaIndex (3,1,9), true, (338911/1000000)⟩⟩, ⟨.polynomial 78, [615, 610, 37], ⟨areaIndex (4,5,6), true, (287037/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (4,5,6), true, (287037/1000000)⟩, ⟨areaIndex (3,1,9), true, (338911/1000000)⟩, ⟨areaIndex (3,5,1), true, (429947/1000000)⟩, ⟨areaIndex (3,4,9), true, (212357/500000)⟩, ⟨areaIndex (3,4,1), true, (441899/1000000)⟩, ⟨areaIndex (3,4,5), true, (324857/1000000)⟩, ⟨areaIndex (2,1,7), true, (340637/1000000)⟩, ⟨areaIndex (2,5,1), true, (369617/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 0, [616, 16, 605], ⟨areaIndex (4,5,8), true, (17983/62500)⟩⟩, ⟨.polynomial 79, [614, 609, 34], ⟨areaIndex (4,1,9), true, (363021/1000000)⟩⟩, ⟨.polynomial 80, [613, 610, 24], ⟨areaIndex (4,6,9), true, (89357/250000)⟩⟩, ⟨.polynomial 81, [19, 611, 70], ⟨areaIndex (4,8,9), true, (357811/1000000)⟩⟩, ⟨.polynomial 110, [18, 655, 668, 13, 603], ⟨areaIndex (0,4,1), true, (129437/1000000)⟩⟩, ⟨.polynomial 3, [649, 644, 106, 90, 590], ⟨areaIndex (2,3,4), true, (58661/500000)⟩⟩, ⟨.polynomial 82, [650, 9, 107, 633, 21], ⟨areaIndex (3,8,9), true, (15341/125000)⟩⟩, ⟨.polynomial 106, [12, 42, 634, 77, 39], ⟨areaIndex (3,5,8), true, (110293/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (3,5,8), true, (110293/1000000)⟩, ⟨areaIndex (3,8,9), true, (15341/125000)⟩, ⟨areaIndex (2,3,4), true, (58661/500000)⟩, ⟨areaIndex (0,4,1), true, (129437/1000000)⟩, ⟨areaIndex (4,8,9), true, (357811/1000000)⟩, ⟨areaIndex (4,6,9), true, (89357/250000)⟩, ⟨areaIndex (4,1,9), true, (363021/1000000)⟩, ⟨areaIndex (4,5,8), true, (17983/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 84, [2, 7, 73, 635, 54], ⟨areaIndex (2,4,8), true, (12807/100000)⟩⟩, ⟨.polynomial 9, [17, 617, 648, 622, 587], ⟨areaIndex (2,4,7), true, (180719/1000000)⟩⟩, ⟨.polynomial 10, [14, 9, 637, 69, 56], ⟨areaIndex (4,1,8), true, (275453/1000000)⟩⟩, ⟨.polynomial 11, [15, 619, 14, 624, 589], ⟨areaIndex (3,4,7), true, (140023/1000000)⟩⟩, ⟨.polynomial 85, [625, 8, 1, 620, 590], ⟨areaIndex (4,7,8), true, (1279/12500)⟩⟩, ⟨.polynomial 97, [48, 10, 633, 53, 45], ⟨areaIndex (6,8,9), true, (124341/1000000)⟩⟩, ⟨.polynomial 17, [86, 12, 665, 653, 611], ⟨areaIndex (2,1,9), true, (73887/500000)⟩⟩, ⟨.polynomial 98, [116, 629, 79, 18, 604], ⟨areaIndex (3,5,9), true, (95771/500000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (3,5,9), true, (95771/500000)⟩, ⟨areaIndex (2,1,9), true, (73887/500000)⟩, ⟨areaIndex (6,8,9), true, (124341/1000000)⟩, ⟨areaIndex (4,7,8), true, (1279/12500)⟩, ⟨areaIndex (3,4,7), true, (140023/1000000)⟩, ⟨areaIndex (4,1,8), true, (275453/1000000)⟩, ⟨areaIndex (2,4,7), true, (180719/1000000)⟩, ⟨areaIndex (2,4,8), true, (12807/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 111, [80, 13, 647, 630, 605], ⟨areaIndex (5,6,9), true, (7209/50000)⟩⟩, ⟨.polynomial 99, [2, 625, 41, 15, 606], ⟨areaIndex (1,7,9), true, (177303/1000000)⟩⟩, ⟨.polynomial 20, [23, 55, 77, 73, 20, 675, 67], ⟨areaIndex (0,5,6), true, (153961/1000000)⟩⟩, ⟨.polynomial 86, [17, 74, 20, 676, 22, 56, 68], ⟨areaIndex (0,6,9), true, (80893/500000)⟩⟩, ⟨.polynomial 87, [85, 644, 20, 70, 658, 24, 67], ⟨areaIndex (2,4,6), true, (84391/500000)⟩⟩, ⟨.polynomial 104, [685, 18, 6, 678, 672, 0, 51], ⟨areaIndex (0,2,9), true, (6649/40000)⟩⟩, ⟨.polynomial 90, [29, 630, 28, 636, 90, 20, 611], ⟨areaIndex (5,1,7), true, (27417/200000)⟩⟩, ⟨.polynomial 100, [17, 6, 26, 661, 124, 23, 612], ⟨areaIndex (3,5,6), true, (2037/12500)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,5,6), true, (2037/12500)⟩, ⟨areaIndex (5,1,7), true, (27417/200000)⟩, ⟨areaIndex (0,2,9), true, (6649/40000)⟩, ⟨areaIndex (2,4,6), true, (84391/500000)⟩, ⟨areaIndex (0,6,9), true, (80893/500000)⟩, ⟨areaIndex (0,5,6), true, (153961/1000000)⟩, ⟨areaIndex (1,7,9), true, (177303/1000000)⟩, ⟨areaIndex (5,6,9), true, (7209/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 107, [34, 628, 90, 640, 33, 629, 601], ⟨areaIndex (0,5,7), true, (75877/500000)⟩⟩, ⟨.polynomial 27, [16, 629, 502, 641, 664, 630, 602], ⟨areaIndex (2,5,7), true, (37287/250000)⟩⟩, ⟨.polynomial 30, [640, 45, 90, 13, 665, 631, 617], ⟨areaIndex (7,8,9), true, (163711/1000000)⟩⟩, ⟨.polynomial 35, [676, 7, 13], ⟨areaIndex (0,8,9), true, (379127/1000000)⟩⟩, ⟨.polynomial 112, [7, 81, 80], ⟨areaIndex (2,4,1), true, (212753/500000)⟩⟩, ⟨.polynomial 38, [667, 660, 12], ⟨areaIndex (2,5,9), true, (16509/50000)⟩⟩, ⟨.polynomial 92, [4, 48, 56], ⟨areaIndex (2,5,9), false, (314097/500000)⟩⟩, ⟨.polynomial 40, [19, 656, 647], ⟨areaIndex (3,4,5), true, (326023/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,4,5), true, (326023/1000000)⟩, ⟨areaIndex (2,5,9), false, (314097/500000)⟩, ⟨areaIndex (2,5,9), true, (16509/50000)⟩, ⟨areaIndex (2,4,1), true, (212753/500000)⟩, ⟨areaIndex (0,8,9), true, (379127/1000000)⟩, ⟨areaIndex (7,8,9), true, (163711/1000000)⟩, ⟨areaIndex (2,5,7), true, (37287/250000)⟩, ⟨areaIndex (0,5,7), true, (75877/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 41, [20, 55, 640], ⟨areaIndex (3,4,9), true, (10647/25000)⟩⟩, ⟨.polynomial 108, [9, 657, 77], ⟨areaIndex (3,5,1), true, (430881/1000000)⟩⟩, ⟨.polynomial 42, [650, 647, 11], ⟨areaIndex (4,5,1), true, (64617/200000)⟩⟩, ⟨.polynomial 93, [651, 22, 640], ⟨areaIndex (4,5,8), true, (901/3125)⟩⟩, ⟨.polynomial 43, [649, 644, 18], ⟨areaIndex (4,1,9), true, (363303/1000000)⟩⟩, ⟨.polynomial 45, [24, 645, 10], ⟨areaIndex (4,8,9), true, (359031/1000000)⟩⟩, ⟨.polynomial 101, [67, 558], ⟨areaIndex (0,3,6), true, (50971/500000)⟩⟩, ⟨.polynomial 46, [9, 640], ⟨areaIndex (0,5,9), true, (107477/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,5,9), true, (107477/1000000)⟩, ⟨areaIndex (0,3,6), true, (50971/500000)⟩, ⟨areaIndex (4,8,9), true, (359031/1000000)⟩, ⟨areaIndex (4,1,9), true, (363303/1000000)⟩, ⟨areaIndex (4,5,8), true, (901/3125)⟩, ⟨areaIndex (4,5,1), true, (64617/200000)⟩, ⟨areaIndex (3,5,1), true, (430881/1000000)⟩, ⟨areaIndex (3,4,9), true, (10647/25000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 102, [69, 557], ⟨areaIndex (2,1,6), true, (50971/500000)⟩⟩, ⟨.polynomial 47, [38, 619], ⟨areaIndex (4,1,6), true, (39081/250000)⟩⟩, ⟨.polynomial 113, [69, 87], ⟨areaIndex (2,3,7), false, (555663/1000000)⟩⟩, ⟨.polynomial 95, [49, 522], ⟨areaIndex (2,1,8), true, (8363/62500)⟩⟩, ⟨.polynomial 52, [38], ⟨areaIndex (2,3,1), true, (58661/500000)⟩⟩, ⟨.polynomial 53, [10], ⟨areaIndex (3,4,1), false, (135383/200000)⟩⟩, ⟨.polynomial 53, [50], ⟨areaIndex (4,5,1), false, (558101/1000000)⟩⟩, ⟨.polynomial 54, [15], ⟨areaIndex (3,5,1), false, (673977/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,5,1), false, (673977/1000000)⟩, ⟨areaIndex (4,5,1), false, (558101/1000000)⟩, ⟨areaIndex (3,4,1), false, (135383/200000)⟩, ⟨areaIndex (2,3,1), true, (58661/500000)⟩, ⟨areaIndex (2,1,8), true, (8363/62500)⟩, ⟨areaIndex (2,3,7), false, (555663/1000000)⟩, ⟨areaIndex (4,1,6), true, (39081/250000)⟩, ⟨areaIndex (2,1,6), true, (50971/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 54, [14], ⟨areaIndex (3,4,5), false, (569119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [651, 28, 706, 78, 703, 56, 14], ⟨areaIndex (5,1,6), true, (43803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [652, 29, 707, 79, 86, 56, 663], ⟨areaIndex (1,6,7), true, (5213/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [653, 30, 708, 80, 702, 36, 14], ⟨areaIndex (1,6,9), true, (30633/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [653, 690, 33, 81, 64, 46, 20], ⟨areaIndex (3,4,6), true, (97317/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [654, 691, 34, 82, 64, 73, 678], ⟨areaIndex (3,6,7), true, (69473/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [655, 692, 35, 83, 64, 45, 18], ⟨areaIndex (4,6,8), true, (96529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [560, 89, 76, 84, 575, 12], ⟨areaIndex (2,3,6), false, (5017/12500)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,3,6), false, (5017/12500)⟩, ⟨areaIndex (4,6,8), true, (96529/500000)⟩, ⟨areaIndex (3,6,7), true, (69473/500000)⟩, ⟨areaIndex (3,4,6), true, (97317/500000)⟩, ⟨areaIndex (1,6,9), true, (30633/200000)⟩, ⟨areaIndex (1,6,7), true, (5213/40000)⟩, ⟨areaIndex (5,1,6), true, (43803/250000)⟩, ⟨areaIndex (3,4,5), false, (569119/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,7, true⟩, [652, 42, 36, 705, 31, 661, 660], ⟨areaIndex (5,6,7), true, (50667/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [646, 54, 688, 36, 721, 52, 708], ⟨areaIndex (0,1,6), true, (48433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [647, 55, 689, 37, 28, 672], ⟨areaIndex (5,6,9), true, (2258/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [648, 667, 83, 49, 723, 54, 710], ⟨areaIndex (0,1,7), true, (54611/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [649, 668, 84, 50, 45, 23], ⟨areaIndex (1,7,9), true, (44357/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [30, 2, 692, 699, 705, 53, 54], ⟨areaIndex (3,6,8), true, (99961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [13, 678, 687, 50, 192, 41, 700], ⟨areaIndex (2,6,7), true, (108991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [17, 21, 687, 10, 17], ⟨areaIndex (3,4,6), false, (427591/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (3,4,6), false, (427591/1000000)⟩, ⟨areaIndex (2,6,7), true, (108991/1000000)⟩, ⟨areaIndex (3,6,8), true, (99961/1000000)⟩, ⟨areaIndex (1,7,9), true, (44357/250000)⟩, ⟨areaIndex (0,1,7), true, (54611/500000)⟩, ⟨areaIndex (5,6,9), true, (2258/15625)⟩, ⟨areaIndex (0,1,6), true, (48433/500000)⟩, ⟨areaIndex (5,6,7), true, (50667/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 14, 688, 40, 18, 29], ⟨areaIndex (4,1,6), false, (187629/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [93, 14, 11, 689, 731, 729, 78], ⟨areaIndex (0,2,6), true, (67503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [19, 43, 679, 682, 20, 18], ⟨areaIndex (3,1,7), false, (563627/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [20, 44, 680, 683, 586, 585], ⟨areaIndex (5,7,9), false, (51877/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [648, 673, 55, 684, 77, 28, 40], ⟨areaIndex (0,7,9), true, (216787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [649, 674, 56, 685, 708, 39, 546], ⟨areaIndex (2,7,9), true, (12201/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [650, 675, 57, 686, 37, 54, 63], ⟨areaIndex (3,7,9), true, (7837/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [651, 676, 58, 687, 68, 12, 57], ⟨areaIndex (6,7,9), true, (86831/500000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (6,7,9), true, (86831/500000)⟩, ⟨areaIndex (3,7,9), true, (7837/40000)⟩, ⟨areaIndex (2,7,9), true, (12201/31250)⟩, ⟨areaIndex (0,7,9), true, (216787/1000000)⟩, ⟨areaIndex (5,7,9), false, (51877/250000)⟩, ⟨areaIndex (3,1,7), false, (563627/1000000)⟩, ⟨areaIndex (0,2,6), true, (67503/500000)⟩, ⟨areaIndex (4,1,6), false, (187629/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [650, 11, 680, 685, 729, 14, 52], ⟨areaIndex (0,6,7), true, (52369/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [651, 12, 681, 686, 67, 28, 174], ⟨areaIndex (2,3,7), true, (36753/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [652, 13, 682, 687, 45, 713], ⟨areaIndex (2,4,7), true, (45221/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [653, 14, 683, 688, 66, 31, 552], ⟨areaIndex (2,7,8), true, (158923/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [654, 15, 684, 689, 665, 61], ⟨areaIndex (2,7,9), false, (284689/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [655, 16, 685, 690, 81, 44], ⟨areaIndex (3,4,7), true, (140211/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [656, 17, 686, 691, 67, 40], ⟨areaIndex (4,7,8), true, (102517/1000000)⟩⟩, ⟨.polynomial 59, [15, 23], ⟨areaIndex (2,3,4), false, (546093/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (2,3,4), false, (546093/1000000)⟩, ⟨areaIndex (4,7,8), true, (102517/1000000)⟩, ⟨areaIndex (3,4,7), true, (140211/1000000)⟩, ⟨areaIndex (2,7,9), false, (284689/500000)⟩, ⟨areaIndex (2,7,8), true, (158923/1000000)⟩, ⟨areaIndex (2,4,7), true, (45221/250000)⟩, ⟨areaIndex (2,3,7), true, (36753/250000)⟩, ⟨areaIndex (0,6,7), true, (52369/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 62, [14, 7, 17], ⟨areaIndex (0,2,7), true, (69747/200000)⟩⟩, ⟨.polynomial 63, [42, 738, 28], ⟨areaIndex (0,3,4), true, (48697/125000)⟩⟩, ⟨.polynomial 64, [43, 9, 28], ⟨areaIndex (0,3,7), true, (172813/500000)⟩⟩, ⟨.polynomial 66, [740, 732, 28], ⟨areaIndex (0,4,8), true, (189529/500000)⟩⟩, ⟨.polynomial 67, [740, 15, 692], ⟨areaIndex (0,4,9), true, (402787/1000000)⟩⟩, ⟨.polynomial 114, [10, 59, 701], ⟨areaIndex (2,4,5), true, (52879/125000)⟩⟩, ⟨.polynomial 109, [65, 45, 44], ⟨areaIndex (2,4,1), true, (53381/125000)⟩⟩, ⟨.polynomial 71, [725, 46, 37], ⟨areaIndex (2,5,1), true, (185077/500000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (2,5,1), true, (185077/500000)⟩, ⟨areaIndex (2,4,1), true, (53381/125000)⟩, ⟨areaIndex (2,4,5), true, (52879/125000)⟩, ⟨areaIndex (0,4,9), true, (402787/1000000)⟩, ⟨areaIndex (0,4,8), true, (189529/500000)⟩, ⟨areaIndex (0,3,7), true, (172813/500000)⟩, ⟨areaIndex (0,3,4), true, (48697/125000)⟩, ⟨areaIndex (0,2,7), true, (69747/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 72, [726, 719, 29], ⟨areaIndex (2,5,9), true, (20657/62500)⟩⟩, ⟨.polynomial 73, [48, 26, 38], ⟨areaIndex (2,1,7), true, (170629/500000)⟩⟩, ⟨.polynomial 74, [12, 715, 706], ⟨areaIndex (3,4,5), true, (326211/1000000)⟩⟩, ⟨.polynomial 103, [38, 715, 49], ⟨areaIndex (3,4,1), true, (221979/500000)⟩⟩, ⟨.polynomial 75, [14, 21, 700], ⟨areaIndex (3,4,9), true, (26821/62500)⟩⟩, ⟨.polynomial 105, [69, 717, 43], ⟨areaIndex (3,5,1), true, (107793/250000)⟩⟩, ⟨.polynomial 76, [718, 714, 42], ⟨areaIndex (3,1,9), true, (67833/200000)⟩⟩, ⟨.polynomial 78, [711, 706, 38], ⟨areaIndex (4,5,6), true, (143667/500000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (4,5,6), true, (143667/500000)⟩, ⟨areaIndex (3,1,9), true, (67833/200000)⟩, ⟨areaIndex (3,5,1), true, (107793/250000)⟩, ⟨areaIndex (3,4,9), true, (26821/62500)⟩, ⟨areaIndex (3,4,1), true, (221979/500000)⟩, ⟨areaIndex (3,4,5), true, (326211/1000000)⟩, ⟨areaIndex (2,1,7), true, (170629/500000)⟩, ⟨areaIndex (2,5,9), true, (20657/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 0, [712, 17, 701], ⟨areaIndex (4,5,8), true, (288517/1000000)⟩⟩, ⟨.polynomial 79, [710, 705, 36], ⟨areaIndex (4,1,9), true, (90857/250000)⟩⟩, ⟨.polynomial 80, [709, 706, 26], ⟨areaIndex (4,6,9), true, (179831/500000)⟩⟩, ⟨.polynomial 81, [20, 707, 72], ⟨areaIndex (4,8,9), true, (89807/250000)⟩⟩, ⟨.polynomial 3, [744, 739, 201, 91, 685], ⟨areaIndex (2,3,4), true, (29407/250000)⟩⟩, ⟨.polynomial 82, [745, 8, 202, 728, 21], ⟨areaIndex (3,8,9), true, (24871/200000)⟩⟩, ⟨.polynomial 106, [11, 40, 729, 78, 38], ⟨areaIndex (3,5,8), true, (13963/125000)⟩⟩, ⟨.polynomial 84, [2, 6, 17, 730, 54], ⟨areaIndex (2,4,8), true, (128759/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (2,4,8), true, (128759/1000000)⟩, ⟨areaIndex (3,5,8), true, (13963/125000)⟩, ⟨areaIndex (3,8,9), true, (24871/200000)⟩, ⟨areaIndex (2,3,4), true, (29407/250000)⟩, ⟨areaIndex (4,8,9), true, (89807/250000)⟩, ⟨areaIndex (4,6,9), true, (179831/500000)⟩, ⟨areaIndex (4,1,9), true, (90857/250000)⟩, ⟨areaIndex (4,5,8), true, (288517/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 9, [17, 712, 743, 717, 682], ⟨areaIndex (2,4,7), true, (90567/500000)⟩⟩, ⟨.polynomial 10, [13, 8, 732, 70, 56], ⟨areaIndex (4,1,8), true, (277861/1000000)⟩⟩, ⟨.polynomial 11, [14, 714, 13, 719, 684], ⟨areaIndex (3,4,7), true, (14107/100000)⟩⟩, ⟨.polynomial 85, [720, 7, 1, 715, 685], ⟨areaIndex (4,7,8), true, (51469/500000)⟩⟩, ⟨.polynomial 15, [772, 10, 759, 21, 694], ⟨areaIndex (0,4,1), true, (64929/500000)⟩⟩, ⟨.polynomial 97, [47, 10, 729, 54, 45], ⟨areaIndex (6,8,9), true, (12607/100000)⟩⟩, ⟨.polynomial 17, [88, 12, 761, 749, 707], ⟨areaIndex (2,1,9), true, (18609/125000)⟩⟩, ⟨.polynomial 98, [212, 725, 22, 18, 700], ⟨areaIndex (3,5,9), true, (96883/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (3,5,9), true, (96883/500000)⟩, ⟨areaIndex (2,1,9), true, (18609/125000)⟩, ⟨areaIndex (6,8,9), true, (12607/100000)⟩, ⟨areaIndex (0,4,1), true, (64929/500000)⟩, ⟨areaIndex (4,7,8), true, (51469/500000)⟩, ⟨areaIndex (3,4,7), true, (14107/100000)⟩, ⟨areaIndex (4,1,8), true, (277861/1000000)⟩, ⟨areaIndex (2,4,7), true, (90567/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 111, [23, 13, 743, 726, 701], ⟨areaIndex (5,6,9), true, (14549/100000)⟩⟩, ⟨.polynomial 99, [2, 721, 43, 15, 702], ⟨areaIndex (1,7,9), true, (44421/250000)⟩⟩, ⟨.polynomial 20, [23, 56, 79, 75, 20, 771, 68], ⟨areaIndex (0,5,6), true, (77287/500000)⟩⟩, ⟨.polynomial 86, [17, 76, 20, 772, 22, 57, 69], ⟨areaIndex (0,6,9), true, (162737/1000000)⟩⟩, ⟨.polynomial 87, [30, 740, 20, 71, 754, 24, 68], ⟨areaIndex (2,4,6), true, (3393/20000)⟩⟩, ⟨.polynomial 104, [781, 18, 6, 774, 768, 0, 52], ⟨areaIndex (0,2,9), true, (168073/1000000)⟩⟩, ⟨.polynomial 90, [30, 726, 28, 732, 92, 20, 707], ⟨areaIndex (5,1,7), true, (68663/500000)⟩⟩, ⟨.polynomial 100, [18, 6, 26, 757, 220, 23, 708], ⟨areaIndex (3,5,6), true, (81879/500000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (3,5,6), true, (81879/500000)⟩, ⟨areaIndex (5,1,7), true, (68663/500000)⟩, ⟨areaIndex (0,2,9), true, (168073/1000000)⟩, ⟨areaIndex (2,4,6), true, (3393/20000)⟩, ⟨areaIndex (0,6,9), true, (162737/1000000)⟩, ⟨areaIndex (0,5,6), true, (77287/500000)⟩, ⟨areaIndex (1,7,9), true, (44421/250000)⟩, ⟨areaIndex (5,6,9), true, (14549/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 107, [36, 724, 92, 736, 35, 725, 697], ⟨areaIndex (0,5,7), true, (152513/1000000)⟩⟩, ⟨.polynomial 27, [17, 725, 598, 737, 760, 726, 698], ⟨areaIndex (2,5,7), true, (149239/1000000)⟩⟩, ⟨.polynomial 30, [736, 46, 33, 14, 761, 727, 713], ⟨areaIndex (7,8,9), true, (82133/500000)⟩⟩, ⟨.polynomial 35, [772, 7, 13], ⟨areaIndex (0,8,9), true, (381807/1000000)⟩⟩, ⟨.polynomial 112, [7, 83, 82], ⟨areaIndex (2,4,1), true, (106979/250000)⟩⟩, ⟨.polynomial 38, [763, 756, 12], ⟨areaIndex (2,5,9), true, (33149/100000)⟩⟩, ⟨.polynomial 92, [4, 49, 58], ⟨areaIndex (2,5,9), false, (627647/1000000)⟩⟩, ⟨.polynomial 40, [20, 752, 743], ⟨areaIndex (3,4,5), true, (32707/100000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (3,4,5), true, (32707/100000)⟩, ⟨areaIndex (2,5,9), false, (627647/1000000)⟩, ⟨areaIndex (2,5,9), true, (33149/100000)⟩, ⟨areaIndex (2,4,1), true, (106979/250000)⟩, ⟨areaIndex (0,8,9), true, (381807/1000000)⟩, ⟨areaIndex (7,8,9), true, (82133/500000)⟩, ⟨areaIndex (2,5,7), true, (149239/1000000)⟩, ⟨areaIndex (0,5,7), true, (152513/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 41, [21, 57, 736], ⟨areaIndex (3,4,9), true, (85999/200000)⟩⟩, ⟨.polynomial 108, [9, 753, 79], ⟨areaIndex (3,5,1), true, (43197/100000)⟩⟩, ⟨.polynomial 42, [746, 743, 11], ⟨areaIndex (4,5,1), true, (161663/500000)⟩⟩, ⟨.polynomial 93, [747, 23, 736], ⟨areaIndex (4,5,8), true, (144469/500000)⟩⟩, ⟨.polynomial 43, [745, 740, 18], ⟨areaIndex (4,1,9), true, (90921/250000)⟩⟩, ⟨.polynomial 45, [25, 741, 10], ⟨areaIndex (4,8,9), true, (90051/250000)⟩⟩, ⟨.polynomial 101, [68, 654], ⟨areaIndex (0,3,6), true, (20429/200000)⟩⟩, ⟨.polynomial 46, [9, 736], ⟨areaIndex (0,5,9), true, (1686/15625)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,5,9), true, (1686/15625)⟩, ⟨areaIndex (0,3,6), true, (20429/200000)⟩, ⟨areaIndex (4,8,9), true, (90051/250000)⟩, ⟨areaIndex (4,1,9), true, (90921/250000)⟩, ⟨areaIndex (4,5,8), true, (144469/500000)⟩, ⟨areaIndex (4,5,1), true, (161663/500000)⟩, ⟨areaIndex (3,5,1), true, (43197/100000)⟩, ⟨areaIndex (3,4,9), true, (85999/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 102, [70, 653], ⟨areaIndex (2,1,6), true, (20429/200000)⟩⟩, ⟨.polynomial 47, [38, 715], ⟨areaIndex (4,1,6), true, (157301/1000000)⟩⟩, ⟨.polynomial 95, [48, 617], ⟨areaIndex (2,1,8), true, (33513/250000)⟩⟩, ⟨.polynomial 52, [38], ⟨areaIndex (2,3,1), true, (29407/250000)⟩⟩, ⟨.polynomial 53, [9], ⟨areaIndex (3,4,1), false, (338337/500000)⟩⟩, ⟨.polynomial 53, [49], ⟨areaIndex (4,5,1), false, (278021/500000)⟩⟩, ⟨.polynomial 54, [14], ⟨areaIndex (3,5,1), false, (67293/100000)⟩⟩, ⟨.polynomial 54, [13], ⟨areaIndex (3,4,5), false, (56803/100000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (3,4,5), false, (56803/100000)⟩, ⟨areaIndex (3,5,1), false, (67293/100000)⟩, ⟨areaIndex (4,5,1), false, (278021/500000)⟩, ⟨areaIndex (3,4,1), false, (338337/500000)⟩, ⟨areaIndex (2,3,1), true, (29407/250000)⟩, ⟨areaIndex (2,1,8), true, (33513/250000)⟩, ⟨areaIndex (4,1,6), true, (157301/1000000)⟩, ⟨areaIndex (2,1,6), true, (20429/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [746, 27, 801, 78, 798, 56, 13], ⟨areaIndex (5,1,6), true, (175421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [747, 28, 802, 79, 85, 55, 758], ⟨areaIndex (1,6,7), true, (130449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [748, 29, 803, 80, 797, 35, 13], ⟨areaIndex (1,6,9), true, (38373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [748, 785, 32, 81, 65, 46, 19], ⟨areaIndex (3,4,6), true, (195261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [749, 786, 33, 82, 65, 74, 773], ⟨areaIndex (3,6,7), true, (139149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [750, 787, 34, 83, 65, 45, 17], ⟨areaIndex (4,6,8), true, (38767/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,7, true⟩, [746, 40, 34, 799, 29, 755, 754], ⟨areaIndex (5,6,7), true, (2539/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [740, 52, 782, 34, 815, 42, 802], ⟨areaIndex (0,1,6), true, (9691/100000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,1,6), true, (9691/100000)⟩, ⟨areaIndex (5,6,7), true, (2539/25000)⟩, ⟨areaIndex (4,6,8), true, (38767/200000)⟩, ⟨areaIndex (3,6,7), true, (139149/1000000)⟩, ⟨areaIndex (3,4,6), true, (195261/1000000)⟩, ⟨areaIndex (1,6,9), true, (38373/250000)⟩, ⟨areaIndex (1,6,7), true, (130449/1000000)⟩, ⟨areaIndex (5,1,6), true, (175421/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [741, 53, 783, 35, 26, 766], ⟨areaIndex (5,6,9), true, (145891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [742, 761, 83, 48, 817, 44, 804], ⟨areaIndex (0,1,7), true, (54709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [743, 762, 84, 49, 43, 21], ⟨areaIndex (1,7,9), true, (88899/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [28, 2, 786, 793, 799, 52, 53], ⟨areaIndex (3,6,8), true, (100417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [12, 772, 781, 49, 286, 39, 794], ⟨areaIndex (2,6,7), true, (109163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 19, 781, 9, 16], ⟨areaIndex (3,4,6), false, (426373/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 13, 782, 38, 17, 27], ⟨areaIndex (4,1,6), false, (93451/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [92, 13, 10, 783, 825, 823, 78], ⟨areaIndex (0,2,6), true, (33799/250000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,2,6), true, (33799/250000)⟩, ⟨areaIndex (4,1,6), false, (93451/250000)⟩, ⟨areaIndex (3,4,6), false, (426373/1000000)⟩, ⟨areaIndex (2,6,7), true, (109163/1000000)⟩, ⟨areaIndex (3,6,8), true, (100417/1000000)⟩, ⟨areaIndex (1,7,9), true, (88899/500000)⟩, ⟨areaIndex (0,1,7), true, (54709/500000)⟩, ⟨areaIndex (5,6,9), true, (145891/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [18, 41, 773, 776, 19, 17], ⟨areaIndex (3,1,7), false, (70359/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [741, 766, 53, 777, 76, 25, 37], ⟨areaIndex (0,7,9), true, (54449/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [742, 767, 54, 778, 801, 36, 639], ⟨areaIndex (2,7,9), true, (195367/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [743, 768, 55, 779, 34, 51, 61], ⟨areaIndex (3,7,9), true, (198249/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [744, 769, 56, 780, 65, 11, 54], ⟨areaIndex (6,7,9), true, (175439/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [743, 10, 773, 778, 822, 13, 49], ⟨areaIndex (0,6,7), true, (104899/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [744, 11, 774, 779, 65, 26, 267], ⟨areaIndex (2,3,7), true, (36817/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [745, 12, 775, 780, 42, 806], ⟨areaIndex (2,4,7), true, (90637/500000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,4,7), true, (90637/500000)⟩, ⟨areaIndex (2,3,7), true, (36817/250000)⟩, ⟨areaIndex (0,6,7), true, (104899/1000000)⟩, ⟨areaIndex (6,7,9), true, (175439/1000000)⟩, ⟨areaIndex (3,7,9), true, (198249/1000000)⟩, ⟨areaIndex (2,7,9), true, (195367/500000)⟩, ⟨areaIndex (0,7,9), true, (54449/250000)⟩, ⟨areaIndex (3,1,7), false, (70359/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [746, 13, 776, 781, 64, 29, 645], ⟨areaIndex (2,7,8), true, (159429/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [747, 14, 777, 782, 77, 40], ⟨areaIndex (3,4,7), true, (141209/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [748, 15, 778, 783, 64, 36], ⟨areaIndex (4,7,8), true, (20619/200000)⟩⟩, ⟨.polynomial 62, [11, 5, 14], ⟨areaIndex (0,2,7), true, (174629/500000)⟩⟩, ⟨.polynomial 63, [37, 829, 24], ⟨areaIndex (0,3,4), true, (195203/500000)⟩⟩, ⟨.polynomial 64, [38, 7, 24], ⟨areaIndex (0,3,7), true, (346193/1000000)⟩⟩, ⟨.polynomial 66, [831, 823, 24], ⟨areaIndex (0,4,8), true, (75967/200000)⟩⟩, ⟨.polynomial 67, [831, 13, 783], ⟨areaIndex (0,4,9), true, (100949/250000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (0,4,9), true, (100949/250000)⟩, ⟨areaIndex (0,4,8), true, (75967/200000)⟩, ⟨areaIndex (0,3,7), true, (346193/1000000)⟩, ⟨areaIndex (0,3,4), true, (195203/500000)⟩, ⟨areaIndex (0,2,7), true, (174629/500000)⟩, ⟨areaIndex (4,7,8), true, (20619/200000)⟩, ⟨areaIndex (3,4,7), true, (141209/1000000)⟩, ⟨areaIndex (2,7,8), true, (159429/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 114, [8, 54, 792], ⟨areaIndex (2,4,5), true, (423513/1000000)⟩⟩, ⟨.polynomial 109, [60, 40, 39], ⟨areaIndex (2,4,1), true, (53637/125000)⟩⟩, ⟨.polynomial 71, [816, 41, 33], ⟨areaIndex (2,5,1), true, (185283/500000)⟩⟩, ⟨.polynomial 72, [817, 810, 26], ⟨areaIndex (2,5,9), true, (331891/1000000)⟩⟩, ⟨.polynomial 73, [43, 23, 34], ⟨areaIndex (2,1,7), true, (341757/1000000)⟩⟩, ⟨.polynomial 74, [11, 806, 797], ⟨areaIndex (3,4,5), true, (327209/1000000)⟩⟩, ⟨.polynomial 103, [34, 806, 44], ⟨areaIndex (3,4,1), true, (222781/500000)⟩⟩, ⟨.polynomial 75, [13, 19, 791], ⟨areaIndex (3,4,9), true, (216229/500000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (3,4,9), true, (216229/500000)⟩, ⟨areaIndex (3,4,1), true, (222781/500000)⟩, ⟨areaIndex (3,4,5), true, (327209/1000000)⟩, ⟨areaIndex (2,1,7), true, (341757/1000000)⟩, ⟨areaIndex (2,5,9), true, (331891/1000000)⟩, ⟨areaIndex (2,5,1), true, (185283/500000)⟩, ⟨areaIndex (2,4,1), true, (53637/125000)⟩, ⟨areaIndex (2,4,5), true, (423513/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 105, [64, 808, 39], ⟨areaIndex (3,5,1), true, (432179/1000000)⟩⟩, ⟨.polynomial 76, [809, 805, 38], ⟨areaIndex (3,1,9), true, (84873/250000)⟩⟩, ⟨.polynomial 78, [802, 797, 35], ⟨areaIndex (4,5,6), true, (7189/25000)⟩⟩, ⟨.polynomial 0, [803, 16, 792], ⟨areaIndex (4,5,8), true, (57819/200000)⟩⟩, ⟨.polynomial 79, [801, 796, 33], ⟨areaIndex (4,1,9), true, (181899/500000)⟩⟩, ⟨.polynomial 80, [800, 797, 24], ⟨areaIndex (4,6,9), true, (361439/1000000)⟩⟩, ⟨.polynomial 81, [19, 798, 67], ⟨areaIndex (4,8,9), true, (360361/1000000)⟩⟩, ⟨.polynomial 3, [835, 830, 292, 87, 776], ⟨areaIndex (2,3,4), true, (23573/200000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (2,3,4), true, (23573/200000)⟩, ⟨areaIndex (4,8,9), true, (360361/1000000)⟩, ⟨areaIndex (4,6,9), true, (361439/1000000)⟩, ⟨areaIndex (4,1,9), true, (181899/500000)⟩, ⟨areaIndex (4,5,8), true, (57819/200000)⟩, ⟨areaIndex (4,5,6), true, (7189/25000)⟩, ⟨areaIndex (3,1,9), true, (84873/250000)⟩, ⟨areaIndex (3,5,1), true, (432179/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 84, [0, 4, 15, 819, 48], ⟨areaIndex (2,4,8), true, (5173/40000)⟩⟩, ⟨.polynomial 9, [15, 801, 832, 806, 771], ⟨areaIndex (2,4,7), true, (22683/125000)⟩⟩, ⟨.polynomial 10, [11, 6, 821, 63, 50], ⟨areaIndex (4,1,8), true, (279701/1000000)⟩⟩, ⟨.polynomial 11, [12, 803, 11, 808, 773], ⟨areaIndex (3,4,7), true, (70933/500000)⟩⟩, ⟨.polynomial 85, [809, 5, 1, 804, 774], ⟨areaIndex (4,7,8), true, (51709/500000)⟩⟩, ⟨.polynomial 97, [41, 7, 817, 47, 39], ⟨areaIndex (6,8,9), true, (127403/1000000)⟩⟩, ⟨.polynomial 17, [80, 9, 849, 837, 795], ⟨areaIndex (2,1,9), true, (74873/500000)⟩⟩, ⟨.polynomial 111, [19, 9, 830, 813, 788], ⟨areaIndex (5,6,9), true, (146729/1000000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (5,6,9), true, (146729/1000000)⟩, ⟨areaIndex (2,1,9), true, (74873/500000)⟩, ⟨areaIndex (6,8,9), true, (127403/1000000)⟩, ⟨areaIndex (4,7,8), true, (51709/500000)⟩, ⟨areaIndex (3,4,7), true, (70933/500000)⟩, ⟨areaIndex (4,1,8), true, (279701/1000000)⟩, ⟨areaIndex (2,4,7), true, (22683/125000)⟩, ⟨areaIndex (2,4,8), true, (5173/40000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 99, [1, 808, 37, 11, 789], ⟨areaIndex (1,7,9), true, (89033/500000)⟩⟩, ⟨.polynomial 20, [19, 49, 70, 66, 16, 858, 60], ⟨areaIndex (0,5,6), true, (31013/200000)⟩⟩, ⟨.polynomial 86, [13, 67, 16, 859, 18, 50, 61], ⟨areaIndex (0,6,9), true, (163509/1000000)⟩⟩, ⟨.polynomial 87, [26, 827, 16, 63, 841, 20, 60], ⟨areaIndex (2,4,6), true, (42593/250000)⟩⟩, ⟨.polynomial 104, [868, 14, 5, 861, 855, 0, 45], ⟨areaIndex (0,2,9), true, (84783/500000)⟩⟩, ⟨.polynomial 90, [26, 813, 24, 819, 83, 16, 794], ⟨areaIndex (5,1,7), true, (137523/1000000)⟩⟩, ⟨.polynomial 100, [14, 6, 22, 844, 307, 19, 795], ⟨areaIndex (3,5,6), true, (82197/500000)⟩⟩, ⟨.polynomial 107, [32, 811, 83, 823, 31, 812, 784], ⟨areaIndex (0,5,7), true, (1531/10000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (0,5,7), true, (1531/10000)⟩, ⟨areaIndex (3,5,6), true, (82197/500000)⟩, ⟨areaIndex (5,1,7), true, (137523/1000000)⟩, ⟨areaIndex (0,2,9), true, (84783/500000)⟩, ⟨areaIndex (2,4,6), true, (42593/250000)⟩, ⟨areaIndex (0,6,9), true, (163509/1000000)⟩, ⟨areaIndex (0,5,6), true, (31013/200000)⟩, ⟨areaIndex (1,7,9), true, (89033/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 27, [15, 812, 685, 824, 847, 813, 785], ⟨areaIndex (2,5,7), true, (149313/1000000)⟩⟩, ⟨.polynomial 30, [823, 40, 29, 12, 848, 814, 800], ⟨areaIndex (7,8,9), true, (164771/1000000)⟩⟩, ⟨.polynomial 112, [6, 73, 72], ⟨areaIndex (2,4,1), true, (214909/500000)⟩⟩, ⟨.polynomial 38, [849, 842, 11], ⟨areaIndex (2,5,9), true, (332729/1000000)⟩⟩, ⟨.polynomial 115, [844, 843, 14], ⟨areaIndex (2,8,9), true, (313403/1000000)⟩⟩, ⟨.polynomial 40, [17, 838, 829], ⟨areaIndex (3,4,5), true, (163933/500000)⟩⟩, ⟨.polynomial 108, [7, 838, 69], ⟨areaIndex (3,5,1), true, (86563/200000)⟩⟩, ⟨.polynomial 42, [831, 828, 9], ⟨areaIndex (4,5,1), true, (323523/1000000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (4,5,1), true, (323523/1000000)⟩, ⟨areaIndex (3,5,1), true, (86563/200000)⟩, ⟨areaIndex (3,4,5), true, (163933/500000)⟩, ⟨areaIndex (2,8,9), true, (313403/1000000)⟩, ⟨areaIndex (2,5,9), true, (332729/1000000)⟩, ⟨areaIndex (2,4,1), true, (214909/500000)⟩, ⟨areaIndex (7,8,9), true, (164771/1000000)⟩, ⟨areaIndex (2,5,7), true, (149313/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 93, [832, 19, 821], ⟨areaIndex (4,5,8), true, (144709/500000)⟩⟩, ⟨.polynomial 43, [830, 825, 16], ⟨areaIndex (4,1,9), true, (182033/500000)⟩⟩, ⟨.polynomial 45, [21, 826, 8], ⟨areaIndex (4,8,9), true, (361189/1000000)⟩⟩, ⟨.polynomial 47, [29, 797], ⟨areaIndex (4,1,6), true, (79039/500000)⟩⟩, ⟨.polynomial 52, [28], ⟨areaIndex (2,3,1), true, (23573/200000)⟩⟩, ⟨.polynomial 54, [7], ⟨areaIndex (3,5,1), false, (336067/500000)⟩⟩, ⟨.polynomial 54, [7], ⟨areaIndex (3,4,5), false, (113437/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [825, 19, 880, 63, 69, 42, 836], ⟨areaIndex (1,6,7), true, (130581/1000000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (1,6,7), true, (130581/1000000)⟩, ⟨areaIndex (3,4,5), false, (113437/200000)⟩, ⟨areaIndex (3,5,1), false, (336067/500000)⟩, ⟨areaIndex (2,3,1), true, (23573/200000)⟩, ⟨areaIndex (4,1,6), true, (79039/500000)⟩, ⟨areaIndex (4,8,9), true, (361189/1000000)⟩, ⟨areaIndex (4,1,9), true, (182033/500000)⟩, ⟨areaIndex (4,5,8), true, (144709/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [825, 862, 22, 64, 51, 32, 10], ⟨areaIndex (3,4,6), true, (39149/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [826, 863, 23, 65, 51, 58, 850], ⟨areaIndex (3,6,7), true, (139321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [827, 864, 24, 66, 51, 33, 9], ⟨areaIndex (4,6,8), true, (194457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,7, true⟩, [823, 29, 24, 876, 19, 832, 831], ⟨areaIndex (5,6,7), true, (20347/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [817, 38, 859, 24, 16, 842], ⟨areaIndex (5,6,9), true, (73537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [818, 837, 66, 35, 30, 11], ⟨areaIndex (1,7,9), true, (89093/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [69, 6, 4, 854, 896, 894, 58], ⟨areaIndex (0,2,6), true, (135339/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [811, 836, 34, 847, 870, 19, 18], ⟨areaIndex (2,7,9), true, (24443/62500)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (2,7,9), true, (24443/62500)⟩, ⟨areaIndex (0,2,6), true, (135339/1000000)⟩, ⟨areaIndex (1,7,9), true, (89093/500000)⟩, ⟨areaIndex (5,6,9), true, (73537/500000)⟩, ⟨areaIndex (5,6,7), true, (20347/200000)⟩, ⟨areaIndex (4,6,8), true, (194457/1000000)⟩, ⟨areaIndex (3,6,7), true, (139321/1000000)⟩, ⟨areaIndex (3,4,6), true, (39149/200000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [812, 837, 35, 848, 42, 3, 34], ⟨areaIndex (6,7,9), true, (88423/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [811, 3, 841, 846, 22, 872], ⟨areaIndex (2,4,7), true, (181581/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [812, 4, 842, 847, 39, 15], ⟨areaIndex (4,7,8), true, (1618/15625)⟩⟩, ⟨.polynomial 66, [892, 884, 8], ⟨areaIndex (0,4,8), true, (380457/1000000)⟩⟩, ⟨.polynomial 114, [2, 27, 852], ⟨areaIndex (2,4,5), true, (211947/500000)⟩⟩, ⟨.polynomial 72, [875, 868, 8], ⟨areaIndex (2,5,9), true, (166537/500000)⟩⟩, ⟨.polynomial 103, [13, 862, 18], ⟨areaIndex (3,4,1), true, (446823/1000000)⟩⟩, ⟨.polynomial 78, [855, 850, 11], ⟨areaIndex (4,5,6), true, (57547/200000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (4,5,6), true, (57547/200000)⟩, ⟨areaIndex (3,4,1), true, (446823/1000000)⟩, ⟨areaIndex (2,5,9), true, (166537/500000)⟩, ⟨areaIndex (2,4,5), true, (211947/500000)⟩, ⟨areaIndex (0,4,8), true, (380457/1000000)⟩, ⟨areaIndex (4,7,8), true, (1618/15625)⟩, ⟨areaIndex (2,4,7), true, (181581/1000000)⟩, ⟨areaIndex (6,7,9), true, (88423/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 0, [856, 5, 845], ⟨areaIndex (4,5,8), true, (18097/62500)⟩⟩, ⟨.polynomial 79, [854, 849, 11], ⟨areaIndex (4,1,9), true, (182093/500000)⟩⟩, ⟨.polynomial 80, [853, 850, 9], ⟨areaIndex (4,6,9), true, (181423/500000)⟩⟩, ⟨.polynomial 81, [8, 851, 33], ⟨areaIndex (4,8,9), true, (361323/1000000)⟩⟩, ⟨.polynomial 10, [5, 3, 871, 28, 21], ⟨areaIndex (4,1,8), true, (281153/1000000)⟩⟩, ⟨.polynomial 85, [858, 1, 0, 853, 823], ⟨areaIndex (4,7,8), true, (1622/15625)⟩⟩, ⟨.polynomial 17, [41, 4, 897, 885, 843], ⟨areaIndex (2,1,9), true, (150471/1000000)⟩⟩, ⟨.polynomial 111, [9, 4, 878, 861, 836], ⟨areaIndex (5,6,9), true, (147751/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (5,6,9), true, (147751/1000000)⟩, ⟨areaIndex (2,1,9), true, (150471/1000000)⟩, ⟨areaIndex (4,7,8), true, (1622/15625)⟩, ⟨areaIndex (4,1,8), true, (281153/1000000)⟩, ⟨areaIndex (4,8,9), true, (361323/1000000)⟩, ⟨areaIndex (4,6,9), true, (181423/500000)⟩, ⟨areaIndex (4,1,9), true, (182093/500000)⟩, ⟨areaIndex (4,5,8), true, (18097/62500)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 99, [1, 856, 16, 6, 837], ⟨areaIndex (1,7,9), true, (178463/1000000)⟩⟩, ⟨.polynomial 87, [12, 873, 9, 28, 887, 10, 27], ⟨areaIndex (2,4,6), true, (85467/500000)⟩⟩, ⟨.polynomial 91, [19, 907, 0], ⟨areaIndex (0,2,4), true, (399273/1000000)⟩⟩, ⟨.polynomial 38, [889, 882, 3], ⟨areaIndex (2,5,9), true, (333751/1000000)⟩⟩, ⟨.polynomial 93, [868, 6, 857], ⟨areaIndex (4,5,8), true, (18113/62500)⟩⟩, ⟨.polynomial 43, [866, 861, 4], ⟨areaIndex (4,1,9), true, (364463/1000000)⟩⟩, ⟨.polynomial 47, [11, 832], ⟨areaIndex (4,1,6), true, (158693/1000000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (4,1,6), true, (158693/1000000)⟩, ⟨areaIndex (4,1,9), true, (364463/1000000)⟩, ⟨areaIndex (4,5,8), true, (18113/62500)⟩, ⟨areaIndex (2,5,9), true, (333751/1000000)⟩, ⟨areaIndex (0,2,4), true, (399273/1000000)⟩, ⟨areaIndex (2,4,6), true, (85467/500000)⟩, ⟨areaIndex (1,7,9), true, (178463/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-380457/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-333751/1000000),[])]
def factor3 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((44387/62500),[]), (1,[3, 10])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-364463/1000000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-181423/500000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor18 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-301077/1000000),[])]
def factor24 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor31 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-399273/1000000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor33 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-158693/1000000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (380457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((380457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (333751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((333751/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (18113/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((18113/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (364463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((364463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,9), true, (181423/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((181423/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,9), true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,4), true, (399273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((399273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (158693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((158693/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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

def terminalBox : Box := [((9053/62500),(408957/1000000)), ((82799/500000),(408957/1000000)), ((101877/200000),(162881/200000)), ((101877/200000),(125879/200000)), ((101877/200000),(125879/200000)), ((101877/200000),(706447/1000000)), ((249753/1000000),(2881/6250)), ((58839/250000),(119161/250000)), ((84691/125000),(220/251)), ((59829/100000),(733549/1000000)), ((365101/500000),(484203/500000)), ((687/5000),(140149/500000)), ((82799/500000),(359833/1000000)), ((34597/40000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((212291/500000),(220/251)), ((458513/1000000),(220/251)), ((425167/1000000),(762437/1000000)), ((23343/55000),(207121/250000)), ((43301/200000),(690253/1000000)), ((43301/200000),(43143/62500)), ((258719/500000),(220/251)), ((258709/500000),(838387/1000000)), ((76471/125000),1), ((31/251),(113937/250000)), ((31/251),(521519/1000000)), ((198273/250000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(458513/1000000)⟩, ⟨0,11,false,(248019/500000)⟩, ⟨1,12,false,(521519/1000000)⟩, ⟨2,4,true,(425167/1000000)⟩, ⟨3,4,false,(762437/1000000)⟩, ⟨3,11,false,(113937/250000)⟩, ⟨4,5,false,(207121/250000)⟩, ⟨4,13,true,(198273/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((212291/500000),(220/251)), ((458513/1000000),(207121/250000)), ((425167/1000000),(762437/1000000)), ((458513/1000000),(207121/250000)), ((43301/200000),(122303/200000)), ((43301/200000),(11737/20000)), ((565691/1000000),(220/251)), ((26753/50000),(838323/1000000)), ((76471/125000),1), ((31/251),(113937/250000)), ((31/251),(521519/1000000)), ((198273/250000),1)]
def cutGroup1 : List Cut := [⟨5,9,true,(26753/50000)⟩, ⟨6,6,false,(122303/200000)⟩, ⟨7,8,true,(103579/200000)⟩, ⟨8,9,false,(838323/1000000)⟩, ⟨9,8,true,(565691/1000000)⟩, ⟨10,7,false,(11737/20000)⟩, ⟨11,3,false,(207121/250000)⟩, ⟨11,5,true,(458513/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(512091/1000000)), ((131919/1000000),(512091/1000000)), ((425167/1000000),(868081/1000000)), ((458513/1000000),(762437/1000000)), ((458513/1000000),(762437/1000000)), ((458513/1000000),(207121/250000)), ((43301/200000),(122303/200000)), ((43301/200000),(11737/20000)), ((565691/1000000),(220/251)), ((26753/50000),(838323/1000000)), ((76471/125000),1), ((31/251),(113937/250000)), ((131919/1000000),(521519/1000000)), ((198273/250000),1)]
def cutGroup2 : List Cut := [⟨12,2,true,(425167/1000000)⟩, ⟨13,2,false,(868081/1000000)⟩, ⟨14,12,true,(131919/1000000)⟩, ⟨15,1,true,(131919/1000000)⟩, ⟨16,3,false,(762437/1000000)⟩, ⟨16,4,true,(458513/1000000)⟩, ⟨17,1,false,(512091/1000000)⟩, ⟨18,0,false,(512091/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12633/100000),(512091/1000000)), ((132449/1000000),(512091/1000000)), ((216763/500000),(868081/1000000)), ((124701/250000),(762437/1000000)), ((458513/1000000),(762437/1000000)), ((458513/1000000),(207121/250000)), ((43301/200000),(122303/200000)), ((43301/200000),(11737/20000)), ((565691/1000000),(220/251)), ((26753/50000),(838323/1000000)), ((76471/125000),1), ((126421/1000000),(19099/50000)), ((132449/1000000),(7506/15625)), ((198273/250000),1)]
def cutGroup3 : List Cut := [⟨19,0,true,(12633/100000)⟩, ⟨20,1,true,(132449/1000000)⟩, ⟨0,3,true,(124701/250000)⟩, ⟨0,11,false,(19099/50000)⟩, ⟨21,12,true,(132449/1000000)⟩, ⟨22,11,true,(126421/1000000)⟩, ⟨23,2,true,(216763/500000)⟩, ⟨1,12,false,(7506/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12633/100000),(512091/1000000)), ((132449/1000000),(512091/1000000)), ((216763/500000),(426889/500000)), ((124701/250000),(762437/1000000)), ((458513/1000000),(43349/62500)), ((458513/1000000),(147627/200000)), ((43301/200000),(122303/200000)), ((43301/200000),(11737/20000)), ((565691/1000000),(220/251)), ((26753/50000),(838323/1000000)), ((649431/1000000),1), ((126421/1000000),(381033/1000000)), ((132449/1000000),(214343/500000)), ((103539/125000),1)]
def cutGroup4 : List Cut := [⟨1,13,true,(49997/62500)⟩, ⟨2,12,false,(214343/500000)⟩, ⟨24,2,false,(426889/500000)⟩, ⟨24,10,true,(649431/1000000)⟩, ⟨3,4,false,(43349/62500)⟩, ⟨3,11,false,(381033/1000000)⟩, ⟨4,5,false,(147627/200000)⟩, ⟨4,13,true,(103539/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12633/100000),(512091/1000000)), ((132449/1000000),(512091/1000000)), ((216763/500000),(426889/500000)), ((124701/250000),(762437/1000000)), ((458513/1000000),(43349/62500)), ((458513/1000000),(147627/200000)), ((225449/1000000),(525601/1000000)), ((219349/1000000),(275337/500000)), ((612997/1000000),(220/251)), ((114861/200000),(780249/1000000)), ((649431/1000000),1), ((126421/1000000),(381033/1000000)), ((132449/1000000),(214343/500000)), ((103539/125000),1)]
def cutGroup5 : List Cut := [⟨5,9,true,(114861/200000)⟩, ⟨25,7,true,(219349/1000000)⟩, ⟨6,6,false,(525601/1000000)⟩, ⟨26,6,true,(225449/1000000)⟩, ⟨8,9,false,(780249/1000000)⟩, ⟨9,8,true,(612997/1000000)⟩, ⟨10,7,false,(139073/250000)⟩, ⟨27,7,false,(275337/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4029/31250),(512091/1000000)), ((152657/1000000),(512091/1000000)), ((458513/1000000),(847343/1000000)), ((124701/250000),(147627/200000)), ((458513/1000000),(43349/62500)), ((124701/250000),(147627/200000)), ((225449/1000000),(525601/1000000)), ((219349/1000000),(275337/500000)), ((612997/1000000),(220/251)), ((114861/200000),(780249/1000000)), ((649431/1000000),1), ((4029/31250),(381033/1000000)), ((152657/1000000),(214343/500000)), ((103539/125000),1)]
def cutGroup6 : List Cut := [⟨11,3,false,(147627/200000)⟩, ⟨11,5,true,(124701/250000)⟩, ⟨12,2,true,(458513/1000000)⟩, ⟨28,0,true,(4029/31250)⟩, ⟨29,11,true,(4029/31250)⟩, ⟨13,2,false,(847343/1000000)⟩, ⟨14,12,true,(152657/1000000)⟩, ⟨15,1,true,(152657/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((9053/62500),(57957/125000)), ((156753/1000000),(57957/125000)), ((124701/250000),(847343/1000000)), ((124701/250000),(43349/62500)), ((124701/250000),(43349/62500)), ((124701/250000),(147627/200000)), ((225449/1000000),(525601/1000000)), ((219349/1000000),(275337/500000)), ((612997/1000000),(220/251)), ((114861/200000),(780249/1000000)), ((649431/1000000),1), ((4029/31250),(381033/1000000)), ((152657/1000000),(214343/500000)), ((103539/125000),1)]
def cutGroup7 : List Cut := [⟨16,3,false,(43349/62500)⟩, ⟨16,4,true,(124701/250000)⟩, ⟨17,1,false,(57957/125000)⟩, ⟨18,0,false,(57957/125000)⟩, ⟨30,2,true,(124701/250000)⟩, ⟨19,0,true,(133873/1000000)⟩, ⟨31,0,true,(9053/62500)⟩, ⟨20,1,true,(156753/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((9053/62500),(57957/125000)), ((156753/1000000),(57957/125000)), ((124701/250000),(833607/1000000)), ((101877/200000),(43349/62500)), ((124701/250000),(125879/200000)), ((124701/250000),(147627/200000)), ((225449/1000000),(525601/1000000)), ((219349/1000000),(275337/500000)), ((612997/1000000),(220/251)), ((114861/200000),(780249/1000000)), ((365101/500000),1), ((134667/1000000),(313127/1000000)), ((156753/1000000),(359833/1000000)), ((103539/125000),1)]
def cutGroup8 : List Cut := [⟨0,3,true,(101877/200000)⟩, ⟨0,11,false,(313127/1000000)⟩, ⟨21,12,true,(156753/1000000)⟩, ⟨22,11,true,(134667/1000000)⟩, ⟨2,12,false,(359833/1000000)⟩, ⟨24,2,false,(833607/1000000)⟩, ⟨24,10,true,(365101/500000)⟩, ⟨3,4,false,(125879/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((9053/62500),(57957/125000)), ((156753/1000000),(57957/125000)), ((124701/250000),(833607/1000000)), ((101877/200000),(43349/62500)), ((124701/250000),(125879/200000)), ((124701/250000),(706447/1000000)), ((225449/1000000),(525601/1000000)), ((58839/250000),(108971/200000)), ((612997/1000000),(220/251)), ((59829/100000),(48173/62500)), ((365101/500000),(484203/500000)), ((134667/1000000),(140149/500000)), ((156753/1000000),(359833/1000000)), ((34597/40000),1)]
def cutGroup9 : List Cut := [⟨3,10,false,(484203/500000)⟩, ⟨3,11,false,(140149/500000)⟩, ⟨4,5,false,(706447/1000000)⟩, ⟨4,13,true,(34597/40000)⟩, ⟨32,9,false,(48173/62500)⟩, ⟨33,7,false,(108971/200000)⟩, ⟨5,9,true,(59829/100000)⟩, ⟨25,7,true,(58839/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((9053/62500),(57957/125000)), ((156753/1000000),(57957/125000)), ((124701/250000),(833607/1000000)), ((101877/200000),(43349/62500)), ((124701/250000),(125879/200000)), ((101877/200000),(706447/1000000)), ((249753/1000000),(2881/6250)), ((58839/250000),(119161/250000)), ((84691/125000),(220/251)), ((59829/100000),(733549/1000000)), ((365101/500000),(484203/500000)), ((687/5000),(140149/500000)), ((156753/1000000),(359833/1000000)), ((34597/40000),1)]
def cutGroup10 : List Cut := [⟨6,6,false,(2881/6250)⟩, ⟨26,6,true,(249753/1000000)⟩, ⟨8,9,false,(733549/1000000)⟩, ⟨9,8,true,(84691/125000)⟩, ⟨10,7,false,(53591/100000)⟩, ⟨27,7,false,(119161/250000)⟩, ⟨11,5,true,(101877/200000)⟩, ⟨29,11,true,(687/5000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((9053/62500),(408957/1000000)), ((82799/500000),(408957/1000000)), ((124701/250000),(83279/100000)), ((101877/200000),(125879/200000)), ((101877/200000),(125879/200000)), ((101877/200000),(706447/1000000)), ((249753/1000000),(2881/6250)), ((58839/250000),(119161/250000)), ((84691/125000),(220/251)), ((59829/100000),(733549/1000000)), ((365101/500000),(484203/500000)), ((687/5000),(140149/500000)), ((82799/500000),(359833/1000000)), ((34597/40000),1)]
def cutGroup11 : List Cut := [⟨13,2,false,(83279/100000)⟩, ⟨14,0,false,(223997/500000)⟩, ⟨14,12,true,(82799/500000)⟩, ⟨15,1,true,(82799/500000)⟩, ⟨16,3,false,(125879/200000)⟩, ⟨16,4,true,(101877/200000)⟩, ⟨17,1,false,(408957/1000000)⟩, ⟨18,0,false,(408957/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨34,2,false,(162881/200000)⟩, ⟨30,2,true,(101877/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  exact coordinate_bounds p hbox hs hstate103


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((2452705299/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-164557564457/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((973777/251000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-60450240913/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-13327042019071/62750000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-12008260873/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-53434462769/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1013669031/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-35984509047/100000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-12523390287/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3837035639809/62750000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-52336834027/200000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1937/40000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-3377222047/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-212609989347/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-75208735601/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-18398799193/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2170883337/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((791206647/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (98123/200000)⟩, ⟨areaIndex (4,1,8), false, (64097934437/125000000000)⟩, ⟨areaIndex (4,5,8), false, (68273722943/200000000000)⟩, ⟨areaIndex (4,5,7), false, (26954063027/200000000000)⟩, ⟨areaIndex (4,5,1), false, (98123/200000)⟩, ⟨areaIndex (3,1,8), false, (467053605117/1000000000000)⟩, ⟨areaIndex (3,4,1), false, (33359893349/50000000000)⟩, ⟨areaIndex (3,4,5), false, (98123/200000)⟩, ⟨areaIndex (2,1,9), false, (19196698563/50000000000)⟩, ⟨areaIndex (2,5,9), false, (463797/1000000)⟩, ⟨areaIndex (2,4,5), false, (131856411801/200000000000)⟩, ⟨areaIndex (2,3,4), false, (81671176353/200000000000)⟩, ⟨areaIndex (0,4,8), false, (121257620457/250000000000)⟩, ⟨areaIndex (0,2,4), false, (249553331583/500000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (431426896071/1000000000000)⟩, ⟨areaIndex (5,1,7), true, (90916256847/500000000000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,7), true, (78081894741/200000000000)⟩, ⟨areaIndex (3,5,1), true, (101877/200000)⟩, ⟨areaIndex (3,4,9), true, (78415582719/200000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (101877/200000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,1), true, (101877/200000)⟩, ⟨areaIndex (2,4,5), true, (45230042499/100000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,8,9), true, (177127209309/500000000000)⟩, ⟨areaIndex (0,7,9), true, (12008260873/62500000000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (497117745401/1000000000000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (45230042499/100000000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (98123/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((98123/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (64097934437/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((64097934437/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (68273722943/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((68273722943/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (26954063027/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((26954063027/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (98123/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((98123/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (467053605117/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((467053605117/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (33359893349/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((33359893349/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (98123/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((98123/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (19196698563/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((19196698563/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (463797/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((463797/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (131856411801/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((131856411801/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (81671176353/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((81671176353/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (121257620457/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((121257620457/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (249553331583/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((249553331583/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (431426896071/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-431426896071/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (90916256847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-90916256847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,7) false (78081894741/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-78081894741/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (101877/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-101877/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (78415582719/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-78415582719/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (101877/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-101877/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (101877/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-101877/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (45230042499/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-45230042499/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (177127209309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-177127209309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,7,9) true (12008260873/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
              [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-12008260873/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (497117745401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-497117745401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (45230042499/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-45230042499/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,5,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,4,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,2,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 3 4 5 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 4 9 5 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 5 8 4 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,8)
def clause : Clause := [(rel.index facts false).getD []]
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 46, 44], ⟨areaIndex (2,4,6), false, (313107/1000000)⟩⟩, ⟨.polynomial 1, [44, 40, 19], ⟨areaIndex (0,4,9), true, (94533/250000)⟩⟩, ⟨.polynomial 2, [11, 33, 32], ⟨areaIndex (5,6,9), false, (277797/1000000)⟩⟩, ⟨.polynomial 3, [25, 22, 20], ⟨areaIndex (4,5,1), true, (45979/125000)⟩⟩, ⟨.polynomial 3, [8, 26, 23], ⟨areaIndex (5,1,7), false, (60923/200000)⟩⟩, ⟨.polynomial 4, [7, 27, 20], ⟨areaIndex (4,7,8), false, (155369/1000000)⟩⟩, ⟨.polynomial 5, [6, 25, 24], ⟨areaIndex (1,7,9), false, (60923/200000)⟩⟩, ⟨.polynomial 6, [52, 47, 51, 49, 19], ⟨areaIndex (0,5,6), true, (182041/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,6), true, (182041/1000000)⟩, ⟨areaIndex (1,7,9), false, (60923/200000)⟩, ⟨areaIndex (4,7,8), false, (155369/1000000)⟩, ⟨areaIndex (5,1,7), false, (60923/200000)⟩, ⟨areaIndex (4,5,1), true, (45979/125000)⟩, ⟨areaIndex (5,6,9), false, (277797/1000000)⟩, ⟨areaIndex (0,4,9), true, (94533/250000)⟩, ⟨areaIndex (2,4,6), false, (313107/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [52, 46, 6, 48, 20], ⟨areaIndex (0,6,9), true, (35107/250000)⟩⟩, ⟨.polynomial 8, [57, 42, 56, 46, 22], ⟨areaIndex (2,3,1), true, (28061/250000)⟩⟩, ⟨.polynomial 9, [44, 40, 42, 41, 19], ⟨areaIndex (2,4,6), true, (114927/500000)⟩⟩, ⟨.polynomial 9, [45, 41, 43, 42, 10], ⟨areaIndex (2,5,9), true, (340477/1000000)⟩⟩, ⟨.polynomial 10, [2, 40, 47, 41, 17], ⟨areaIndex (2,3,4), true, (123779/1000000)⟩⟩, ⟨.polynomial 10, [3, 41, 48, 42, 24], ⟨areaIndex (3,1,8), true, (141571/1000000)⟩⟩, ⟨.polynomial 11, [1, 35, 48, 42, 21], ⟨areaIndex (2,4,8), true, (156127/1000000)⟩⟩, ⟨.polynomial 12, [0, 35, 47, 36, 25], ⟨areaIndex (4,8,9), true, (63143/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,8,9), true, (63143/200000)⟩, ⟨areaIndex (2,4,8), true, (156127/1000000)⟩, ⟨areaIndex (3,1,8), true, (141571/1000000)⟩, ⟨areaIndex (2,3,4), true, (123779/1000000)⟩, ⟨areaIndex (2,5,9), true, (340477/1000000)⟩, ⟨areaIndex (2,4,6), true, (114927/500000)⟩, ⟨areaIndex (2,3,1), true, (28061/250000)⟩, ⟨areaIndex (0,6,9), true, (35107/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [45, 37, 44, 12, 17], ⟨areaIndex (3,4,5), true, (171931/500000)⟩⟩, ⟨.polynomial 13, [46, 38, 45, 13, 24], ⟨areaIndex (4,1,8), true, (359399/1000000)⟩⟩, ⟨.polynomial 14, [25, 12, 46, 40, 39], ⟨areaIndex (3,4,7), false, (242213/1000000)⟩⟩, ⟨.polynomial 15, [48, 37, 46, 38, 19], ⟨areaIndex (3,4,7), true, (170879/1000000)⟩⟩, ⟨.polynomial 16, [42, 2, 41, 39, 14], ⟨areaIndex (4,5,1), true, (382129/1000000)⟩⟩, ⟨.polynomial 17, [40, 5, 3, 39, 15], ⟨areaIndex (4,1,9), true, (202053/500000)⟩⟩, ⟨.polynomial 17, [41, 6, 4, 40, 22], ⟨areaIndex (4,7,8), true, (127973/1000000)⟩⟩, ⟨.polynomial 17, [23, 17, 5, 41, 42], ⟨areaIndex (4,8,9), false, (5753/12500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,8,9), false, (5753/12500)⟩, ⟨areaIndex (4,7,8), true, (127973/1000000)⟩, ⟨areaIndex (4,1,9), true, (202053/500000)⟩, ⟨areaIndex (4,5,1), true, (382129/1000000)⟩, ⟨areaIndex (3,4,7), true, (170879/1000000)⟩, ⟨areaIndex (3,4,7), false, (242213/1000000)⟩, ⟨areaIndex (4,1,8), true, (359399/1000000)⟩, ⟨areaIndex (3,4,5), true, (171931/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 17, [24, 18, 43, 8, 42], ⟨areaIndex (4,1,8), false, (125981/250000)⟩⟩, ⟨.polynomial 18, [4, 40, 47, 41, 27], ⟨areaIndex (5,1,7), true, (221639/1000000)⟩⟩, ⟨.polynomial 19, [73, 4, 67, 59, 34], ⟨areaIndex (0,4,1), true, (110637/500000)⟩⟩, ⟨.polynomial 20, [19, 57, 18, 58, 24], ⟨areaIndex (0,2,6), true, (21591/200000)⟩⟩, ⟨.polynomial 21, [8, 43, 51, 50, 22], ⟨areaIndex (3,5,7), true, (157951/1000000)⟩⟩, ⟨.polynomial 22, [9, 43, 0, 47, 32], ⟨areaIndex (3,7,9), true, (226913/1000000)⟩⟩, ⟨.polynomial 23, [55, 48, 0, 49, 23], ⟨areaIndex (3,4,7), true, (18847/100000)⟩⟩, ⟨.polynomial 23, [56, 49, 1, 50, 12], ⟨areaIndex (1,7,9), true, (118513/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,7,9), true, (118513/500000)⟩, ⟨areaIndex (3,4,7), true, (18847/100000)⟩, ⟨areaIndex (3,7,9), true, (226913/1000000)⟩, ⟨areaIndex (3,5,7), true, (157951/1000000)⟩, ⟨areaIndex (0,2,6), true, (21591/200000)⟩, ⟨areaIndex (0,4,1), true, (110637/500000)⟩, ⟨areaIndex (5,1,7), true, (221639/1000000)⟩, ⟨areaIndex (4,1,8), false, (125981/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 24, [3, 0, 57, 46, 27], ⟨areaIndex (3,7,9), true, (242097/1000000)⟩⟩, ⟨.polynomial 25, [52, 47, 51, 7, 26], ⟨areaIndex (4,5,7), true, (4803/50000)⟩⟩, ⟨.polynomial 26, [11, 48, 52, 49, 37], ⟨areaIndex (7,8,9), true, (30497/200000)⟩⟩, ⟨.polynomial 27, [29, 28, 54, 0, 53], ⟨areaIndex (1,7,8), false, (5569/15625)⟩⟩, ⟨.polynomial 28, [64, 52, 22, 57, 11], ⟨areaIndex (3,5,8), true, (79001/500000)⟩⟩, ⟨.polynomial 29, [61, 55, 4, 15, 30], ⟨areaIndex (3,4,9), true, (101587/250000)⟩⟩, ⟨.polynomial 30, [35, 51, 68, 83, 26, 82, 69], ⟨areaIndex (0,4,9), false, (698087/1000000)⟩⟩, ⟨.polynomial 31, [12, 69, 17, 11, 80, 28, 0], ⟨areaIndex (2,1,6), true, (3831/31250)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,6), true, (3831/31250)⟩, ⟨areaIndex (0,4,9), false, (698087/1000000)⟩, ⟨areaIndex (3,4,9), true, (101587/250000)⟩, ⟨areaIndex (3,5,8), true, (79001/500000)⟩, ⟨areaIndex (1,7,8), false, (5569/15625)⟩, ⟨areaIndex (7,8,9), true, (30497/200000)⟩, ⟨areaIndex (4,5,7), true, (4803/50000)⟩, ⟨areaIndex (3,7,9), true, (242097/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 32, [23, 70, 60, 76, 2, 71, 39], ⟨areaIndex (3,5,9), true, (62613/250000)⟩⟩, ⟨.polynomial 33, [23, 77, 27, 30, 69, 1, 47], ⟨areaIndex (2,6,8), true, (28989/250000)⟩⟩, ⟨.polynomial 34, [63, 72, 26, 73, 62, 0, 41], ⟨areaIndex (5,8,9), true, (42217/200000)⟩⟩, ⟨.polynomial 35, [17, 71, 58, 72, 59, 12, 50], ⟨areaIndex (1,7,8), true, (19019/62500)⟩⟩, ⟨.polynomial 36, [37, 51, 63, 3, 62, 70, 22], ⟨areaIndex (3,5,7), false, (194959/1000000)⟩⟩, ⟨.polynomial 37, [1, 65, 60, 23, 61, 63, 21], ⟨areaIndex (5,1,7), true, (9213/40000)⟩⟩, ⟨.polynomial 38, [75, 61, 32, 12, 74, 0, 1], ⟨areaIndex (4,1,8), true, (422613/1000000)⟩⟩, ⟨.polynomial 38, [76, 62, 33, 13, 75, 1, 22], ⟨areaIndex (3,5,7), true, (163501/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,7), true, (163501/1000000)⟩, ⟨areaIndex (4,1,8), true, (422613/1000000)⟩, ⟨areaIndex (5,1,7), true, (9213/40000)⟩, ⟨areaIndex (3,5,7), false, (194959/1000000)⟩, ⟨areaIndex (1,7,8), true, (19019/62500)⟩, ⟨areaIndex (5,8,9), true, (42217/200000)⟩, ⟨areaIndex (2,6,8), true, (28989/250000)⟩, ⟨areaIndex (3,5,9), true, (62613/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 39, [67, 5, 66, 64, 26, 63, 41], ⟨areaIndex (4,5,8), true, (19971/62500)⟩⟩, ⟨.polynomial 39, [42, 51, 68, 6, 27, 64, 67], ⟨areaIndex (5,1,8), false, (502939/1000000)⟩⟩, ⟨.polynomial 40, [57, 14, 13, 69, 78, 4, 1], ⟨areaIndex (3,1,7), false, (21711/50000)⟩⟩, ⟨.polynomial 41, [77, 3, 0], ⟨areaIndex (5,1,7), true, (119333/500000)⟩⟩, ⟨.polynomial 42, [18, 71, 0], ⟨areaIndex (4,5,1), true, (213863/500000)⟩⟩, ⟨.polynomial 43, [55, 6, 3], ⟨areaIndex (4,5,1), false, (84339/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,5,1), false, (84339/200000)⟩, ⟨areaIndex (4,5,1), true, (213863/500000)⟩, ⟨areaIndex (5,1,7), true, (119333/500000)⟩, ⟨areaIndex (3,1,7), false, (21711/50000)⟩, ⟨areaIndex (5,1,8), false, (502939/1000000)⟩, ⟨areaIndex (4,5,8), true, (19971/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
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
  exact false_of_endpoints (index := areaIndex (4,5,1))
    (l := 1) (u := 0) (low := (213863/500000)) (high := (84339/200000))
    hstate6 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmmppmmm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
  exact Stage1.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmmm
