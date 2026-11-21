module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the BC/EF route Rppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.BC_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,2,8) true, Bracket.fact (1,8,7) true, Bracket.fact (8,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  have hbox := p.coarseBox_holds hP hQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb1 := (Bracket.fact (6,0,5) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb2 := (Bracket.fact (7,0,5) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (5,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (6,0,3) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (1,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb7 := (Bracket.fact (6,2,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb8 := (Bracket.fact (7,2,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,9,0) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,9,2) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,9,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,9,2) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb13 := (Bracket.fact (6,9,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb14 := (Bracket.fact (6,9,4) false) :: tb13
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
  have hf15 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 3) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,3,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 8 0 3 true
            [(-1,[0, 2]), (1,[0, 10]), (1,[2, 11])] ((31657/55000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 8) (W 0) (W 3) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,3,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb16 := (Bracket.fact (8,0,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,2,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,2,3,8⟩) ht17
      (by decide : Plucker.infer ⟨7,0,2,3,8⟩ tb17 = some (Bracket.fact (7,2,8) true))
  let tb18 := (Bracket.fact (7,2,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (279/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.supportQuad (4,0,2,3) [6, 7] true 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    support_quad_clause p.domain hs (4,0,2,3) [6, 7] true 1 (by decide +kernel) (by decide +kernel),
    signed_clause hs C12.terms (by simpa [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C13.terms (by
      have h := p.upper_area.1
      norm_num [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 48, 30], ⟨areaIndex (0,4,6), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [10, 44, 30], ⟨areaIndex (0,3,7), false, (65333/100000)⟩⟩, ⟨.polynomial 2, [53, 47, 52, 51, 12], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [52, 28, 51, 32, 1], ⟨areaIndex (3,4,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 4, [53, 20, 47, 0, 3], ⟨areaIndex (3,4,7), true, (7171/62500)⟩⟩, ⟨.polynomial 5, [2, 22, 45, 36, 6], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩, ⟨.polynomial 6, [29, 38, 40, 22, 41, 19, 11], ⟨areaIndex (1,6,7), true, (10771/100000)⟩⟩, ⟨.polynomial 7, [16, 55, 3], ⟨areaIndex (0,4,6), false, (634303/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,6), false, (634303/1000000)⟩, ⟨areaIndex (1,6,7), true, (10771/100000)⟩, ⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (3,4,7), true, (7171/62500)⟩, ⟨areaIndex (3,4,6), true, (112027/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (0,3,7), false, (65333/100000)⟩, ⟨areaIndex (0,4,6), false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [17, 51, 3], ⟨areaIndex (0,3,7), false, (315797/500000)⟩⟩, ⟨.polynomial 9, [35, 34, 2], ⟨areaIndex (3,1,7), true, (29371/100000)⟩⟩, ⟨.polynomial 10, [28, 26, 3], ⟨areaIndex (4,1,6), true, (29371/100000)⟩⟩, ⟨.polynomial 11, [60, 21], ⟨areaIndex (2,3,4), true, (130401/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨areaIndex (2,3,1), true, (130401/1000000)⟩⟩, ⟨.polynomial 13, [44], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [23, 9, 57, 61, 25, 21], ⟨areaIndex (2,3,7), false, (34743/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [6, 40, 54, 63, 64, 10], ⟨areaIndex (3,4,6), true, (119083/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,6), true, (119083/1000000)⟩, ⟨areaIndex (2,3,7), false, (34743/62500)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (130401/1000000)⟩, ⟨areaIndex (2,3,4), true, (130401/1000000)⟩, ⟨areaIndex (4,1,6), true, (29371/100000)⟩, ⟨areaIndex (3,1,7), true, (29371/100000)⟩, ⟨areaIndex (0,3,7), false, (315797/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [24, 40, 54, 64, 57, 6, 28], ⟨areaIndex (1,6,7), true, (125429/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [9, 33, 56, 60, 66, 1], ⟨areaIndex (3,4,7), true, (29803/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 43, 50, 55, 68, 15, 59], ⟨areaIndex (0,1,6), true, (95187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [21, 8, 45, 3, 28, 13], ⟨areaIndex (0,4,6), false, (621589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [22, 9, 46, 4, 23, 6], ⟨areaIndex (4,5,6), false, (119471/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [0, 34, 37, 42, 15, 63, 2], ⟨areaIndex (0,1,7), true, (12039/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [22, 34, 37, 40, 66, 3, 60], ⟨areaIndex (0,6,7), true, (58121/500000)⟩⟩, ⟨.polynomial 1, [32, 66, 5], ⟨areaIndex (0,3,7), false, (313559/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,7), false, (313559/500000)⟩, ⟨areaIndex (0,6,7), true, (58121/500000)⟩, ⟨areaIndex (0,1,7), true, (12039/125000)⟩, ⟨areaIndex (4,5,6), false, (119471/250000)⟩, ⟨areaIndex (0,4,6), false, (621589/1000000)⟩, ⟨areaIndex (0,1,6), true, (95187/1000000)⟩, ⟨areaIndex (3,4,7), true, (29803/250000)⟩, ⟨areaIndex (1,6,7), true, (125429/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 14, [72, 1, 49], ⟨areaIndex (0,3,7), true, (151121/500000)⟩⟩, ⟨.polynomial 15, [68, 2, 41], ⟨areaIndex (0,4,6), true, (151121/500000)⟩⟩, ⟨.polynomial 16, [52, 51, 9], ⟨areaIndex (3,1,7), true, (311429/1000000)⟩⟩, ⟨.polynomial 17, [45, 43, 10], ⟨areaIndex (4,1,6), true, (311429/1000000)⟩⟩, ⟨.polynomial 2, [79, 22, 78, 77, 38], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [78, 54, 77, 11, 5], ⟨areaIndex (3,4,6), true, (120597/1000000)⟩⟩, ⟨.polynomial 4, [79, 46, 73, 0, 10], ⟨areaIndex (3,4,7), true, (121877/1000000)⟩⟩, ⟨.polynomial 5, [2, 48, 71, 62, 32], ⟨areaIndex (0,4,1), true, (21621/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,1), true, (21621/200000)⟩, ⟨areaIndex (3,4,7), true, (121877/1000000)⟩, ⟨areaIndex (3,4,6), true, (120597/1000000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,1,6), true, (311429/1000000)⟩, ⟨areaIndex (3,1,7), true, (311429/1000000)⟩, ⟨areaIndex (0,4,6), true, (151121/500000)⟩, ⟨areaIndex (0,3,7), true, (151121/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 8, [41, 75, 1], ⟨areaIndex (0,3,7), false, (624453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [42, 2, 76, 8, 44, 40], ⟨areaIndex (2,3,7), false, (13849/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [1, 59, 11, 82, 83, 3], ⟨areaIndex (3,4,6), true, (30377/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [43, 59, 73, 83, 13, 8, 47], ⟨areaIndex (1,6,7), true, (128827/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [16, 52, 13, 79, 85, 1], ⟨areaIndex (3,4,7), true, (122013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 62, 69, 74, 87, 8, 15], ⟨areaIndex (0,1,6), true, (48043/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [40, 10, 64, 3, 47, 6], ⟨areaIndex (0,4,6), false, (618931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [41, 11, 65, 4, 42, 25], ⟨areaIndex (4,5,6), false, (238569/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,6), false, (238569/500000)⟩, ⟨areaIndex (0,4,6), false, (618931/1000000)⟩, ⟨areaIndex (0,1,6), true, (48043/500000)⟩, ⟨areaIndex (3,4,7), true, (122013/1000000)⟩, ⟨areaIndex (1,6,7), true, (128827/1000000)⟩, ⟨areaIndex (3,4,6), true, (30377/250000)⟩, ⟨areaIndex (2,3,7), false, (13849/25000)⟩, ⟨areaIndex (0,3,7), false, (624453/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [0, 53, 56, 61, 8, 82, 2], ⟨areaIndex (0,1,7), true, (19309/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [41, 53, 56, 59, 15, 3, 79], ⟨areaIndex (0,6,7), true, (14903/125000)⟩⟩, ⟨.polynomial 1, [51, 85, 5], ⟨areaIndex (0,3,7), false, (624317/1000000)⟩⟩, ⟨.polynomial 14, [91, 1, 68], ⟨areaIndex (0,3,7), true, (38153/125000)⟩⟩, ⟨.polynomial 15, [87, 2, 60], ⟨areaIndex (0,4,6), true, (38153/125000)⟩⟩, ⟨.polynomial 16, [71, 70, 9], ⟨areaIndex (3,1,7), true, (314827/1000000)⟩⟩, ⟨.polynomial 17, [64, 62, 10], ⟨areaIndex (4,1,6), true, (314827/1000000)⟩⟩, ⟨.polynomial 2, [98, 15, 97, 96, 57], ⟨areaIndex (0,3,1), true, (108109/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,1), true, (108109/1000000)⟩, ⟨areaIndex (4,1,6), true, (314827/1000000)⟩, ⟨areaIndex (3,1,7), true, (314827/1000000)⟩, ⟨areaIndex (0,4,6), true, (38153/125000)⟩, ⟨areaIndex (0,3,7), true, (38153/125000)⟩, ⟨areaIndex (0,3,7), false, (624317/1000000)⟩, ⟨areaIndex (0,6,7), true, (14903/125000)⟩, ⟨areaIndex (0,1,7), true, (19309/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 3, [97, 73, 96, 11, 5], ⟨areaIndex (3,4,6), true, (24311/200000)⟩⟩, ⟨.polynomial 4, [98, 65, 92, 0, 10], ⟨areaIndex (3,4,7), true, (7659/62500)⟩⟩, ⟨.polynomial 5, [2, 67, 90, 81, 51], ⟨areaIndex (0,4,1), true, (10811/100000)⟩⟩, ⟨.polynomial 8, [60, 94, 1], ⟨areaIndex (0,3,7), false, (311893/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [61, 2, 95, 8, 63, 59], ⟨areaIndex (2,3,7), false, (27689/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [1, 78, 11, 101, 102, 3], ⟨areaIndex (3,4,6), true, (60869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 78, 92, 102, 13, 8, 66], ⟨areaIndex (1,6,7), true, (64707/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [16, 71, 13, 98, 104, 1], ⟨areaIndex (3,4,7), true, (30643/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,7), true, (30643/250000)⟩, ⟨areaIndex (1,6,7), true, (64707/500000)⟩, ⟨areaIndex (3,4,6), true, (60869/500000)⟩, ⟨areaIndex (2,3,7), false, (27689/50000)⟩, ⟨areaIndex (0,3,7), false, (311893/500000)⟩, ⟨areaIndex (0,4,1), true, (10811/100000)⟩, ⟨areaIndex (3,4,7), true, (7659/62500)⟩, ⟨areaIndex (3,4,6), true, (24311/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 81, 88, 93, 106, 8, 15], ⟨areaIndex (0,1,6), true, (24033/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [59, 10, 83, 3, 66, 6], ⟨areaIndex (0,4,6), false, (309341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [60, 11, 84, 4, 61, 44], ⟨areaIndex (4,5,6), false, (119267/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [0, 72, 75, 80, 8, 101, 2], ⟨areaIndex (0,1,7), true, (24139/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [60, 72, 75, 78, 15, 3, 98], ⟨areaIndex (0,6,7), true, (59799/500000)⟩⟩, ⟨.polynomial 1, [70, 104, 5], ⟨areaIndex (0,3,7), false, (311879/500000)⟩⟩, ⟨.polynomial 14, [110, 1, 87], ⟨areaIndex (0,3,7), true, (152799/500000)⟩⟩, ⟨.polynomial 15, [106, 2, 79], ⟨areaIndex (0,4,6), true, (152799/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,6), true, (152799/500000)⟩, ⟨areaIndex (0,3,7), true, (152799/500000)⟩, ⟨areaIndex (0,3,7), false, (311879/500000)⟩, ⟨areaIndex (0,6,7), true, (59799/500000)⟩, ⟨areaIndex (0,1,7), true, (24139/250000)⟩, ⟨areaIndex (4,5,6), false, (119267/250000)⟩, ⟨areaIndex (0,4,6), false, (309341/500000)⟩, ⟨areaIndex (0,1,6), true, (24033/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 16, [90, 89, 9], ⟨areaIndex (3,1,7), true, (157707/500000)⟩⟩, ⟨.polynomial 17, [83, 81, 10], ⟨areaIndex (4,1,6), true, (157707/500000)⟩⟩, ⟨.polynomial 2, [117, 15, 116, 115, 76], ⟨areaIndex (0,3,1), true, (10811/100000)⟩⟩, ⟨.polynomial 3, [116, 92, 115, 11, 5], ⟨areaIndex (3,4,6), true, (121747/1000000)⟩⟩, ⟨.polynomial 4, [117, 84, 111, 0, 10], ⟨areaIndex (3,4,7), true, (61311/500000)⟩⟩, ⟨.polynomial 8, [78, 112, 0], ⟨areaIndex (0,3,7), false, (155927/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [79, 1, 113, 7, 81, 77], ⟨areaIndex (2,3,7), false, (553759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [1, 96, 10, 119, 120, 2], ⟨areaIndex (3,4,6), true, (24353/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,6), true, (24353/200000)⟩, ⟨areaIndex (2,3,7), false, (553759/1000000)⟩, ⟨areaIndex (0,3,7), false, (155927/250000)⟩, ⟨areaIndex (3,4,7), true, (61311/500000)⟩, ⟨areaIndex (3,4,6), true, (121747/1000000)⟩, ⟨areaIndex (0,3,1), true, (10811/100000)⟩, ⟨areaIndex (4,1,6), true, (157707/500000)⟩, ⟨areaIndex (3,1,7), true, (157707/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [80, 96, 110, 120, 12, 7, 84], ⟨areaIndex (1,6,7), true, (129511/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [15, 89, 12, 116, 122, 1], ⟨areaIndex (3,4,7), true, (981/8000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 99, 106, 111, 124, 7, 14], ⟨areaIndex (0,1,6), true, (48067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [77, 9, 101, 3, 84, 24], ⟨areaIndex (0,4,6), false, (154663/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [76, 88, 91, 94, 12, 1, 114], ⟨areaIndex (0,6,7), true, (29911/250000)⟩⟩, ⟨.polynomial 1, [86, 120, 3], ⟨areaIndex (0,3,7), false, (124741/200000)⟩⟩, ⟨.polynomial 14, [126, 1, 103], ⟨areaIndex (0,3,7), true, (76411/250000)⟩⟩, ⟨.polynomial 15, [122, 2, 95], ⟨areaIndex (0,4,6), true, (76411/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,6), true, (76411/250000)⟩, ⟨areaIndex (0,3,7), true, (76411/250000)⟩, ⟨areaIndex (0,3,7), false, (124741/200000)⟩, ⟨areaIndex (0,6,7), true, (29911/250000)⟩, ⟨areaIndex (0,4,6), false, (154663/250000)⟩, ⟨areaIndex (0,1,6), true, (48067/500000)⟩, ⟨areaIndex (3,4,7), true, (981/8000)⟩, ⟨areaIndex (1,6,7), true, (129511/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 16, [106, 105, 7], ⟨areaIndex (3,1,7), true, (315511/1000000)⟩⟩, ⟨.polynomial 17, [99, 97, 8], ⟨areaIndex (4,1,6), true, (315511/1000000)⟩⟩, ⟨.polynomial 3, [131, 107, 130, 8, 4], ⟨areaIndex (3,4,6), true, (60883/500000)⟩⟩, ⟨.polynomial 4, [132, 99, 126, 0, 7], ⟨areaIndex (3,4,7), true, (122631/1000000)⟩⟩, ⟨.polynomial 8, [93, 127, 0], ⟨areaIndex (0,3,7), false, (623699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [94, 1, 128, 6, 18, 87], ⟨areaIndex (3,1,7), false, (1986/3125)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [1, 111, 9, 134, 135, 2], ⟨areaIndex (3,4,6), true, (15221/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [95, 111, 125, 135, 27, 6, 99], ⟨areaIndex (1,6,7), true, (64763/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,6,7), true, (64763/500000)⟩, ⟨areaIndex (3,4,6), true, (15221/125000)⟩, ⟨areaIndex (3,1,7), false, (1986/3125)⟩, ⟨areaIndex (0,3,7), false, (623699/1000000)⟩, ⟨areaIndex (3,4,7), true, (122631/1000000)⟩, ⟨areaIndex (3,4,6), true, (60883/500000)⟩, ⟨areaIndex (4,1,6), true, (315511/1000000)⟩, ⟨areaIndex (3,1,7), true, (315511/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [90, 6, 114, 1, 97, 37], ⟨areaIndex (0,4,6), false, (618649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [91, 7, 115, 2, 91], ⟨areaIndex (4,1,6), false, (661727/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [90, 102, 105, 108, 10, 15, 128], ⟨areaIndex (0,6,7), true, (2393/20000)⟩⟩, ⟨.polynomial 15, [134, 0, 107], ⟨areaIndex (0,4,6), true, (6113/20000)⟩⟩, ⟨.polynomial 16, [118, 117, 4], ⟨areaIndex (3,1,7), true, (157763/500000)⟩⟩, ⟨.polynomial 4, [142, 109, 136, 6, 4], ⟨areaIndex (3,4,7), true, (15329/125000)⟩⟩, ⟨.polynomial 18, [107, 81, 126, 121, 127, 120, 8], ⟨areaIndex (2,5,6), true, (94799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [103, 119, 133, 143, 35, 2, 107], ⟨areaIndex (1,6,7), true, (129529/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,7), true, (129529/1000000)⟩, ⟨areaIndex (2,5,6), true, (94799/1000000)⟩, ⟨areaIndex (3,4,7), true, (15329/125000)⟩, ⟨areaIndex (3,1,7), true, (157763/500000)⟩, ⟨areaIndex (0,4,6), true, (6113/20000)⟩, ⟨areaIndex (0,6,7), true, (2393/20000)⟩, ⟨areaIndex (4,1,6), false, (661727/1000000)⟩, ⟨areaIndex (0,4,6), false, (618649/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 1,6, true⟩, [7, 112, 5, 139, 21, 6], ⟨areaIndex (1,6,7), false, (112081/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [97, 109, 112, 115, 5, 22, 135], ⟨areaIndex (0,6,7), true, (119651/1000000)⟩⟩, ⟨.polynomial 15, [141, 0, 114], ⟨areaIndex (0,4,6), true, (305651/1000000)⟩⟩, ⟨.polynomial 16, [125, 124, 3], ⟨areaIndex (3,1,7), true, (315529/1000000)⟩⟩, ⟨.polynomial 17, [118, 116, 4], ⟨areaIndex (4,1,6), true, (315529/1000000)⟩⟩, ⟨.polynomial 6, [124, 133, 135, 117, 136, 114, 4], ⟨areaIndex (2,4,5), true, (165773/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,4,5), true, (165773/1000000)⟩, ⟨areaIndex (4,1,6), true, (315529/1000000)⟩, ⟨areaIndex (3,1,7), true, (315529/1000000)⟩, ⟨areaIndex (0,4,6), true, (305651/1000000)⟩, ⟨areaIndex (0,6,7), true, (119651/1000000)⟩, ⟨areaIndex (1,6,7), false, (112081/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((721/1000),[]), (1,[3, 6])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-48067/500000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-15221/125000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-24139/250000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-94799/1000000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-315529/1000000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-305651/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (2,3,4,5) [6, 7] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 3]), ((32/125),[]), (-1,[1]), (-1,[3, 4])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (3,4,9,1) [6, 7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[13]), (-1,[3, 12]), (1,[2, 3]), (1,[5, 12]), (-1,[2, 5]), ((-93/125),[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (4,5,6,8) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[6]), ((551/1000),[]), (1,[6, 11]), (-1,[11]), (-1,[7, 10]), (1,[3, 10])]
namespace CoordinateRelation20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation21
def terms : SignedPoly := earSupportTerms (3,8,4,5,2) true (103408561/100000000)
end CoordinateRelation21
def factor21 : Polynomial := [((189/251),[2, 11]), ((7055548811/25100000000),[1, 11]), ((-103408561/100000000),[4, 11]), ((103408561/100000000),[10]), ((-103408561/100000000),[2])]
namespace CoordinateRelation22
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (103408561/100000000)
end CoordinateRelation22
def factor22 : Polynomial := [((-3955548811/25100000000),[1, 13]), ((220/251),[5, 12]), ((3955548811/25100000000),[1, 5]), ((-103408561/100000000),[5]), ((103408561/100000000),[13]), ((-103408561/100000000),[3, 12])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-315529/1000000),[])]
def factor28 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-15329/125000),[])]
def factor29 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (4,5,9,6) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[6, 13]), (1,[3, 6]), (1,[7, 12]), (-1,[7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state12, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (48067/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((48067/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (15221/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((15221/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (24139/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((24139/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (94799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((94799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (315529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((315529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (305651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((305651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,6,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation20.terms (by simpa [CoordinateRelation20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 2 true (3049/10000) (3049/10000) (4071/10000) (103408561/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,2) true (4071/10000) (165773/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,2), true, (165773/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (2,3,5), false, (189/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,5)) ≤ (((189/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,8)) :=
      Bracket.read_sound (b := (2,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 2 4 5 9 1 true (4071/10000) (3049/10000) (3049/10000) (103408561/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (4071/10000) (165773/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,4,5), true, (165773/1000000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,9), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,9,1), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (2,4,1), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (2,1,9)) :=
      Bracket.read_sound (b := (2,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (2,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,3,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,7), true, (315529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((315529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (15329/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((15329/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((365723/1000000),(135621/250000)), ((12367/100000),(150931/500000)), ((712047/1000000),(869211/1000000)), ((712047/1000000),(406543/500000)), ((712047/1000000),(406543/500000)), ((712047/1000000),(875477/1000000)), ((22379/50000),(525761/1000000)), ((39473/125000),(78793/200000)), ((318419/500000),(383121/500000)), ((476431/1000000),(173443/250000)), ((54407/62500),1), ((12907/62500),(89287/200000)), ((12367/100000),(497599/1000000)), ((42931/50000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((23343/55000),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((12767/100000),(12992/15625)), ((31/251),(333263/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,10,true,(611627/1000000)⟩, ⟨2,13,true,(552773/1000000)⟩, ⟨3,13,true,(611627/1000000)⟩, ⟨4,7,false,(333263/500000)⟩, ⟨5,6,true,(12767/100000)⟩, ⟨6,6,false,(12992/15625)⟩, ⟨7,1,false,(558181/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((255469/1000000),(12992/15625)), ((31/251),(65017/125000)), ((41/125),(220/251)), ((370523/1000000),(156699/200000)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨7,2,true,(441819/1000000)⟩, ⟨7,9,true,(370523/1000000)⟩, ⟨8,8,true,(12823/100000)⟩, ⟨9,6,true,(255469/1000000)⟩, ⟨10,8,true,(41/125)⟩, ⟨11,7,false,(280483/500000)⟩, ⟨12,9,false,(156699/200000)⟩, ⟨13,7,false,(65017/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(40133/100000)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((255469/1000000),(736279/1000000)), ((31/251),(65017/125000)), ((41/125),(220/251)), ((370523/1000000),(74633/100000)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((154787/250000),1)]
def cutGroup2 : List Cut := [⟨14,9,false,(74633/100000)⟩, ⟨15,5,true,(355343/500000)⟩, ⟨16,4,true,(355343/500000)⟩, ⟨17,1,false,(40133/100000)⟩, ⟨17,2,true,(262127/500000)⟩, ⟨18,13,true,(154787/250000)⟩, ⟨19,6,false,(736279/1000000)⟩, ⟨20,2,true,(355343/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(40133/100000)), ((355343/500000),(217629/250000)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((255469/1000000),(736279/1000000)), ((31/251),(65017/125000)), ((41/125),(220/251)), ((370523/1000000),(74633/100000)), ((86903/100000),1), ((19783/125000),(138761/250000)), ((31/251),(138761/250000)), ((401843/500000),1)]
def cutGroup3 : List Cut := [⟨21,10,true,(721071/1000000)⟩, ⟨22,13,true,(724319/1000000)⟩, ⟨23,11,true,(19783/125000)⟩, ⟨1,2,false,(217629/250000)⟩, ⟨1,10,true,(86903/100000)⟩, ⟨1,11,false,(138761/250000)⟩, ⟨2,13,true,(401843/500000)⟩, ⟨3,12,false,(138761/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(31657/55000)), ((31/251),(40133/100000)), ((355343/500000),(217629/250000)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((175339/500000),(7773/12500)), ((43941/200000),(490867/1000000)), ((41/125),(217629/250000)), ((23343/62500),(74633/100000)), ((86903/100000),1), ((19783/125000),(138761/250000)), ((31/251),(138761/250000)), ((857557/1000000),1)]
def cutGroup4 : List Cut := [⟨3,13,true,(857557/1000000)⟩, ⟨24,7,true,(7781/62500)⟩, ⟨4,6,false,(7773/12500)⟩, ⟨4,7,false,(490867/1000000)⟩, ⟨25,6,true,(175339/500000)⟩, ⟨25,7,true,(43941/200000)⟩, ⟨7,9,true,(23343/62500)⟩, ⟨26,8,false,(217629/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(31657/55000)), ((31/251),(40133/100000)), ((355343/500000),(217629/250000)), ((355343/500000),(217629/250000)), ((355343/500000),(217629/250000)), ((355343/500000),(220/251)), ((175339/500000),(7773/12500)), ((43941/200000),(457051/1000000)), ((43581/100000),(210489/250000)), ((23343/62500),(735937/1000000)), ((86903/100000),1), ((19783/125000),(138761/250000)), ((31/251),(138761/250000)), ((857557/1000000),1)]
def cutGroup5 : List Cut := [⟨27,8,true,(400317/1000000)⟩, ⟨28,8,false,(210489/250000)⟩, ⟨29,8,true,(103029/250000)⟩, ⟨10,8,true,(43581/100000)⟩, ⟨13,7,false,(457051/1000000)⟩, ⟨14,9,false,(735937/1000000)⟩, ⟨30,4,false,(217629/250000)⟩, ⟨16,3,false,(217629/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((7781/62500),(143167/250000)), ((12367/100000),(79027/200000)), ((355343/500000),(869211/1000000)), ((712047/1000000),(217629/250000)), ((355343/500000),(217629/250000)), ((355343/500000),(220/251)), ((175339/500000),(7773/12500)), ((43941/200000),(457051/1000000)), ((43581/100000),(210489/250000)), ((23343/62500),(735937/1000000)), ((86903/100000),1), ((3189/20000),(138761/250000)), ((12367/100000),(138761/250000)), ((857557/1000000),1)]
def cutGroup6 : List Cut := [⟨31,0,false,(143167/250000)⟩, ⟨17,1,false,(79027/200000)⟩, ⟨32,0,true,(7781/62500)⟩, ⟨33,1,true,(12367/100000)⟩, ⟨23,11,true,(3189/20000)⟩, ⟨0,3,true,(712047/1000000)⟩, ⟨34,12,true,(12367/100000)⟩, ⟨1,2,false,(869211/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((7781/62500),(143167/250000)), ((12367/100000),(79027/200000)), ((355343/500000),(869211/1000000)), ((712047/1000000),(106511/125000)), ((355343/500000),(406543/500000)), ((355343/500000),(875477/1000000)), ((175339/500000),(525761/1000000)), ((43941/200000),(457051/1000000)), ((43581/100000),(210489/250000)), ((23343/62500),(735937/1000000)), ((54407/62500),1), ((3189/20000),(274533/500000)), ((12367/100000),(274533/500000)), ((42931/50000),1)]
def cutGroup7 : List Cut := [⟨1,10,true,(54407/62500)⟩, ⟨1,11,false,(274533/500000)⟩, ⟨3,5,false,(875477/1000000)⟩, ⟨3,12,false,(274533/500000)⟩, ⟨3,13,true,(42931/50000)⟩, ⟨4,3,false,(106511/125000)⟩, ⟨4,4,false,(406543/500000)⟩, ⟨4,6,false,(525761/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7781/62500),(143167/250000)), ((12367/100000),(18601/50000)), ((355343/500000),(869211/1000000)), ((712047/1000000),(106511/125000)), ((355343/500000),(406543/500000)), ((355343/500000),(875477/1000000)), ((22379/50000),(525761/1000000)), ((39473/125000),(78793/200000)), ((43581/100000),(383121/500000)), ((476431/1000000),(735937/1000000)), ((54407/62500),1), ((3189/20000),(274533/500000)), ((12367/100000),(274533/500000)), ((42931/50000),1)]
def cutGroup8 : List Cut := [⟨4,7,false,(78793/200000)⟩, ⟨25,6,true,(22379/50000)⟩, ⟨25,7,true,(39473/125000)⟩, ⟨7,9,true,(23389/62500)⟩, ⟨28,8,false,(838253/1000000)⟩, ⟨35,1,false,(18601/50000)⟩, ⟨35,8,false,(383121/500000)⟩, ⟨35,9,true,(476431/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((365723/1000000),(143167/250000)), ((12367/100000),(150931/500000)), ((355343/500000),(869211/1000000)), ((712047/1000000),(406543/500000)), ((712047/1000000),(406543/500000)), ((712047/1000000),(875477/1000000)), ((22379/50000),(525761/1000000)), ((39473/125000),(78793/200000)), ((318419/500000),(383121/500000)), ((476431/1000000),(173443/250000)), ((54407/62500),1), ((12907/62500),(274533/500000)), ((12367/100000),(274533/500000)), ((42931/50000),1)]
def cutGroup9 : List Cut := [⟨29,8,true,(318419/500000)⟩, ⟨9,1,false,(150931/500000)⟩, ⟨13,0,true,(365723/1000000)⟩, ⟨14,9,false,(173443/250000)⟩, ⟨36,11,true,(12907/62500)⟩, ⟨15,5,true,(712047/1000000)⟩, ⟨16,3,false,(406543/500000)⟩, ⟨16,4,true,(712047/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨31,0,false,(135621/250000)⟩, ⟨19,11,false,(89287/200000)⟩, ⟨37,12,false,(497599/1000000)⟩, ⟨20,2,true,(712047/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state12, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAEP hAEQ hAPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  exact coordinate_bounds p hs hstate12


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,4,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-2287742751/50000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-288060431409/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-16307907803/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-2143744483/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-15986349561/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2442673469/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-15755832557/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((25101785053/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-99540627277/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-191167535197/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-56333258543/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-9600572391/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1272140057/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-37955060789/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-93143/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((10839/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((14370211897/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (3,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((13831380807/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (3,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-229315347829/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (4,6,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-43443989609/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (4,7,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-38771045907/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (5,6,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-276166893/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (5,7,8) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-11103610849/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb23 := (Bracket.fact (1,6,8) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-42408555841/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb24 := (Bracket.fact (6,8,9) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht24 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 0 true
            [(1,[0]), (-1,[0, 1]), (1,[1, 3])] ((156042115231/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 4) (W 0) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht24 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht24 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb25 := (Bracket.fact (2,4,7) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  have hf25 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht25 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht25 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht25 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 8 1 3 true
            [(-1,[2, 5]), (1,[5, 10]), (1,[2, 11])] ((284989465513/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 8) (W 1) (W 3) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht25 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht25 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb26 := (Bracket.fact (1,8,7) true) :: tb25
  have ht26 : AllHold (SFact.Holds W) tb26 :=
    List.forall_mem_cons.mpr ⟨hf25,ht25⟩
  exact ht26

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAEQ hAPR
  have hm := p.domain.triangle_checked (t := (4,5,6)) (sg := true)
    (ps := [7]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
      [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((273176115899/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig] at hm hcap
  linarith only [hm,hcap]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAEP hAEQ hAPR
  exact Stage1.excluded p hc hbox hEHP hEHQ hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmmp
