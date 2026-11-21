module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the HA/CR route rpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open MixedSigns.CR_HA (base)

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) false, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 4) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,5)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,2,5)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (2,6,5) false
    exact h
  let tb1 := (Bracket.fact (2,6,5) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 3) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,9)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,2,9)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (2,6,9) false
    exact h
  let tb2 := (Bracket.fact (2,6,9) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (2,7,8) false
    exact h
  let tb3 := (Bracket.fact (2,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 0) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,3,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb4 := (Bracket.fact (3,6,5) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,9)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,3,9)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb5 := (Bracket.fact (3,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (1,7,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,7,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (1,7,4) true
    change 0 < sarea (W 1) (W 7) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (1,7,4) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb7 := (Bracket.fact (7,2,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb9 := (Bracket.fact (4,6,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,4,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 4) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,6,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,4,0) false
    exact h
  let tb12 := (Bracket.fact (6,4,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb13 := (Bracket.fact (6,4,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 7) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (5,7,0) false
    exact h
  let tb14 := (Bracket.fact (5,7,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb15 := (Bracket.fact (6,8,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb16 := (Bracket.fact (6,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 7) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hQ 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,7,8)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,5,8) false
    exact h
  let tb17 := (Bracket.fact (7,5,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,0) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hQ 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,7,8)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,8) false
    exact h
  let tb19 := (Bracket.fact (7,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb20 := (Bracket.fact (7,9,4) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (7,8,9), true, (93/1000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (105001787101/607420000000)⟩, ⟨areaIndex (4,8,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (279/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,7,8), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (279/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (279/1000)⟩, ⟨areaIndex (0,1,8), true, (347/500)⟩, ⟨areaIndex (0,1,7), true, (279/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (0,1,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (0,7,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := earSupportTerms (0,8,4,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,6,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,1,8)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.quad (0,2,4,1) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C16.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C17.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 8 4 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,2,4,1) [6, 7] true (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 44, 15], ⟨areaIndex (0,6,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 0, [7, 45, 40], ⟨areaIndex (1,6,8), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [49, 30, 46, 32, 12], ⟨areaIndex (4,1,6), true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [47, 29, 45, 31, 13], ⟨areaIndex (1,6,8), true, (68553/500000)⟩⟩, ⟨.polynomial 3, [46, 21, 45, 22, 12], ⟨areaIndex (1,8,9), true, (42717/250000)⟩⟩, ⟨.polynomial 4, [49, 29, 44, 33, 3], ⟨areaIndex (0,3,6), true, (8513/62500)⟩⟩, ⟨.polynomial 5, [51, 24, 48, 27, 13], ⟨areaIndex (4,1,8), true, (128661/1000000)⟩⟩, ⟨.polynomial 6, [49, 20, 44, 3, 6], ⟨areaIndex (1,7,8), true, (136321/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,7,8), true, (136321/1000000)⟩, ⟨areaIndex (4,1,8), true, (128661/1000000)⟩, ⟨areaIndex (0,3,6), true, (8513/62500)⟩, ⟨areaIndex (1,8,9), true, (42717/250000)⟩, ⟨areaIndex (1,6,8), true, (68553/500000)⟩, ⟨areaIndex (4,1,6), true, (99119/1000000)⟩, ⟨areaIndex (1,6,8), false, (380989/1000000)⟩, ⟨areaIndex (0,6,8), false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [43, 46, 28, 56, 41, 52, 10], ⟨areaIndex (0,4,6), true, (128681/1000000)⟩⟩, ⟨.polynomial 8, [0, 53, 6], ⟨areaIndex (0,4,1), true, (401/1250)⟩⟩, ⟨.polynomial 9, [54, 16, 6], ⟨areaIndex (0,6,8), false, (522883/1000000)⟩⟩, ⟨.polynomial 10, [17, 48, 3], ⟨areaIndex (0,1,7), false, (130917/250000)⟩⟩, ⟨.polynomial 11, [54, 17, 7], ⟨areaIndex (0,8,9), true, (431461/1000000)⟩⟩, ⟨.polynomial 12, [40, 36, 5], ⟨areaIndex (3,1,8), true, (322321/1000000)⟩⟩, ⟨.polynomial 13, [57, 25], ⟨areaIndex (2,1,7), true, (80399/500000)⟩⟩, ⟨.polynomial 14, [39, 4], ⟨areaIndex (0,3,8), true, (27279/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,8), true, (27279/200000)⟩, ⟨areaIndex (2,1,7), true, (80399/500000)⟩, ⟨areaIndex (3,1,8), true, (322321/1000000)⟩, ⟨areaIndex (0,8,9), true, (431461/1000000)⟩, ⟨areaIndex (0,1,7), false, (130917/250000)⟩, ⟨areaIndex (0,6,8), false, (522883/1000000)⟩, ⟨areaIndex (0,4,1), true, (401/1250)⟩, ⟨areaIndex (0,4,6), true, (128681/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [59, 21], ⟨areaIndex (0,7,9), true, (80399/500000)⟩⟩, ⟨.polynomial 16, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 17, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [29, 47, 63, 13, 1, 0], ⟨areaIndex (0,2,6), false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [30, 48, 64, 14, 29, 20], ⟨areaIndex (3,6,8), false, (576649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [31, 49, 65, 15, 11, 51], ⟨areaIndex (4,1,6), true, (105009/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [10, 38, 62, 66, 64, 14], ⟨areaIndex (1,6,8), true, (147459/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [11, 39, 63, 67, 10, 18, 35], ⟨areaIndex (6,8,9), true, (166937/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,8,9), true, (166937/1000000)⟩, ⟨areaIndex (1,6,8), true, (147459/1000000)⟩, ⟨areaIndex (4,1,6), true, (105009/1000000)⟩, ⟨areaIndex (3,6,8), false, (576649/1000000)⟩, ⟨areaIndex (0,2,6), false, (106957/500000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (0,7,9), true, (80399/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [30, 1, 63, 68, 30], ⟨areaIndex (0,6,8), false, (51253/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,7, false⟩, [30, 39, 63, 69, 68, 8], ⟨areaIndex (0,6,7), true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [1, 39, 63, 0, 16, 4, 19], ⟨areaIndex (4,1,7), true, (148519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 40, 64, 1, 69, 4], ⟨areaIndex (1,7,8), true, (30537/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [3, 41, 65, 2, 15, 4], ⟨areaIndex (7,8,9), true, (5429/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [33, 2, 14, 63, 65, 58, 15], ⟨areaIndex (3,7,8), true, (29333/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [33, 2, 62, 15, 63, 50, 49], ⟨areaIndex (4,7,9), true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,6, true⟩, [32, 2, 62, 63, 79, 70, 69], ⟨areaIndex (0,6,7), true, (22547/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,6,7), true, (22547/200000)⟩, ⟨areaIndex (4,7,9), true, (25367/200000)⟩, ⟨areaIndex (3,7,8), true, (29333/250000)⟩, ⟨areaIndex (7,8,9), true, (5429/50000)⟩, ⟨areaIndex (1,7,8), true, (30537/200000)⟩, ⟨areaIndex (4,1,7), true, (148519/1000000)⟩, ⟨areaIndex (0,6,7), true, (94371/1000000)⟩, ⟨areaIndex (0,6,8), false, (51253/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [11, 45, 2, 57, 62, 10, 25], ⟨areaIndex (4,1,7), true, (10021/62500)⟩⟩, ⟨.polynomial 18, [75, 38], ⟨areaIndex (0,8,9), true, (460923/1000000)⟩⟩, ⟨.polynomial 19, [25, 78, 12], ⟨areaIndex (0,4,1), true, (32669/100000)⟩⟩, ⟨.polynomial 20, [79, 3, 51], ⟨areaIndex (0,1,7), true, (59747/200000)⟩⟩, ⟨.polynomial 21, [42, 73, 8], ⟨areaIndex (0,1,7), false, (63413/125000)⟩⟩, ⟨.polynomial 22, [5, 74, 50], ⟨areaIndex (0,6,8), true, (59747/200000)⟩⟩, ⟨.polynomial 23, [72, 69, 7], ⟨areaIndex (2,4,9), true, (62567/200000)⟩⟩, ⟨.polynomial 24, [64, 9, 52], ⟨areaIndex (3,6,8), true, (75833/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,8), true, (75833/250000)⟩, ⟨areaIndex (2,4,9), true, (62567/200000)⟩, ⟨areaIndex (0,6,8), true, (59747/200000)⟩, ⟨areaIndex (0,1,7), false, (63413/125000)⟩, ⟨areaIndex (0,1,7), true, (59747/200000)⟩, ⟨areaIndex (0,4,1), true, (32669/100000)⟩, ⟨areaIndex (0,8,9), true, (460923/1000000)⟩, ⟨areaIndex (4,1,7), true, (10021/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [90, 82, 89, 24, 50], ⟨areaIndex (0,2,8), true, (29253/250000)⟩⟩, ⟨.polynomial 1, [6, 69, 85, 71, 51], ⟨areaIndex (4,1,6), true, (105839/1000000)⟩⟩, ⟨.polynomial 26, [7, 59, 83, 64, 50], ⟨areaIndex (4,1,9), true, (24561/250000)⟩⟩, ⟨.polynomial 27, [87, 15, 85, 59, 6], ⟨areaIndex (1,6,8), true, (9701/62500)⟩⟩, ⟨.polynomial 4, [88, 4, 6, 72, 42], ⟨areaIndex (0,3,6), true, (29393/200000)⟩⟩, ⟨.polynomial 6, [87, 58, 82, 1, 20], ⟨areaIndex (1,7,8), true, (38523/250000)⟩⟩, ⟨.polynomial 28, [83, 41, 12, 0, 52], ⟨areaIndex (7,8,9), true, (115427/1000000)⟩⟩, ⟨.polynomial 7, [82, 85, 4, 95, 8, 91, 49], ⟨areaIndex (0,4,6), true, (26999/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,6), true, (26999/200000)⟩, ⟨areaIndex (7,8,9), true, (115427/1000000)⟩, ⟨areaIndex (1,7,8), true, (38523/250000)⟩, ⟨areaIndex (0,3,6), true, (29393/200000)⟩, ⟨areaIndex (1,6,8), true, (9701/62500)⟩, ⟨areaIndex (4,1,9), true, (24561/250000)⟩, ⟨areaIndex (4,1,6), true, (105839/1000000)⟩, ⟨areaIndex (0,2,8), true, (29253/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [29, 90, 51], ⟨areaIndex (0,2,8), false, (39433/100000)⟩⟩, ⟨.polynomial 29, [30, 8, 91], ⟨areaIndex (2,1,8), true, (140503/250000)⟩⟩, ⟨.polynomial 8, [2, 94, 8], ⟨areaIndex (0,4,1), true, (166917/500000)⟩⟩, ⟨.polynomial 9, [95, 57, 7], ⟨areaIndex (0,6,8), false, (504773/1000000)⟩⟩, ⟨.polynomial 9, [96, 58, 14], ⟨areaIndex (1,6,8), false, (180627/500000)⟩⟩, ⟨.polynomial 10, [59, 90, 7], ⟨areaIndex (0,1,7), false, (505897/1000000)⟩⟩, ⟨.polynomial 12, [81, 24, 8], ⟨areaIndex (3,1,8), true, (45553/125000)⟩⟩, ⟨.polynomial 30, [36], ⟨areaIndex (2,4,1), true, (99/200)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,1), true, (99/200)⟩, ⟨areaIndex (3,1,8), true, (45553/125000)⟩, ⟨areaIndex (0,1,7), false, (505897/1000000)⟩, ⟨areaIndex (1,6,8), false, (180627/500000)⟩, ⟨areaIndex (0,6,8), false, (504773/1000000)⟩, ⟨areaIndex (0,4,1), true, (166917/500000)⟩, ⟨areaIndex (2,1,8), true, (140503/250000)⟩, ⟨areaIndex (0,2,8), false, (39433/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 13, [20, 37], ⟨areaIndex (2,1,7), true, (113011/500000)⟩⟩, ⟨.polynomial 14, [17, 5], ⟨areaIndex (0,3,8), true, (7683/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [68, 86, 102, 13, 7, 88], ⟨areaIndex (4,1,6), true, (53423/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [5, 75, 27, 103, 101, 13], ⟨areaIndex (1,6,8), true, (77953/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [6, 76, 28, 104, 26, 55, 13], ⟨areaIndex (6,8,9), true, (95647/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [67, 1, 23, 105, 67], ⟨areaIndex (0,6,8), false, (504083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [68, 16, 99, 26, 21, 12], ⟨areaIndex (2,7,8), true, (46679/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [1, 76, 100, 31, 43, 14], ⟨areaIndex (0,2,7), false, (144147/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,7), false, (144147/500000)⟩, ⟨areaIndex (2,7,8), true, (46679/500000)⟩, ⟨areaIndex (0,6,8), false, (504083/1000000)⟩, ⟨areaIndex (6,8,9), true, (95647/500000)⟩, ⟨areaIndex (1,6,8), true, (77953/500000)⟩, ⟨areaIndex (4,1,6), true, (53423/500000)⟩, ⟨areaIndex (0,3,8), true, (7683/50000)⟩, ⟨areaIndex (2,1,7), true, (113011/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 77, 101, 32, 106, 4], ⟨areaIndex (1,7,8), true, (78401/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [3, 78, 102, 33, 31, 4], ⟨areaIndex (7,8,9), true, (120329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 33, 9, 100, 102, 95, 11], ⟨areaIndex (3,7,8), true, (121799/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [70, 2, 4, 10, 28, 24, 86], ⟨areaIndex (4,7,9), true, (33663/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,6, true⟩, [69, 2, 99, 5, 116, 30, 106], ⟨areaIndex (0,6,7), true, (114829/1000000)⟩⟩, ⟨.polynomial 19, [21, 113, 10], ⟨areaIndex (0,4,1), true, (334841/1000000)⟩⟩, ⟨.polynomial 20, [114, 1, 86], ⟨areaIndex (0,1,7), true, (300829/1000000)⟩⟩, ⟨.polynomial 21, [77, 108, 6], ⟨areaIndex (0,1,7), false, (503187/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,7), false, (503187/1000000)⟩, ⟨areaIndex (0,1,7), true, (300829/1000000)⟩, ⟨areaIndex (0,4,1), true, (334841/1000000)⟩, ⟨areaIndex (0,6,7), true, (114829/1000000)⟩, ⟨areaIndex (4,7,9), true, (33663/250000)⟩, ⟨areaIndex (3,7,8), true, (121799/1000000)⟩, ⟨areaIndex (7,8,9), true, (120329/1000000)⟩, ⟨areaIndex (1,7,8), true, (78401/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [3, 109, 85], ⟨areaIndex (0,6,8), true, (300829/1000000)⟩⟩, ⟨.polynomial 23, [107, 104, 5], ⟨areaIndex (2,4,9), true, (80163/250000)⟩⟩, ⟨.polynomial 24, [99, 7, 87], ⟨areaIndex (3,6,8), true, (307799/1000000)⟩⟩, ⟨.polynomial 25, [125, 117, 124, 17, 85], ⟨areaIndex (0,2,8), true, (29861/250000)⟩⟩, ⟨.polynomial 1, [6, 104, 120, 106, 86], ⟨areaIndex (4,1,6), true, (26747/250000)⟩⟩, ⟨.polynomial 26, [7, 94, 118, 99, 85], ⟨areaIndex (4,1,9), true, (99393/1000000)⟩⟩, ⟨.polynomial 27, [122, 13, 120, 94, 6], ⟨areaIndex (1,6,8), true, (78623/500000)⟩⟩, ⟨.polynomial 4, [123, 4, 6, 107, 26], ⟨areaIndex (0,3,6), true, (156683/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,6), true, (156683/1000000)⟩, ⟨areaIndex (1,6,8), true, (78623/500000)⟩, ⟨areaIndex (4,1,9), true, (99393/1000000)⟩, ⟨areaIndex (4,1,6), true, (26747/250000)⟩, ⟨areaIndex (0,2,8), true, (29861/250000)⟩, ⟨areaIndex (3,6,8), true, (307799/1000000)⟩, ⟨areaIndex (2,4,9), true, (80163/250000)⟩, ⟨areaIndex (0,6,8), true, (300829/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 31, [126, 23, 9, 114, 16], ⟨areaIndex (4,1,7), true, (33991/200000)⟩⟩, ⟨.polynomial 6, [123, 94, 118, 2, 19], ⟨areaIndex (1,7,8), true, (157049/1000000)⟩⟩, ⟨.polynomial 7, [26, 120, 4, 130, 8, 126, 84], ⟨areaIndex (0,4,6), true, (18481/125000)⟩⟩, ⟨.polynomial 29, [64, 7, 125], ⟨areaIndex (2,1,8), true, (141111/250000)⟩⟩, ⟨.polynomial 8, [1, 128, 7], ⟨areaIndex (0,4,1), true, (86959/250000)⟩⟩, ⟨.polynomial 9, [129, 91, 6], ⟨areaIndex (0,6,8), false, (502743/1000000)⟩⟩, ⟨.polynomial 9, [130, 92, 13], ⟨areaIndex (1,6,8), false, (8979/25000)⟩⟩, ⟨.polynomial 10, [93, 124, 5], ⟨areaIndex (0,1,7), false, (25147/50000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,1,7), false, (25147/50000)⟩, ⟨areaIndex (1,6,8), false, (8979/25000)⟩, ⟨areaIndex (0,6,8), false, (502743/1000000)⟩, ⟨areaIndex (0,4,1), true, (86959/250000)⟩, ⟨areaIndex (2,1,8), true, (141111/250000)⟩, ⟨areaIndex (0,4,6), true, (18481/125000)⟩, ⟨areaIndex (1,7,8), true, (157049/1000000)⟩, ⟨areaIndex (4,1,7), true, (33991/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [115, 21, 6], ⟨areaIndex (3,1,8), true, (46481/125000)⟩⟩, ⟨.polynomial 13, [18, 70], ⟨areaIndex (2,1,7), true, (113803/500000)⟩⟩, ⟨.polynomial 14, [15, 4], ⟨areaIndex (0,3,8), true, (78267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [101, 119, 135, 11, 6, 121], ⟨areaIndex (4,1,6), true, (108819/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [4, 108, 23, 136, 134, 10], ⟨areaIndex (1,6,8), true, (157369/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 109, 24, 137, 59, 88, 27], ⟨areaIndex (6,8,9), true, (194847/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [100, 1, 21, 138, 100], ⟨areaIndex (0,6,8), false, (25131/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [101, 13, 132, 24, 19, 11], ⟨areaIndex (2,7,8), true, (757/8000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,7,8), true, (757/8000)⟩, ⟨areaIndex (0,6,8), false, (25131/50000)⟩, ⟨areaIndex (6,8,9), true, (194847/1000000)⟩, ⟨areaIndex (1,6,8), true, (157369/1000000)⟩, ⟨areaIndex (4,1,6), true, (108819/1000000)⟩, ⟨areaIndex (0,3,8), true, (78267/500000)⟩, ⟨areaIndex (2,1,7), true, (113803/500000)⟩, ⟨areaIndex (3,1,8), true, (46481/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [1, 109, 133, 27, 76, 47], ⟨areaIndex (0,2,7), false, (57597/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 110, 134, 28, 139, 4], ⟨areaIndex (1,7,8), true, (157529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [3, 111, 135, 29, 64, 4], ⟨areaIndex (7,8,9), true, (121337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [103, 18, 9, 133, 135, 128, 10], ⟨areaIndex (3,7,8), true, (122587/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [103, 2, 4, 10, 26, 22, 119], ⟨areaIndex (4,7,9), true, (136447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,6, true⟩, [102, 2, 132, 5, 149, 28, 139], ⟨areaIndex (0,6,7), true, (115051/1000000)⟩⟩, ⟨.polynomial 19, [19, 146, 10], ⟨areaIndex (0,4,1), true, (349667/1000000)⟩⟩, ⟨.polynomial 20, [147, 1, 119], ⟨areaIndex (0,1,7), true, (301051/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,1,7), true, (301051/1000000)⟩, ⟨areaIndex (0,4,1), true, (349667/1000000)⟩, ⟨areaIndex (0,6,7), true, (115051/1000000)⟩, ⟨areaIndex (4,7,9), true, (136447/1000000)⟩, ⟨areaIndex (3,7,8), true, (122587/1000000)⟩, ⟨areaIndex (7,8,9), true, (121337/1000000)⟩, ⟨areaIndex (1,7,8), true, (157529/1000000)⟩, ⟨areaIndex (0,2,7), false, (57597/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [110, 141, 6], ⟨areaIndex (0,1,7), false, (25123/50000)⟩⟩, ⟨.polynomial 22, [3, 142, 118], ⟨areaIndex (0,6,8), true, (301051/1000000)⟩⟩, ⟨.polynomial 23, [140, 137, 5], ⟨areaIndex (2,4,9), true, (322447/1000000)⟩⟩, ⟨.polynomial 24, [132, 7, 120], ⟨areaIndex (3,6,8), true, (308587/1000000)⟩⟩, ⟨.polynomial 25, [158, 150, 157, 17, 118], ⟨areaIndex (0,2,8), true, (119849/1000000)⟩⟩, ⟨.polynomial 1, [6, 137, 153, 139, 119], ⟨areaIndex (4,1,6), true, (109077/1000000)⟩⟩, ⟨.polynomial 26, [7, 127, 151, 132, 118], ⟨areaIndex (4,1,9), true, (50741/500000)⟩⟩, ⟨.polynomial 27, [155, 13, 153, 127, 6], ⟨areaIndex (1,6,8), true, (19701/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,6,8), true, (19701/125000)⟩, ⟨areaIndex (4,1,9), true, (50741/500000)⟩, ⟨areaIndex (4,1,6), true, (109077/1000000)⟩, ⟨areaIndex (0,2,8), true, (119849/1000000)⟩, ⟨areaIndex (3,6,8), true, (308587/1000000)⟩, ⟨areaIndex (2,4,9), true, (322447/1000000)⟩, ⟨areaIndex (0,6,8), true, (301051/1000000)⟩, ⟨areaIndex (0,1,7), false, (25123/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [156, 4, 6, 140, 25], ⟨areaIndex (0,3,6), true, (78929/500000)⟩⟩, ⟨.polynomial 31, [159, 23, 9, 147, 16], ⟨areaIndex (4,1,7), true, (170721/1000000)⟩⟩, ⟨.polynomial 6, [156, 127, 151, 2, 19], ⟨areaIndex (1,7,8), true, (157573/1000000)⟩⟩, ⟨.polynomial 7, [59, 153, 4, 163, 8, 159, 117], ⟨areaIndex (0,4,6), true, (37119/250000)⟩⟩, ⟨.polynomial 29, [97, 7, 158], ⟨areaIndex (2,1,8), true, (564849/1000000)⟩⟩, ⟨.polynomial 8, [1, 161, 7], ⟨areaIndex (0,4,1), true, (350553/1000000)⟩⟩, ⟨.polynomial 9, [162, 124, 6], ⟨areaIndex (0,6,8), false, (502381/1000000)⟩⟩, ⟨.polynomial 9, [163, 125, 13], ⟨areaIndex (1,6,8), false, (179469/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,6,8), false, (179469/500000)⟩, ⟨areaIndex (0,6,8), false, (502381/1000000)⟩, ⟨areaIndex (0,4,1), true, (350553/1000000)⟩, ⟨areaIndex (2,1,8), true, (564849/1000000)⟩, ⟨areaIndex (0,4,6), true, (37119/250000)⟩, ⟨areaIndex (1,7,8), true, (157573/1000000)⟩, ⟨areaIndex (4,1,7), true, (170721/1000000)⟩, ⟨areaIndex (0,3,6), true, (78929/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 10, [126, 157, 5], ⟨areaIndex (0,1,7), false, (31401/62500)⟩⟩, ⟨.polynomial 12, [148, 21, 6], ⟨areaIndex (3,1,8), true, (9329/25000)⟩⟩, ⟨.polynomial 13, [18, 103], ⟨areaIndex (2,1,7), true, (113887/500000)⟩⟩, ⟨.polynomial 14, [15, 4], ⟨areaIndex (0,3,8), true, (39261/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [134, 152, 168, 11, 6, 154], ⟨areaIndex (4,1,6), true, (54601/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [4, 141, 23, 169, 167, 10], ⟨areaIndex (1,6,8), true, (15763/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 142, 24, 170, 92, 121, 27], ⟨areaIndex (6,8,9), true, (97769/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [133, 1, 21, 171, 133], ⟨areaIndex (0,6,8), false, (502359/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,6,8), false, (502359/1000000)⟩, ⟨areaIndex (6,8,9), true, (97769/500000)⟩, ⟨areaIndex (1,6,8), true, (15763/100000)⟩, ⟨areaIndex (4,1,6), true, (54601/500000)⟩, ⟨areaIndex (0,3,8), true, (39261/250000)⟩, ⟨areaIndex (2,1,7), true, (113887/500000)⟩, ⟨areaIndex (3,1,8), true, (9329/25000)⟩, ⟨areaIndex (0,1,7), false, (31401/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [134, 13, 165, 24, 19, 11], ⟨areaIndex (2,7,8), true, (94843/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [1, 142, 166, 27, 109, 80], ⟨areaIndex (0,2,7), false, (28793/100000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 143, 167, 28, 172, 4], ⟨areaIndex (1,7,8), true, (157659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [3, 144, 168, 29, 97, 4], ⟨areaIndex (7,8,9), true, (15191/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [136, 18, 9, 166, 168, 161, 10], ⟨areaIndex (3,7,8), true, (61363/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [136, 2, 4, 10, 26, 22, 152], ⟨areaIndex (4,7,9), true, (137057/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,6, true⟩, [135, 2, 165, 5, 182, 28, 172], ⟨areaIndex (0,6,7), true, (4603/40000)⟩⟩, ⟨.polynomial 19, [19, 179, 10], ⟨areaIndex (0,4,1), true, (175339/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,1), true, (175339/500000)⟩, ⟨areaIndex (0,6,7), true, (4603/40000)⟩, ⟨areaIndex (4,7,9), true, (137057/1000000)⟩, ⟨areaIndex (3,7,8), true, (61363/500000)⟩, ⟨areaIndex (7,8,9), true, (15191/125000)⟩, ⟨areaIndex (1,7,8), true, (157659/1000000)⟩, ⟨areaIndex (0,2,7), false, (28793/100000)⟩, ⟨areaIndex (2,7,8), true, (94843/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [180, 1, 152], ⟨areaIndex (0,1,7), true, (12043/40000)⟩⟩, ⟨.polynomial 21, [143, 174, 6], ⟨areaIndex (0,1,7), false, (50233/100000)⟩⟩, ⟨.polynomial 22, [3, 175, 151], ⟨areaIndex (0,6,8), true, (12043/40000)⟩⟩, ⟨.polynomial 23, [173, 170, 5], ⟨areaIndex (2,4,9), true, (323057/1000000)⟩⟩, ⟨.polynomial 24, [165, 7, 153], ⟨areaIndex (3,6,8), true, (154363/500000)⟩⟩, ⟨.polynomial 25, [191, 183, 190, 17, 151], ⟨areaIndex (0,2,8), true, (119921/1000000)⟩⟩, ⟨.polynomial 1, [6, 170, 186, 172, 152], ⟨areaIndex (4,1,6), true, (109219/1000000)⟩⟩, ⟨.polynomial 26, [7, 160, 184, 165, 151], ⟨areaIndex (4,1,9), true, (12703/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,1,9), true, (12703/125000)⟩, ⟨areaIndex (4,1,6), true, (109219/1000000)⟩, ⟨areaIndex (0,2,8), true, (119921/1000000)⟩, ⟨areaIndex (3,6,8), true, (154363/500000)⟩, ⟨areaIndex (2,4,9), true, (323057/1000000)⟩, ⟨areaIndex (0,6,8), true, (12043/40000)⟩, ⟨areaIndex (0,1,7), false, (50233/100000)⟩, ⟨areaIndex (0,1,7), true, (12043/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [188, 13, 186, 160, 6], ⟨areaIndex (1,6,8), true, (157673/1000000)⟩⟩, ⟨.polynomial 4, [189, 4, 6, 173, 25], ⟨areaIndex (0,3,6), true, (78999/500000)⟩⟩, ⟨.polynomial 31, [192, 23, 9, 180, 16], ⟨areaIndex (4,1,7), true, (34163/200000)⟩⟩, ⟨.polynomial 6, [189, 160, 184, 2, 19], ⟨areaIndex (1,7,8), true, (157667/1000000)⟩⟩, ⟨.polynomial 7, [92, 186, 4, 196, 8, 192, 150], ⟨areaIndex (0,4,6), true, (74299/500000)⟩⟩, ⟨.polynomial 29, [130, 7, 191], ⟨areaIndex (2,1,8), true, (564921/1000000)⟩⟩, ⟨.polynomial 8, [1, 194, 7], ⟨areaIndex (0,4,1), true, (350817/1000000)⟩⟩, ⟨.polynomial 9, [195, 157, 6], ⟨areaIndex (0,6,8), false, (125579/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,6,8), false, (125579/250000)⟩, ⟨areaIndex (0,4,1), true, (350817/1000000)⟩, ⟨areaIndex (2,1,8), true, (564921/1000000)⟩, ⟨areaIndex (0,4,6), true, (74299/500000)⟩, ⟨areaIndex (1,7,8), true, (157667/1000000)⟩, ⟨areaIndex (4,1,7), true, (34163/200000)⟩, ⟨areaIndex (0,3,6), true, (78999/500000)⟩, ⟨areaIndex (1,6,8), true, (157673/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [196, 158, 13], ⟨areaIndex (1,6,8), false, (179457/500000)⟩⟩, ⟨.polynomial 10, [159, 190, 5], ⟨areaIndex (0,1,7), false, (251161/500000)⟩⟩, ⟨.polynomial 12, [181, 21, 6], ⟨areaIndex (3,1,8), true, (373393/1000000)⟩⟩, ⟨.polynomial 13, [18, 136], ⟨areaIndex (2,1,7), true, (14237/62500)⟩⟩, ⟨.polynomial 14, [15, 4], ⟨areaIndex (0,3,8), true, (78567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [167, 185, 201, 11, 6, 187], ⟨areaIndex (4,1,6), true, (109239/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [4, 174, 23, 202, 200, 10], ⟨areaIndex (1,6,8), true, (157677/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 175, 24, 203, 125, 154, 27], ⟨areaIndex (6,8,9), true, (97833/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (6,8,9), true, (97833/500000)⟩, ⟨areaIndex (1,6,8), true, (157677/1000000)⟩, ⟨areaIndex (4,1,6), true, (109239/1000000)⟩, ⟨areaIndex (0,3,8), true, (78567/500000)⟩, ⟨areaIndex (2,1,7), true, (14237/62500)⟩, ⟨areaIndex (3,1,8), true, (373393/1000000)⟩, ⟨areaIndex (0,1,7), false, (251161/500000)⟩, ⟨areaIndex (1,6,8), false, (179457/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [166, 1, 21, 204, 166], ⟨areaIndex (0,6,8), false, (62789/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [167, 13, 198, 24, 19, 11], ⟨areaIndex (2,7,8), true, (47441/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [1, 175, 199, 27, 142, 113], ⟨areaIndex (0,2,7), false, (3599/12500)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 176, 200, 28, 205, 4], ⟨areaIndex (1,7,8), true, (78841/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [3, 177, 201, 29, 130, 4], ⟨areaIndex (7,8,9), true, (121563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [169, 18, 9, 199, 201, 194, 10], ⟨areaIndex (3,7,8), true, (491/4000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [169, 2, 4, 10, 26, 22, 185], ⟨areaIndex (4,7,9), true, (68597/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,6, true⟩, [168, 2, 198, 5, 215, 28, 205], ⟨areaIndex (0,6,7), true, (115077/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,6,7), true, (115077/1000000)⟩, ⟨areaIndex (4,7,9), true, (68597/500000)⟩, ⟨areaIndex (3,7,8), true, (491/4000)⟩, ⟨areaIndex (7,8,9), true, (121563/1000000)⟩, ⟨areaIndex (1,7,8), true, (78841/500000)⟩, ⟨areaIndex (0,2,7), false, (3599/12500)⟩, ⟨areaIndex (2,7,8), true, (47441/500000)⟩, ⟨areaIndex (0,6,8), false, (62789/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 19, [19, 212, 10], ⟨areaIndex (0,4,1), true, (350837/1000000)⟩⟩, ⟨.polynomial 20, [213, 1, 185], ⟨areaIndex (0,1,7), true, (301077/1000000)⟩⟩, ⟨.polynomial 21, [176, 207, 6], ⟨areaIndex (0,1,7), false, (502307/1000000)⟩⟩, ⟨.polynomial 22, [3, 208, 184], ⟨areaIndex (0,6,8), true, (301077/1000000)⟩⟩, ⟨.polynomial 23, [206, 203, 5], ⟨areaIndex (2,4,9), true, (161597/500000)⟩⟩, ⟨.polynomial 24, [198, 7, 186], ⟨areaIndex (3,6,8), true, (247/800)⟩⟩, ⟨.polynomial 25, [224, 216, 223, 17, 184], ⟨areaIndex (0,2,8), true, (59967/500000)⟩⟩, ⟨.polynomial 1, [6, 203, 219, 205, 185], ⟨areaIndex (4,1,6), true, (54621/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,1,6), true, (54621/500000)⟩, ⟨areaIndex (0,2,8), true, (59967/500000)⟩, ⟨areaIndex (3,6,8), true, (247/800)⟩, ⟨areaIndex (2,4,9), true, (161597/500000)⟩, ⟨areaIndex (0,6,8), true, (301077/1000000)⟩, ⟨areaIndex (0,1,7), false, (502307/1000000)⟩, ⟨areaIndex (0,1,7), true, (301077/1000000)⟩, ⟨areaIndex (0,4,1), true, (350837/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [7, 193, 217, 198, 184], ⟨areaIndex (4,1,9), true, (101647/1000000)⟩⟩, ⟨.polynomial 27, [221, 13, 219, 193, 6], ⟨areaIndex (1,6,8), true, (31537/200000)⟩⟩, ⟨.polynomial 4, [222, 4, 6, 206, 25], ⟨areaIndex (0,3,6), true, (31603/200000)⟩⟩, ⟨.polynomial 31, [225, 23, 9, 213, 16], ⟨areaIndex (4,1,7), true, (42707/250000)⟩⟩, ⟨.polynomial 6, [222, 193, 217, 2, 19], ⟨areaIndex (1,7,8), true, (39421/250000)⟩⟩, ⟨.polynomial 7, [125, 219, 4, 229, 8, 225, 183], ⟨areaIndex (0,4,6), true, (148623/1000000)⟩⟩, ⟨.polynomial 29, [163, 7, 224], ⟨areaIndex (2,1,8), true, (282467/500000)⟩⟩, ⟨.polynomial 8, [1, 227, 7], ⟨areaIndex (0,4,1), true, (70173/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,1), true, (70173/200000)⟩, ⟨areaIndex (2,1,8), true, (282467/500000)⟩, ⟨areaIndex (0,4,6), true, (148623/1000000)⟩, ⟨areaIndex (1,7,8), true, (39421/250000)⟩, ⟨areaIndex (4,1,7), true, (42707/250000)⟩, ⟨areaIndex (0,3,6), true, (31603/200000)⟩, ⟨areaIndex (1,6,8), true, (31537/200000)⟩, ⟨areaIndex (4,1,9), true, (101647/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 9, [228, 190, 12], ⟨areaIndex (1,6,8), false, (5608/15625)⟩⟩, ⟨.polynomial 10, [191, 222, 4], ⟨areaIndex (0,1,7), false, (100461/200000)⟩⟩, ⟨.polynomial 12, [213, 20, 5], ⟨areaIndex (3,1,8), true, (186717/500000)⟩⟩, ⟨.polynomial 13, [17, 168], ⟨areaIndex (2,1,7), true, (113897/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [198, 216, 232, 9, 4, 218], ⟨areaIndex (4,1,6), true, (54623/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 205, 21, 233, 231, 8], ⟨areaIndex (1,6,8), true, (78843/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [196, 0, 18, 234, 196], ⟨areaIndex (0,6,8), false, (502303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [197, 10, 228, 21, 16, 8], ⟨areaIndex (2,7,8), true, (94889/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,7,8), true, (94889/1000000)⟩, ⟨areaIndex (0,6,8), false, (502303/1000000)⟩, ⟨areaIndex (1,6,8), true, (78843/500000)⟩, ⟨areaIndex (4,1,6), true, (54623/500000)⟩, ⟨areaIndex (2,1,7), true, (113897/500000)⟩, ⟨areaIndex (3,1,8), true, (186717/500000)⟩, ⟨areaIndex (0,1,7), false, (100461/200000)⟩, ⟨areaIndex (1,6,8), false, (5608/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 205, 229, 24, 234, 2], ⟨areaIndex (1,7,8), true, (157687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [197, 13, 5, 227, 229, 222, 6], ⟨areaIndex (3,7,8), true, (24551/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [197, 1, 2, 6, 21, 17, 213], ⟨areaIndex (4,7,9), true, (17153/125000)⟩⟩, ⟨.polynomial 19, [13, 239, 6], ⟨areaIndex (0,4,1), true, (350869/1000000)⟩⟩, ⟨.polynomial 23, [230, 227, 1], ⟨areaIndex (2,4,9), true, (40403/125000)⟩⟩, ⟨.polynomial 24, [222, 3, 210], ⟨areaIndex (3,6,8), true, (61751/200000)⟩⟩, ⟨.polynomial 26, [2, 215, 239, 220, 206], ⟨areaIndex (4,1,9), true, (101651/1000000)⟩⟩, ⟨.polynomial 4, [243, 1, 27, 227, 14], ⟨areaIndex (0,3,6), true, (158017/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,3,6), true, (158017/1000000)⟩, ⟨areaIndex (4,1,9), true, (101651/1000000)⟩, ⟨areaIndex (3,6,8), true, (61751/200000)⟩, ⟨areaIndex (2,4,9), true, (40403/125000)⟩, ⟨areaIndex (0,4,1), true, (350869/1000000)⟩, ⟨areaIndex (4,7,9), true, (17153/125000)⟩, ⟨areaIndex (3,7,8), true, (24551/200000)⟩, ⟨areaIndex (1,7,8), true, (157687/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [144, 238, 1, 248, 3, 244, 202], ⟨areaIndex (0,4,6), true, (148629/1000000)⟩⟩, ⟨.polynomial 32, [1, 245, 229], ⟨areaIndex (0,3,1), true, (344017/1000000)⟩⟩, ⟨.polynomial 8, [1, 246, 13], ⟨areaIndex (0,4,1), true, (2807/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [213, 231, 247, 3, 0, 233], ⟨areaIndex (4,1,6), true, (109247/1000000)⟩⟩, ⟨.polynomial 19, [3, 248, 0], ⟨areaIndex (0,4,1), true, (87719/250000)⟩⟩, ⟨.polynomial 26, [0, 222, 246, 227, 213], ⟨areaIndex (4,1,9), true, (25413/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,1,9), true, (25413/250000)⟩, ⟨areaIndex (0,4,1), true, (87719/250000)⟩, ⟨areaIndex (4,1,6), true, (109247/1000000)⟩, ⟨areaIndex (0,4,1), true, (2807/8000)⟩, ⟨areaIndex (0,3,1), true, (344017/1000000)⟩, ⟨areaIndex (0,4,6), true, (148629/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-344017/1000000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-460923/1000000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-25413/250000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (344017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((344017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,8,9), true, (460923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((460923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,8), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (25413/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((25413/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def cuts : List Cut := [⟨0,0,false,(242001/500000)⟩, ⟨0,2,true,(456869/1000000)⟩, ⟨0,5,true,(257999/500000)⟩, ⟨1,13,true,(146107/250000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩, ⟨2,10,true,(921661/1000000)⟩, ⟨3,12,true,(370523/1000000)⟩, ⟨4,13,true,(692903/1000000)⟩]
def terminalBox : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((456869/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((921661/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((692903/1000000),1)]
theorem bounds_checked : refineBox coordinateFactors coarseBox cuts = some terminalBox := by
  decide +kernel

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound
    (p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon) hf bounds_checked
  exact factor5.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor5 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : False := by
  have hs := signs_hold p hc hAFP hAEQ hAPS hAQR hBEQ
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
  exact coordinate_false p hs hstate25

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmmp
