module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/EF route rmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmpp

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

open MixedSigns.AB_EF (base)

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb1 := (Bracket.fact (2,6,8) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (7,0,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (7,0,4) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb4 := (Bracket.fact (7,2,1) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (2,4,1)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb5 := (Bracket.fact (4,6,1) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,2,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,8,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (6,8,1) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (7,8,5) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb9 := (Bracket.fact (7,8,0) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb10 := (Bracket.fact (7,8,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,5,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,5,2) false
    exact h
  let tb11 := (Bracket.fact (6,5,2) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb12 := (Bracket.fact (6,5,3) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb13 := (Bracket.fact (6,5,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,9,0) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,0) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb16 := (Bracket.fact (6,9,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb17 := (Bracket.fact (6,9,3) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb18 := (Bracket.fact (6,9,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb19 := (Bracket.fact (6,9,4) false) :: tb18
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
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 5 1 0 3 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 2 3 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.supportPent (1,7,4,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C110

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,6,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 54, 29], ⟨areaIndex (0,1,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [58, 46, 56, 52, 9], ⟨areaIndex (0,2,5), true, (153241/500000)⟩⟩, ⟨.polynomial 1, [59, 47, 57, 53, 14], ⟨areaIndex (0,3,1), true, (9161/31250)⟩⟩, ⟨.polynomial 2, [60, 47, 1, 52, 12], ⟨areaIndex (0,2,8), true, (21231/200000)⟩⟩, ⟨.polynomial 3, [60, 49, 59, 52, 16], ⟨areaIndex (0,4,1), true, (150417/1000000)⟩⟩, ⟨.polynomial 4, [60, 49, 1, 50, 17], ⟨areaIndex (0,1,8), true, (11797/40000)⟩⟩, ⟨.polynomial 5, [57, 46, 3, 49, 13], ⟨areaIndex (0,5,1), true, (109379/1000000)⟩⟩, ⟨.polynomial 6, [55, 45, 54, 51, 12], ⟨areaIndex (0,5,6), true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,6), true, (120173/1000000)⟩, ⟨areaIndex (0,5,1), true, (109379/1000000)⟩, ⟨areaIndex (0,1,8), true, (11797/40000)⟩, ⟨areaIndex (0,4,1), true, (150417/1000000)⟩, ⟨areaIndex (0,2,8), true, (21231/200000)⟩, ⟨areaIndex (0,3,1), true, (9161/31250)⟩, ⟨areaIndex (0,2,5), true, (153241/500000)⟩, ⟨areaIndex (0,1,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [65, 40, 63, 44, 20], ⟨areaIndex (2,3,1), true, (9167/62500)⟩⟩, ⟨.polynomial 8, [65, 38, 63, 42, 20], ⟨areaIndex (2,4,6), true, (75469/500000)⟩⟩, ⟨.polynomial 9, [65, 41, 63, 42, 22], ⟨areaIndex (2,1,7), true, (8699/62500)⟩⟩, ⟨.polynomial 10, [68, 33, 62, 45, 14], ⟨areaIndex (0,3,8), true, (243/2500)⟩⟩, ⟨.polynomial 11, [7, 31, 58, 33, 18], ⟨areaIndex (4,1,8), true, (66543/500000)⟩⟩, ⟨.polynomial 12, [11, 36, 64, 44, 16], ⟨areaIndex (0,5,7), true, (123567/1000000)⟩⟩, ⟨.polynomial 13, [2, 33, 58, 39, 19], ⟨areaIndex (3,5,8), true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [48, 7, 44, 63, 5, 8, 27], ⟨areaIndex (4,1,6), true, (135449/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,6), true, (135449/1000000)⟩, ⟨areaIndex (3,5,8), true, (97719/1000000)⟩, ⟨areaIndex (0,5,7), true, (123567/1000000)⟩, ⟨areaIndex (4,1,8), true, (66543/500000)⟩, ⟨areaIndex (0,3,8), true, (243/2500)⟩, ⟨areaIndex (2,1,7), true, (8699/62500)⟩, ⟨areaIndex (2,4,6), true, (75469/500000)⟩, ⟨areaIndex (2,3,1), true, (9167/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [43, 2, 34, 67, 42, 9, 22], ⟨areaIndex (3,1,7), true, (184287/1000000)⟩⟩, ⟨.polynomial 16, [69, 46, 64, 8, 67, 50, 28], ⟨areaIndex (3,4,6), true, (182411/1000000)⟩⟩, ⟨.polynomial 17, [3, 73, 62, 9, 6, 50, 27], ⟨areaIndex (2,1,8), true, (87549/500000)⟩⟩, ⟨.polynomial 18, [66, 0, 57, 52, 65, 48, 30], ⟨areaIndex (4,6,8), true, (188511/1000000)⟩⟩, ⟨.polynomial 19, [59, 1, 57, 49, 58, 9, 31], ⟨areaIndex (6,7,8), true, (63653/500000)⟩⟩, ⟨.polynomial 20, [72, 50, 45, 75, 14, 56, 29], ⟨areaIndex (2,5,6), true, (17301/100000)⟩⟩, ⟨.polynomial 21, [51, 73, 64, 58, 76, 46, 33], ⟨areaIndex (3,5,6), true, (18741/62500)⟩⟩, ⟨.polynomial 22, [59, 41, 46, 56, 54, 50, 24], ⟨areaIndex (2,3,7), true, (18223/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,7), true, (18223/100000)⟩, ⟨areaIndex (3,5,6), true, (18741/62500)⟩, ⟨areaIndex (2,5,6), true, (17301/100000)⟩, ⟨areaIndex (6,7,8), true, (63653/500000)⟩, ⟨areaIndex (4,6,8), true, (188511/1000000)⟩, ⟨areaIndex (2,1,8), true, (87549/500000)⟩, ⟨areaIndex (3,4,6), true, (182411/1000000)⟩, ⟨areaIndex (3,1,7), true, (184287/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [55, 11, 38, 57, 54, 42, 25], ⟨areaIndex (2,7,8), true, (67579/500000)⟩⟩, ⟨.polynomial 24, [2, 43, 40, 52, 48, 9, 26], ⟨areaIndex (3,6,7), true, (13891/100000)⟩⟩, ⟨.polynomial 25, [19, 43, 20, 46, 70, 44, 26], ⟨areaIndex (0,4,7), true, (24339/200000)⟩⟩, ⟨.polynomial 26, [9, 20, 74, 51, 77, 48, 37], ⟨areaIndex (5,1,6), true, (101711/1000000)⟩⟩, ⟨.polynomial 27, [85, 0, 64, 70, 79, 57, 40], ⟨areaIndex (3,1,6), true, (36213/250000)⟩⟩, ⟨.polynomial 28, [59, 71, 73, 58, 25, 1, 41], ⟨areaIndex (1,6,8), true, (146791/1000000)⟩⟩, ⟨.polynomial 29, [49, 71, 74, 48, 76, 46, 36], ⟨areaIndex (1,7,8), true, (71839/500000)⟩⟩, ⟨.polynomial 30, [85, 78, 21], ⟨areaIndex (0,2,4), true, (168469/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,4), true, (168469/500000)⟩, ⟨areaIndex (1,7,8), true, (71839/500000)⟩, ⟨areaIndex (1,6,8), true, (146791/1000000)⟩, ⟨areaIndex (3,1,6), true, (36213/250000)⟩, ⟨areaIndex (5,1,6), true, (101711/1000000)⟩, ⟨areaIndex (0,4,7), true, (24339/200000)⟩, ⟨areaIndex (3,6,7), true, (13891/100000)⟩, ⟨areaIndex (2,7,8), true, (67579/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [86, 24, 10], ⟨areaIndex (0,2,5), true, (386183/1000000)⟩⟩, ⟨.polynomial 32, [83, 80, 15], ⟨areaIndex (0,3,4), true, (368411/1000000)⟩⟩, ⟨.polynomial 33, [84, 76, 5], ⟨areaIndex (0,3,1), true, (82713/250000)⟩⟩, ⟨.polynomial 34, [85, 74, 9], ⟨areaIndex (0,3,7), true, (32491/100000)⟩⟩, ⟨.polynomial 35, [9, 22, 56], ⟨areaIndex (0,4,5), true, (169131/500000)⟩⟩, ⟨.polynomial 36, [84, 75, 17], ⟨areaIndex (0,4,8), true, (374511/1000000)⟩⟩, ⟨.polynomial 37, [80, 76, 8], ⟨areaIndex (0,1,8), true, (332791/1000000)⟩⟩, ⟨.polynomial 38, [78, 77, 18], ⟨areaIndex (0,7,8), true, (156653/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,7,8), true, (156653/500000)⟩, ⟨areaIndex (0,1,8), true, (332791/1000000)⟩, ⟨areaIndex (0,4,8), true, (374511/1000000)⟩, ⟨areaIndex (0,4,5), true, (169131/500000)⟩, ⟨areaIndex (0,3,7), true, (32491/100000)⟩, ⟨areaIndex (0,3,1), true, (82713/250000)⟩, ⟨areaIndex (0,3,4), true, (368411/1000000)⟩, ⟨areaIndex (0,2,5), true, (386183/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [16, 71, 63], ⟨areaIndex (2,3,5), true, (36823/100000)⟩⟩, ⟨.polynomial 40, [72, 16, 55], ⟨areaIndex (2,5,8), true, (160579/500000)⟩⟩, ⟨.polynomial 41, [58, 56, 11], ⟨areaIndex (5,1,8), true, (164839/500000)⟩⟩, ⟨.polynomial 42, [5, 56], ⟨areaIndex (2,4,8), true, (30477/250000)⟩⟩, ⟨.polynomial 43, [5, 55], ⟨areaIndex (2,1,8), true, (959/5000)⟩⟩, ⟨.polynomial 44, [4, 47], ⟨areaIndex (2,3,4), true, (119863/1000000)⟩⟩, ⟨.polynomial 45, [101], ⟨areaIndex (0,5,1), true, (279/1000)⟩⟩, ⟨.polynomial 46, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (119863/1000000)⟩, ⟨areaIndex (2,1,8), true, (959/5000)⟩, ⟨areaIndex (2,4,8), true, (30477/250000)⟩, ⟨areaIndex (5,1,8), true, (164839/500000)⟩, ⟨areaIndex (2,5,8), true, (160579/500000)⟩, ⟨areaIndex (2,3,5), true, (36823/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [61, 27, 41, 103, 37, 83, 34], ⟨areaIndex (3,6,8), true, (94689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [61, 79, 92, 104, 18, 83], ⟨areaIndex (2,4,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [62, 80, 93, 105, 17, 5, 78], ⟨areaIndex (3,4,6), true, (238547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [63, 81, 94, 106, 103, 11, 76], ⟨areaIndex (3,5,6), true, (45019/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [64, 82, 95, 107, 17, 29, 36], ⟨areaIndex (3,6,7), true, (213287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [65, 83, 96, 108, 40, 85, 70], ⟨areaIndex (5,6,7), true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [66, 84, 97, 109, 99, 13, 12], ⟨areaIndex (5,6,8), true, (40299/100000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,8), true, (40299/100000)⟩, ⟨areaIndex (5,6,7), true, (99559/1000000)⟩, ⟨areaIndex (3,6,7), true, (213287/1000000)⟩, ⟨areaIndex (3,5,6), true, (45019/100000)⟩, ⟨areaIndex (3,4,6), true, (238547/1000000)⟩, ⟨areaIndex (2,4,6), true, (163371/1000000)⟩, ⟨areaIndex (3,6,8), true, (94689/1000000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 4, 103, 106, 9, 80, 77], ⟨areaIndex (5,1,6), true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 4, 49, 107, 19, 82, 76], ⟨areaIndex (4,6,8), true, (237591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [67, 81, 44, 22, 20, 83, 77], ⟨areaIndex (4,7,8), true, (122869/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [65, 79, 45, 32, 47, 84, 44], ⟨areaIndex (3,7,8), true, (47199/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [65, 2, 98, 107, 23, 104], ⟨areaIndex (0,5,6), true, (31873/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [66, 3, 99, 108, 70, 89, 46], ⟨areaIndex (3,5,6), false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [67, 4, 100, 109, 68, 13], ⟨areaIndex (4,5,6), false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 7, 101, 2, 120, 22, 97], ⟨areaIndex (2,3,6), true, (122203/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,6), true, (122203/1000000)⟩, ⟨areaIndex (4,5,6), false, (550313/1000000)⟩, ⟨areaIndex (3,5,6), false, (79083/125000)⟩, ⟨areaIndex (0,5,6), true, (31873/250000)⟩, ⟨areaIndex (3,7,8), true, (47199/500000)⟩, ⟨areaIndex (4,7,8), true, (122869/1000000)⟩, ⟨areaIndex (4,6,8), true, (237591/1000000)⟩, ⟨areaIndex (5,1,6), true, (36889/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 78, 24, 50, 121, 23, 98], ⟨areaIndex (2,3,7), true, (191381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [68, 88, 96, 0, 17, 77], ⟨areaIndex (0,2,7), false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [69, 89, 97, 1, 33, 117], ⟨areaIndex (0,5,7), true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [70, 90, 98, 2, 122, 32, 20], ⟨areaIndex (0,1,7), true, (71351/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [71, 91, 99, 3, 64, 56, 72], ⟨areaIndex (0,7,8), false, (634871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 14, 15, 92, 93, 12], ⟨areaIndex (5,1,7), true, (110169/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 0, 88, 90, 117, 9, 112], ⟨areaIndex (0,6,7), true, (98573/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [72, 1, 89, 91, 33, 115, 32], ⟨areaIndex (0,7,8), true, (199569/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,7,8), true, (199569/500000)⟩, ⟨areaIndex (0,6,7), true, (98573/1000000)⟩, ⟨areaIndex (5,1,7), true, (110169/1000000)⟩, ⟨areaIndex (0,7,8), false, (634871/1000000)⟩, ⟨areaIndex (0,1,7), true, (71351/250000)⟩, ⟨areaIndex (0,5,7), true, (133411/1000000)⟩, ⟨areaIndex (0,2,7), false, (550313/1000000)⟩, ⟨areaIndex (2,3,7), true, (191381/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [73, 2, 90, 92, 28, 30, 27], ⟨areaIndex (2,7,8), true, (82697/500000)⟩⟩, ⟨.polynomial 48, [127, 120, 22], ⟨areaIndex (0,2,4), true, (349371/1000000)⟩⟩, ⟨.polynomial 49, [128, 13, 52], ⟨areaIndex (0,2,5), true, (196751/500000)⟩⟩, ⟨.polynomial 50, [125, 122, 23], ⟨areaIndex (0,3,4), true, (424547/1000000)⟩⟩, ⟨.polynomial 51, [126, 5, 22], ⟨areaIndex (0,3,7), true, (20243/50000)⟩⟩, ⟨.polynomial 52, [50, 10, 97], ⟨areaIndex (0,4,5), true, (174053/500000)⟩⟩, ⟨.polynomial 53, [125, 116, 20], ⟨areaIndex (0,4,8), true, (423591/1000000)⟩⟩, ⟨.polynomial 54, [14, 110, 102], ⟨areaIndex (2,3,5), true, (377381/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,5), true, (377381/1000000)⟩, ⟨areaIndex (0,4,8), true, (423591/1000000)⟩, ⟨areaIndex (0,4,5), true, (174053/500000)⟩, ⟨areaIndex (0,3,7), true, (20243/50000)⟩, ⟨areaIndex (0,3,4), true, (424547/1000000)⟩, ⟨areaIndex (0,2,5), true, (196751/500000)⟩, ⟨areaIndex (0,2,4), true, (349371/1000000)⟩, ⟨areaIndex (2,7,8), true, (82697/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [111, 7, 94], ⟨areaIndex (2,5,8), true, (175697/500000)⟩⟩, ⟨.polynomial 56, [101, 99, 11], ⟨areaIndex (4,5,1), true, (296169/1000000)⟩⟩, ⟨.polynomial 2, [139, 126, 7, 70, 91], ⟨areaIndex (0,2,8), true, (58637/500000)⟩⟩, ⟨.polynomial 3, [9, 36, 138, 5, 95], ⟨areaIndex (0,4,1), true, (282023/1000000)⟩⟩, ⟨.polynomial 57, [139, 13, 138, 16, 18], ⟨areaIndex (0,1,6), true, (49103/500000)⟩⟩, ⟨.polynomial 6, [7, 123, 132, 129, 90], ⟨areaIndex (0,5,6), true, (32177/250000)⟩⟩, ⟨.polynomial 10, [143, 71, 137, 120, 89], ⟨areaIndex (0,3,8), true, (97783/1000000)⟩⟩, ⟨.polynomial 58, [11, 110, 10, 115, 96], ⟨areaIndex (3,4,7), true, (51047/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,4,7), true, (51047/500000)⟩, ⟨areaIndex (0,3,8), true, (97783/1000000)⟩, ⟨areaIndex (0,5,6), true, (32177/250000)⟩, ⟨areaIndex (0,1,6), true, (49103/500000)⟩, ⟨areaIndex (0,4,1), true, (282023/1000000)⟩, ⟨areaIndex (0,2,8), true, (58637/500000)⟩, ⟨areaIndex (4,5,1), true, (296169/1000000)⟩, ⟨areaIndex (2,5,8), true, (175697/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [13, 111, 139, 119, 91], ⟨areaIndex (0,5,7), true, (26863/200000)⟩⟩, ⟨.polynomial 13, [2, 108, 133, 114, 94], ⟨areaIndex (3,5,8), true, (97791/1000000)⟩⟩, ⟨.polynomial 15, [117, 1, 108, 141, 2, 43, 96], ⟨areaIndex (3,1,7), true, (217437/1000000)⟩⟩, ⟨.polynomial 59, [13, 125, 12, 11, 42, 43, 95], ⟨areaIndex (2,3,4), true, (74289/500000)⟩⟩, ⟨.polynomial 60, [16, 121, 119, 146, 8, 28, 100], ⟨areaIndex (2,4,6), true, (171847/1000000)⟩⟩, ⟨.polynomial 20, [144, 122, 117, 147, 46, 29, 101], ⟨areaIndex (2,5,6), true, (209257/1000000)⟩⟩, ⟨.polynomial 61, [3, 148, 26, 30, 17, 123, 102], ⟨areaIndex (2,6,7), true, (140533/1000000)⟩⟩, ⟨.polynomial 62, [17, 45, 114, 145, 16, 42, 99], ⟨areaIndex (3,4,6), true, (265041/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6), true, (265041/1000000)⟩, ⟨areaIndex (2,6,7), true, (140533/1000000)⟩, ⟨areaIndex (2,5,6), true, (209257/1000000)⟩, ⟨areaIndex (2,4,6), true, (171847/1000000)⟩, ⟨areaIndex (2,3,4), true, (74289/500000)⟩, ⟨areaIndex (3,1,7), true, (217437/1000000)⟩, ⟨areaIndex (3,5,8), true, (97791/1000000)⟩, ⟨areaIndex (0,5,7), true, (26863/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [18, 36, 115, 19, 17, 119, 100], ⟨areaIndex (3,4,7), true, (125393/1000000)⟩⟩, ⟨.polynomial 22, [17, 115, 120, 130, 128, 124, 98], ⟨areaIndex (2,3,7), true, (99063/500000)⟩⟩, ⟨.polynomial 25, [51, 39, 59, 118, 142, 116, 98], ⟨areaIndex (0,4,7), true, (154613/1000000)⟩⟩, ⟨.polynomial 64, [46, 20, 13, 124, 149, 118, 108], ⟨areaIndex (4,6,8), true, (241091/1000000)⟩⟩, ⟨.polynomial 65, [127, 45, 118, 47, 3, 43, 37], ⟨areaIndex (3,1,7), true, (110053/500000)⟩⟩, ⟨.polynomial 27, [158, 44, 21, 16, 152, 130, 113], ⟨areaIndex (3,1,6), true, (93513/500000)⟩⟩, ⟨.polynomial 28, [21, 17, 146, 131, 19, 45, 114], ⟨areaIndex (1,6,8), true, (19371/100000)⟩⟩, ⟨.polynomial 29, [122, 35, 147, 121, 24, 33, 109], ⟨areaIndex (1,7,8), true, (199639/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,7,8), true, (199639/1000000)⟩, ⟨areaIndex (1,6,8), true, (19371/100000)⟩, ⟨areaIndex (3,1,6), true, (93513/500000)⟩, ⟨areaIndex (3,1,7), true, (110053/500000)⟩, ⟨areaIndex (4,6,8), true, (241091/1000000)⟩, ⟨areaIndex (0,4,7), true, (154613/1000000)⟩, ⟨areaIndex (2,3,7), true, (99063/500000)⟩, ⟨areaIndex (3,4,7), true, (125393/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [161, 118, 24, 32, 29, 44, 113], ⟨areaIndex (2,7,8), true, (224099/1000000)⟩⟩, ⟨.polynomial 67, [57, 30, 114], ⟨areaIndex (2,3,5), false, (731993/1000000)⟩⟩, ⟨.polynomial 30, [160, 153, 13], ⟨areaIndex (0,2,4), true, (357847/1000000)⟩⟩, ⟨.polynomial 31, [161, 21, 13], ⟨areaIndex (0,2,5), true, (86193/200000)⟩⟩, ⟨.polynomial 68, [162, 23, 137], ⟨areaIndex (0,2,1), true, (142103/500000)⟩⟩, ⟨.polynomial 69, [163, 38, 14], ⟨areaIndex (0,2,7), true, (166053/500000)⟩⟩, ⟨.polynomial 32, [160, 157, 14], ⟨areaIndex (0,3,4), true, (451041/1000000)⟩⟩, ⟨.polynomial 33, [161, 26, 9], ⟨areaIndex (0,3,1), true, (47279/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,1), true, (47279/125000)⟩, ⟨areaIndex (0,3,4), true, (451041/1000000)⟩, ⟨areaIndex (0,2,7), true, (166053/500000)⟩, ⟨areaIndex (0,2,1), true, (142103/500000)⟩, ⟨areaIndex (0,2,5), true, (86193/200000)⟩, ⟨areaIndex (0,2,4), true, (357847/1000000)⟩, ⟨areaIndex (2,3,5), false, (731993/1000000)⟩, ⟨areaIndex (2,7,8), true, (224099/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [13, 23, 132], ⟨areaIndex (0,4,5), true, (47741/125000)⟩⟩, ⟨.polynomial 70, [0, 117, 64], ⟨areaIndex (0,4,8), false, (743567/1000000)⟩⟩, ⟨.polynomial 36, [161, 152, 14], ⟨areaIndex (0,4,8), true, (427091/1000000)⟩⟩, ⟨.polynomial 37, [30, 153, 12], ⟨areaIndex (0,1,8), true, (96229/250000)⟩⟩, ⟨.polynomial 39, [18, 147, 139], ⟨areaIndex (2,3,5), true, (192063/500000)⟩⟩, ⟨.polynomial 40, [148, 12, 131], ⟨areaIndex (2,5,8), true, (410099/1000000)⟩⟩, ⟨.polynomial 41, [48, 132, 14], ⟨areaIndex (5,1,8), true, (50351/125000)⟩⟩, ⟨.polynomial 71, [9, 50], ⟨areaIndex (0,2,8), true, (126001/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,8), true, (126001/1000000)⟩, ⟨areaIndex (5,1,8), true, (50351/125000)⟩, ⟨areaIndex (2,5,8), true, (410099/1000000)⟩, ⟨areaIndex (2,3,5), true, (192063/500000)⟩, ⟨areaIndex (0,1,8), true, (96229/250000)⟩, ⟨areaIndex (0,4,8), true, (427091/1000000)⟩, ⟨areaIndex (0,4,8), false, (743567/1000000)⟩, ⟨areaIndex (0,4,5), true, (47741/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [11], ⟨areaIndex (0,5,1), true, (142103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [133, 27, 35, 175, 34, 155, 31], ⟨areaIndex (3,6,8), true, (11887/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [133, 151, 37, 176, 11, 30, 149], ⟨areaIndex (3,4,6), true, (272669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [134, 152, 38, 177, 174, 6, 147], ⟨areaIndex (3,5,6), true, (7176/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [135, 153, 39, 178, 47, 26, 23], ⟨areaIndex (3,6,7), true, (247203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [136, 154, 40, 179, 36, 156, 55], ⟨areaIndex (5,6,7), true, (105549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [137, 155, 41, 180, 170, 8, 7], ⟨areaIndex (5,6,8), true, (466943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [138, 156, 42, 181, 55, 22, 23], ⟨areaIndex (6,7,8), true, (247989/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (6,7,8), true, (247989/1000000)⟩, ⟨areaIndex (5,6,8), true, (466943/1000000)⟩, ⟨areaIndex (5,6,7), true, (105549/1000000)⟩, ⟨areaIndex (3,6,7), true, (247203/1000000)⟩, ⟨areaIndex (3,5,6), true, (7176/15625)⟩, ⟨areaIndex (3,4,6), true, (272669/1000000)⟩, ⟨areaIndex (3,6,8), true, (11887/125000)⟩, ⟨areaIndex (0,5,1), true, (142103/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [138, 5, 175, 178, 7, 152, 46], ⟨areaIndex (5,1,6), true, (301067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [138, 5, 43, 179, 42, 133], ⟨areaIndex (0,6,8), false, (68541/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [139, 6, 44, 180, 15, 155, 149], ⟨areaIndex (4,6,8), true, (33507/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [140, 154, 42, 54, 44, 135], ⟨areaIndex (0,7,8), false, (126839/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [141, 155, 43, 55, 17, 157, 151], ⟨areaIndex (4,7,8), true, (2007/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [139, 153, 44, 34, 46, 158, 43], ⟨areaIndex (3,7,8), true, (47359/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [20, 3, 172, 181, 21, 178], ⟨areaIndex (0,5,6), true, (134569/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [21, 4, 173, 182, 144, 163, 45], ⟨areaIndex (3,5,6), false, (125913/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,5,6), false, (125913/200000)⟩, ⟨areaIndex (0,5,6), true, (134569/1000000)⟩, ⟨areaIndex (3,7,8), true, (47359/500000)⟩, ⟨areaIndex (4,7,8), true, (2007/15625)⟩, ⟨areaIndex (0,7,8), false, (126839/200000)⟩, ⟨areaIndex (4,6,8), true, (33507/125000)⟩, ⟨areaIndex (0,6,8), false, (68541/250000)⟩, ⟨areaIndex (5,1,6), true, (301067/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [22, 5, 174, 183, 142, 87], ⟨areaIndex (4,5,6), false, (548543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [141, 10, 175, 2, 194, 20, 171], ⟨areaIndex (2,3,6), true, (123889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [142, 152, 66, 49, 195, 21, 172], ⟨areaIndex (2,3,7), true, (225573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [7, 11, 177, 68, 71, 23], ⟨areaIndex (0,1,6), true, (101679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [34, 163, 171, 1, 32, 191], ⟨areaIndex (0,5,7), true, (142927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [35, 164, 172, 2, 32, 29, 20], ⟨areaIndex (0,1,7), true, (37019/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 16, 17, 165, 55, 146, 12], ⟨areaIndex (0,7,8), false, (39011/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 17, 18, 166, 167, 14], ⟨areaIndex (5,1,7), true, (115629/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,7), true, (115629/1000000)⟩, ⟨areaIndex (0,7,8), false, (39011/62500)⟩, ⟨areaIndex (0,1,7), true, (37019/125000)⟩, ⟨areaIndex (0,5,7), true, (142927/1000000)⟩, ⟨areaIndex (0,1,6), true, (101679/1000000)⟩, ⟨areaIndex (2,3,7), true, (225573/1000000)⟩, ⟨areaIndex (2,3,6), true, (123889/1000000)⟩, ⟨areaIndex (4,5,6), false, (548543/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [145, 0, 162, 164, 33, 195, 32], ⟨areaIndex (0,3,7), true, (443879/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [146, 1, 163, 165, 192, 10, 5], ⟨areaIndex (0,6,7), true, (50559/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [147, 2, 164, 166, 15, 19, 43], ⟨areaIndex (6,7,8), true, (252793/1000000)⟩⟩, ⟨.polynomial 49, [201, 12, 53], ⟨areaIndex (0,2,5), true, (218413/500000)⟩⟩, ⟨.polynomial 72, [202, 2, 53], ⟨areaIndex (0,2,7), true, (334651/1000000)⟩⟩, ⟨.polynomial 52, [50, 8, 169], ⟨areaIndex (0,4,5), true, (19527/50000)⟩⟩, ⟨.polynomial 53, [197, 188, 19], ⟨areaIndex (0,4,8), true, (56757/125000)⟩⟩, ⟨.polynomial 73, [16, 189, 24], ⟨areaIndex (0,5,8), true, (43407/62500)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,5,8), true, (43407/62500)⟩, ⟨areaIndex (0,4,8), true, (56757/125000)⟩, ⟨areaIndex (0,4,5), true, (19527/50000)⟩, ⟨areaIndex (0,2,7), true, (334651/1000000)⟩, ⟨areaIndex (0,2,5), true, (218413/500000)⟩, ⟨areaIndex (6,7,8), true, (252793/1000000)⟩, ⟨areaIndex (0,6,7), true, (50559/500000)⟩, ⟨areaIndex (0,3,7), true, (443879/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 74, [12, 190, 49], ⟨areaIndex (0,1,8), true, (388389/1000000)⟩⟩, ⟨.polynomial 75, [7, 191, 6], ⟨areaIndex (0,7,8), true, (446911/1000000)⟩⟩, ⟨.polynomial 54, [15, 185, 177], ⟨areaIndex (2,3,5), true, (411573/1000000)⟩⟩, ⟨.polynomial 76, [178, 54, 11], ⟨areaIndex (3,5,1), true, (85747/200000)⟩⟩, ⟨.polynomial 6, [6, 194, 203, 4, 42], ⟨areaIndex (0,5,6), true, (13571/100000)⟩⟩, ⟨.polynomial 77, [15, 195, 4, 11, 14], ⟨areaIndex (0,1,6), true, (21409/200000)⟩⟩, ⟨.polynomial 10, [215, 68, 209, 192, 52], ⟨areaIndex (0,3,8), true, (100597/1000000)⟩⟩, ⟨.polynomial 12, [11, 182, 210, 190, 53], ⟨areaIndex (0,5,7), true, (143671/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,5,7), true, (143671/1000000)⟩, ⟨areaIndex (0,3,8), true, (100597/1000000)⟩, ⟨areaIndex (0,1,6), true, (21409/200000)⟩, ⟨areaIndex (0,5,6), true, (13571/100000)⟩, ⟨areaIndex (3,5,1), true, (85747/200000)⟩, ⟨areaIndex (2,3,5), true, (411573/1000000)⟩, ⟨areaIndex (0,7,8), true, (446911/1000000)⟩, ⟨areaIndex (0,1,8), true, (388389/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 78, [4, 34, 183, 31, 24], ⟨areaIndex (5,1,7), true, (116353/1000000)⟩⟩, ⟨.polynomial 13, [2, 180, 9, 186, 47], ⟨areaIndex (3,5,8), true, (49723/500000)⟩⟩, ⟨.polynomial 15, [189, 2, 180, 213, 65, 41, 168], ⟨areaIndex (3,1,7), true, (233559/1000000)⟩⟩, ⟨.polynomial 59, [13, 197, 12, 8, 114, 115, 167], ⟨areaIndex (2,3,4), true, (18391/100000)⟩⟩, ⟨.polynomial 79, [4, 198, 178, 221, 10, 9, 168], ⟨areaIndex (2,3,7), true, (117483/500000)⟩⟩, ⟨.polynomial 20, [216, 194, 9, 219, 44, 27, 173], ⟨areaIndex (2,5,6), true, (42311/200000)⟩⟩, ⟨.polynomial 61, [3, 220, 24, 28, 21, 195, 174], ⟨areaIndex (2,6,7), true, (3021/20000)⟩⟩, ⟨.polynomial 80, [60, 190, 68, 12, 18, 195, 176], ⟨areaIndex (2,4,7), true, (6309/40000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,7), true, (6309/40000)⟩, ⟨areaIndex (2,6,7), true, (3021/20000)⟩, ⟨areaIndex (2,5,6), true, (42311/200000)⟩, ⟨areaIndex (2,3,7), true, (117483/500000)⟩, ⟨areaIndex (2,3,4), true, (18391/100000)⟩, ⟨areaIndex (3,1,7), true, (233559/1000000)⟩, ⟨areaIndex (3,5,8), true, (49723/500000)⟩, ⟨areaIndex (5,1,7), true, (116353/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [18, 46, 187, 218, 17, 44, 172], ⟨areaIndex (3,4,6), true, (58031/200000)⟩⟩, ⟨.polynomial 63, [19, 35, 188, 24, 18, 192, 173], ⟨areaIndex (3,4,7), true, (68739/500000)⟩⟩, ⟨.polynomial 25, [49, 37, 17, 190, 18, 188, 170], ⟨areaIndex (0,4,7), true, (81741/500000)⟩⟩, ⟨.polynomial 65, [198, 45, 189, 47, 1, 42, 34], ⟨areaIndex (3,1,7), true, (234983/1000000)⟩⟩, ⟨.polynomial 27, [229, 43, 17, 14, 223, 201, 184], ⟨areaIndex (3,1,6), true, (12373/62500)⟩⟩, ⟨.polynomial 28, [55, 15, 21, 202, 53, 44, 185], ⟨areaIndex (1,6,8), true, (212207/1000000)⟩⟩, ⟨.polynomial 29, [193, 32, 22, 192, 23, 13, 180], ⟨areaIndex (1,7,8), true, (21009/100000)⟩⟩, ⟨.polynomial 81, [232, 48, 20, 213, 27, 53, 184], ⟨areaIndex (2,6,8), true, (2197/15625)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,6,8), true, (2197/15625)⟩, ⟨areaIndex (1,7,8), true, (21009/100000)⟩, ⟨areaIndex (1,6,8), true, (212207/1000000)⟩, ⟨areaIndex (3,1,6), true, (12373/62500)⟩, ⟨areaIndex (3,1,7), true, (234983/1000000)⟩, ⟨areaIndex (0,4,7), true, (81741/500000)⟩, ⟨areaIndex (3,4,7), true, (68739/500000)⟩, ⟨areaIndex (3,4,6), true, (58031/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [233, 190, 21, 22, 28, 42, 185], ⟨areaIndex (2,7,8), true, (266927/1000000)⟩⟩, ⟨.polynomial 67, [129, 29, 186], ⟨areaIndex (2,3,5), false, (688669/1000000)⟩⟩, ⟨.polynomial 68, [232, 20, 207], ⟨areaIndex (0,2,1), true, (58609/200000)⟩⟩, ⟨.polynomial 69, [233, 33, 12], ⟨areaIndex (0,2,7), true, (21573/62500)⟩⟩, ⟨.polynomial 32, [230, 227, 11], ⟨areaIndex (0,3,4), true, (95231/200000)⟩⟩, ⟨.polynomial 33, [231, 23, 8], ⟨areaIndex (0,3,1), true, (398013/1000000)⟩⟩, ⟨.polynomial 35, [11, 22, 202], ⟨areaIndex (0,4,5), true, (400153/1000000)⟩⟩, ⟨.polynomial 70, [32, 187, 134], ⟨areaIndex (0,4,5), false, (671439/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,5), false, (671439/1000000)⟩, ⟨areaIndex (0,4,5), true, (400153/1000000)⟩, ⟨areaIndex (0,3,1), true, (398013/1000000)⟩, ⟨areaIndex (0,3,4), true, (95231/200000)⟩, ⟨areaIndex (0,2,7), true, (21573/62500)⟩, ⟨areaIndex (0,2,1), true, (58609/200000)⟩, ⟨areaIndex (2,3,5), false, (688669/1000000)⟩, ⟨areaIndex (2,7,8), true, (266927/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [1, 188, 135], ⟨areaIndex (0,4,8), false, (362671/500000)⟩⟩, ⟨.polynomial 82, [28, 223, 58], ⟨areaIndex (0,5,8), true, (695653/1000000)⟩⟩, ⟨.polynomial 37, [28, 224, 12], ⟨areaIndex (0,1,8), true, (103063/250000)⟩⟩, ⟨.polynomial 39, [22, 218, 210], ⟨areaIndex (2,3,5), true, (210483/500000)⟩⟩, ⟨.polynomial 83, [20, 219, 208], ⟨areaIndex (2,4,5), true, (13749/40000)⟩⟩, ⟨.polynomial 40, [220, 12, 203], ⟨areaIndex (2,5,8), true, (452927/1000000)⟩⟩, ⟨.polynomial 84, [213, 18, 29], ⟨areaIndex (3,5,1), true, (27771/62500)⟩⟩, ⟨.polynomial 85, [211, 209, 30], ⟨areaIndex (4,5,1), true, (302353/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,5,1), true, (302353/1000000)⟩, ⟨areaIndex (3,5,1), true, (27771/62500)⟩, ⟨areaIndex (2,5,8), true, (452927/1000000)⟩, ⟨areaIndex (2,4,5), true, (13749/40000)⟩, ⟨areaIndex (2,3,5), true, (210483/500000)⟩, ⟨areaIndex (0,1,8), true, (103063/250000)⟩, ⟨areaIndex (0,5,8), true, (695653/1000000)⟩, ⟨areaIndex (0,4,8), false, (362671/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [31, 206, 17], ⟨areaIndex (5,1,8), true, (419443/1000000)⟩⟩, ⟨.polynomial 71, [13, 50], ⟨areaIndex (0,2,8), true, (67283/500000)⟩⟩, ⟨.polynomial 45, [15], ⟨areaIndex (0,5,1), true, (58609/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [207, 29, 38, 249, 36, 229, 33], ⟨areaIndex (3,6,8), true, (48099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [207, 225, 38, 250, 15, 32, 223], ⟨areaIndex (3,4,6), true, (298227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [208, 226, 39, 251, 248, 9, 6], ⟨areaIndex (3,5,6), true, (60571/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [209, 227, 40, 252, 53, 33, 26], ⟨areaIndex (3,6,7), true, (139899/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [210, 228, 41, 253, 16, 10, 7], ⟨areaIndex (4,5,6), true, (333557/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,5,6), true, (333557/1000000)⟩, ⟨areaIndex (3,6,7), true, (139899/500000)⟩, ⟨areaIndex (3,5,6), true, (60571/125000)⟩, ⟨areaIndex (3,4,6), true, (298227/1000000)⟩, ⟨areaIndex (3,6,8), true, (48099/500000)⟩, ⟨areaIndex (0,5,1), true, (58609/200000)⟩, ⟨areaIndex (0,2,8), true, (67283/500000)⟩, ⟨areaIndex (5,1,8), true, (419443/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [211, 229, 42, 254, 40, 231, 39], ⟨areaIndex (5,6,7), true, (27221/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [212, 230, 43, 255, 15, 11, 8], ⟨areaIndex (5,6,8), true, (243491/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [213, 231, 44, 256, 48, 25, 27], ⟨areaIndex (6,7,8), true, (4296/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [213, 6, 250, 253, 8, 12, 11], ⟨areaIndex (5,1,6), true, (310839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [213, 6, 47, 254, 53, 229, 223], ⟨areaIndex (4,6,8), true, (292609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [214, 228, 45, 60, 46, 209], ⟨areaIndex (0,7,8), false, (311667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [215, 229, 46, 61, 55, 231, 225], ⟨areaIndex (4,7,8), true, (131309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [23, 227, 47, 36, 48, 232, 45], ⟨areaIndex (3,7,8), true, (95621/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,7,8), true, (95621/1000000)⟩, ⟨areaIndex (4,7,8), true, (131309/1000000)⟩, ⟨areaIndex (0,7,8), false, (311667/500000)⟩, ⟨areaIndex (4,6,8), true, (292609/1000000)⟩, ⟨areaIndex (5,1,6), true, (310839/1000000)⟩, ⟨areaIndex (6,7,8), true, (4296/15625)⟩, ⟨areaIndex (5,6,8), true, (243491/500000)⟩, ⟨areaIndex (5,6,7), true, (27221/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [23, 3, 246, 255, 25, 22], ⟨areaIndex (0,5,6), true, (140499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [24, 4, 247, 256, 218, 237, 47], ⟨areaIndex (3,5,6), false, (623149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [214, 8, 248, 1, 267, 22, 244], ⟨areaIndex (2,3,6), true, (63899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [215, 225, 57, 51, 268, 23, 245], ⟨areaIndex (2,3,7), true, (4066/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [6, 9, 250, 66, 70, 25], ⟨areaIndex (0,1,6), true, (111061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [7, 10, 251, 67, 225, 244, 23], ⟨areaIndex (2,5,6), false, (96943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [36, 237, 245, 2, 35, 32, 19], ⟨areaIndex (0,1,7), true, (15361/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [37, 238, 246, 3, 21, 56, 219], ⟨areaIndex (0,7,8), false, (76001/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,7,8), false, (76001/125000)⟩, ⟨areaIndex (0,1,7), true, (15361/50000)⟩, ⟨areaIndex (2,5,6), false, (96943/250000)⟩, ⟨areaIndex (0,1,6), true, (111061/1000000)⟩, ⟨areaIndex (2,3,7), true, (4066/15625)⟩, ⟨areaIndex (2,3,6), true, (63899/500000)⟩, ⟨areaIndex (3,5,6), false, (623149/1000000)⟩, ⟨areaIndex (0,5,6), true, (140499/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [6, 15, 17, 239, 35, 32, 263], ⟨areaIndex (0,4,7), false, (11151/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 16, 18, 240, 26, 13], ⟨areaIndex (5,1,7), true, (124029/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [219, 0, 236, 238, 265, 9, 5], ⟨areaIndex (0,6,7), true, (12949/125000)⟩⟩, ⟨.polynomial 49, [273, 10, 53], ⟨areaIndex (0,2,5), true, (222527/500000)⟩⟩, ⟨.polynomial 86, [270, 11, 22], ⟨areaIndex (0,3,5), true, (718067/1000000)⟩⟩, ⟨.polynomial 51, [271, 2, 22], ⟨areaIndex (0,3,7), true, (47639/100000)⟩⟩, ⟨.polynomial 53, [269, 260, 17], ⟨areaIndex (0,4,8), true, (478609/1000000)⟩⟩, ⟨.polynomial 73, [14, 261, 21], ⟨areaIndex (0,5,8), true, (720481/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,8), true, (720481/1000000)⟩, ⟨areaIndex (0,4,8), true, (478609/1000000)⟩, ⟨areaIndex (0,3,7), true, (47639/100000)⟩, ⟨areaIndex (0,3,5), true, (718067/1000000)⟩, ⟨areaIndex (0,2,5), true, (222527/500000)⟩, ⟨areaIndex (0,6,7), true, (12949/125000)⟩, ⟨areaIndex (5,1,7), true, (124029/1000000)⟩, ⟨areaIndex (0,4,7), false, (11151/31250)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 74, [11, 262, 50], ⟨areaIndex (0,1,8), true, (104067/250000)⟩⟩, ⟨.polynomial 75, [6, 263, 22], ⟨areaIndex (0,7,8), true, (29471/62500)⟩⟩, ⟨.polynomial 75, [10, 7, 264], ⟨areaIndex (6,7,8), false, (51427/125000)⟩⟩, ⟨.polynomial 54, [15, 258, 250], ⟨areaIndex (2,3,5), true, (27889/62500)⟩⟩, ⟨.polynomial 76, [251, 56, 10], ⟨areaIndex (3,5,1), true, (113003/250000)⟩⟩, ⟨.polynomial 77, [14, 267, 4, 10, 13], ⟨areaIndex (0,1,6), true, (23583/200000)⟩⟩, ⟨.polynomial 10, [287, 68, 9, 264, 52], ⟨areaIndex (0,3,8), true, (110399/1000000)⟩⟩, ⟨.polynomial 12, [11, 254, 10, 262, 53], ⟨areaIndex (0,5,7), true, (157071/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,5,7), true, (157071/1000000)⟩, ⟨areaIndex (0,3,8), true, (110399/1000000)⟩, ⟨areaIndex (0,1,6), true, (23583/200000)⟩, ⟨areaIndex (3,5,1), true, (113003/250000)⟩, ⟨areaIndex (2,3,5), true, (27889/62500)⟩, ⟨areaIndex (6,7,8), false, (51427/125000)⟩, ⟨areaIndex (0,7,8), true, (29471/62500)⟩, ⟨areaIndex (0,1,8), true, (104067/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 87, [0, 70, 8, 255, 241], ⟨areaIndex (5,7,8), true, (94267/1000000)⟩⟩, ⟨.polynomial 78, [4, 32, 256, 29, 23], ⟨areaIndex (5,1,7), true, (125371/1000000)⟩⟩, ⟨.polynomial 88, [15, 32, 272, 33, 7], ⟨areaIndex (0,5,6), true, (4601/31250)⟩⟩, ⟨.polynomial 89, [24, 31, 264, 37, 21], ⟨areaIndex (3,1,6), true, (218657/1000000)⟩⟩, ⟨.polynomial 90, [265, 34, 60, 32, 22], ⟨areaIndex (1,6,8), true, (45901/200000)⟩⟩, ⟨.polynomial 91, [22, 30, 11, 255, 20], ⟨areaIndex (1,7,8), true, (235947/1000000)⟩⟩, ⟨.polynomial 13, [7, 257, 14, 263, 53], ⟨areaIndex (3,5,8), true, (106531/1000000)⟩⟩, ⟨.polynomial 92, [43, 1, 31, 2, 12], ⟨areaIndex (3,1,8), true, (10851/100000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,1,8), true, (10851/100000)⟩, ⟨areaIndex (3,5,8), true, (106531/1000000)⟩, ⟨areaIndex (1,7,8), true, (235947/1000000)⟩, ⟨areaIndex (1,6,8), true, (45901/200000)⟩, ⟨areaIndex (3,1,6), true, (218657/1000000)⟩, ⟨areaIndex (0,5,6), true, (4601/31250)⟩, ⟨areaIndex (5,1,7), true, (125371/1000000)⟩, ⟨areaIndex (5,7,8), true, (94267/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 15, [267, 8, 258, 19, 70, 45, 56], ⟨areaIndex (3,1,7), true, (32343/125000)⟩⟩, ⟨.polynomial 93, [260, 19, 2, 70, 266, 9, 25], ⟨areaIndex (3,4,5), true, (125537/1000000)⟩⟩, ⟨.polynomial 94, [0, 280, 42, 11, 44, 19, 246], ⟨areaIndex (3,4,6), true, (319931/1000000)⟩⟩, ⟨.polynomial 79, [11, 277, 10, 300, 17, 15, 247], ⟨areaIndex (2,3,7), true, (266727/1000000)⟩⟩, ⟨.polynomial 20, [23, 273, 15, 298, 49, 33, 252], ⟨areaIndex (2,5,6), true, (221621/1000000)⟩⟩, ⟨.polynomial 61, [4, 299, 30, 34, 23, 274, 253], ⟨areaIndex (2,6,7), true, (163077/1000000)⟩⟩, ⟨.polynomial 25, [51, 39, 21, 266, 22, 264, 246], ⟨areaIndex (0,4,7), true, (859/5000)⟩⟩, ⟨.polynomial 28, [57, 17, 23, 276, 53, 43, 259], ⟨areaIndex (1,6,8), true, (23513/100000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,6,8), true, (23513/100000)⟩, ⟨areaIndex (0,4,7), true, (859/5000)⟩, ⟨areaIndex (2,6,7), true, (163077/1000000)⟩, ⟨areaIndex (2,5,6), true, (221621/1000000)⟩, ⟨areaIndex (2,3,7), true, (266727/1000000)⟩, ⟨areaIndex (3,4,6), true, (319931/1000000)⟩, ⟨areaIndex (3,4,5), true, (125537/1000000)⟩, ⟨areaIndex (3,1,7), true, (32343/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 66, [305, 15, 20, 22, 28, 40, 257], ⟨areaIndex (2,7,8), true, (149307/500000)⟩⟩, ⟨.polynomial 67, [201, 258, 21], ⟨areaIndex (0,2,5), false, (679271/1000000)⟩⟩, ⟨.polynomial 67, [202, 30, 259], ⟨areaIndex (2,3,5), false, (680441/1000000)⟩⟩, ⟨.polynomial 31, [305, 16, 6], ⟨areaIndex (0,2,5), true, (461853/1000000)⟩⟩, ⟨.polynomial 68, [306, 22, 281], ⟨areaIndex (0,2,1), true, (60783/200000)⟩⟩, ⟨.polynomial 69, [307, 34, 7], ⟨areaIndex (0,2,7), true, (359669/1000000)⟩⟩, ⟨.polynomial 32, [304, 301, 11], ⟨areaIndex (0,3,4), true, (505931/1000000)⟩⟩, ⟨.polynomial 95, [33, 23, 278], ⟨areaIndex (0,3,5), true, (726461/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,3,5), true, (726461/1000000)⟩, ⟨areaIndex (0,3,4), true, (505931/1000000)⟩, ⟨areaIndex (0,2,7), true, (359669/1000000)⟩, ⟨areaIndex (0,2,1), true, (60783/200000)⟩, ⟨areaIndex (0,2,5), true, (461853/1000000)⟩, ⟨areaIndex (2,3,5), false, (680441/1000000)⟩, ⟨areaIndex (0,2,5), false, (679271/1000000)⟩, ⟨areaIndex (2,7,8), true, (149307/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 95, [265, 24, 279], ⟨areaIndex (0,3,7), false, (78303/125000)⟩⟩, ⟨.polynomial 33, [307, 27, 21], ⟨areaIndex (0,3,1), true, (107393/250000)⟩⟩, ⟨.polynomial 35, [11, 26, 278], ⟨areaIndex (0,4,5), true, (421871/1000000)⟩⟩, ⟨.polynomial 70, [36, 263, 210], ⟨areaIndex (0,4,5), false, (323443/500000)⟩⟩, ⟨.polynomial 70, [1, 264, 211], ⟨areaIndex (0,4,8), false, (87953/125000)⟩⟩, ⟨.polynomial 82, [26, 299, 59], ⟨areaIndex (0,5,8), true, (363607/500000)⟩⟩, ⟨.polynomial 96, [30, 266, 36], ⟨areaIndex (5,7,8), false, (15493/62500)⟩⟩, ⟨.polynomial 37, [33, 301, 15], ⟨areaIndex (0,1,8), true, (89209/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,1,8), true, (89209/200000)⟩, ⟨areaIndex (5,7,8), false, (15493/62500)⟩, ⟨areaIndex (0,5,8), true, (363607/500000)⟩, ⟨areaIndex (0,4,8), false, (87953/125000)⟩, ⟨areaIndex (0,4,5), false, (323443/500000)⟩, ⟨areaIndex (0,4,5), true, (421871/1000000)⟩, ⟨areaIndex (0,3,1), true, (107393/250000)⟩, ⟨areaIndex (0,3,7), false, (78303/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 39, [20, 295, 287], ⟨areaIndex (2,3,5), true, (452727/1000000)⟩⟩, ⟨.polynomial 40, [296, 16, 32], ⟨areaIndex (2,5,8), true, (485881/1000000)⟩⟩, ⟨.polynomial 84, [289, 25, 32], ⟨areaIndex (3,5,1), true, (95423/200000)⟩⟩, ⟨.polynomial 85, [287, 285, 33], ⟨areaIndex (4,5,1), true, (311371/1000000)⟩⟩, ⟨.polynomial 41, [34, 35, 30], ⟨areaIndex (5,1,8), true, (91117/200000)⟩⟩, ⟨.polynomial 71, [15, 53], ⟨areaIndex (0,2,8), true, (145903/1000000)⟩⟩, ⟨.polynomial 97, [55, 269], ⟨areaIndex (1,6,7), true, (5823/25000)⟩⟩, ⟨.polynomial 45, [18], ⟨areaIndex (0,5,1), true, (60783/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,5,1), true, (60783/200000)⟩, ⟨areaIndex (1,6,7), true, (5823/25000)⟩, ⟨areaIndex (0,2,8), true, (145903/1000000)⟩, ⟨areaIndex (5,1,8), true, (91117/200000)⟩, ⟨areaIndex (4,5,1), true, (311371/1000000)⟩, ⟨areaIndex (3,5,1), true, (95423/200000)⟩, ⟨areaIndex (2,5,8), true, (485881/1000000)⟩, ⟨areaIndex (2,3,5), true, (452727/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [22, 27, 37, 326, 41, 306, 33], ⟨areaIndex (3,6,8), true, (100529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [284, 302, 43, 327, 17, 8, 6], ⟨areaIndex (3,5,6), true, (516697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [285, 303, 44, 328, 52, 30, 33], ⟨areaIndex (3,6,7), true, (153809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [286, 304, 45, 329, 43, 306, 41], ⟨areaIndex (5,6,7), true, (56847/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [287, 305, 46, 330, 14, 10, 7], ⟨areaIndex (5,6,8), true, (522113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [288, 306, 47, 331, 51, 28, 39], ⟨areaIndex (6,7,8), true, (303549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [287, 4, 43, 328, 287], ⟨areaIndex (0,3,6), false, (106283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [288, 5, 44, 329, 56, 304, 298], ⟨areaIndex (4,6,8), true, (160159/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,6,8), true, (160159/500000)⟩, ⟨areaIndex (0,3,6), false, (106283/500000)⟩, ⟨areaIndex (6,7,8), true, (303549/1000000)⟩, ⟨areaIndex (5,6,8), true, (522113/1000000)⟩, ⟨areaIndex (5,6,7), true, (56847/500000)⟩, ⟨areaIndex (3,6,7), true, (153809/500000)⟩, ⟨areaIndex (3,5,6), true, (516697/1000000)⟩, ⟨areaIndex (3,6,8), true, (100529/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [289, 303, 48, 58, 49, 284], ⟨areaIndex (0,7,8), false, (7583/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [290, 304, 49, 59, 58, 306, 300], ⟨areaIndex (4,7,8), true, (66957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [291, 305, 50, 60, 20, 43], ⟨areaIndex (5,7,8), true, (96251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [26, 8, 64, 333, 52, 2], ⟨areaIndex (0,6,8), false, (190161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [24, 304, 52, 37, 53, 309, 45], ⟨areaIndex (3,7,8), true, (49547/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [24, 5, 323, 332, 26, 23], ⟨areaIndex (0,5,6), true, (151877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [25, 6, 324, 333, 14, 18, 17], ⟨areaIndex (5,1,6), true, (324947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [291, 10, 325, 1, 31, 56], ⟨areaIndex (0,3,6), true, (9621/100000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,6), true, (9621/100000)⟩, ⟨areaIndex (5,1,6), true, (324947/1000000)⟩, ⟨areaIndex (0,5,6), true, (151877/1000000)⟩, ⟨areaIndex (3,7,8), true, (49547/500000)⟩, ⟨areaIndex (0,6,8), false, (190161/1000000)⟩, ⟨areaIndex (5,7,8), true, (96251/1000000)⟩, ⟨areaIndex (4,7,8), true, (66957/500000)⟩, ⟨areaIndex (0,7,8), false, (7583/12500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [292, 11, 326, 2, 345, 23, 322], ⟨areaIndex (2,3,6), true, (4099/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [293, 6, 63, 57, 346, 24, 323], ⟨areaIndex (2,3,7), true, (11461/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [294, 7, 64, 58, 299, 51], ⟨areaIndex (3,5,7), false, (228797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [10, 13, 329, 72, 76, 27], ⟨areaIndex (0,1,6), true, (61633/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [11, 14, 330, 73, 42, 323, 26], ⟨areaIndex (2,5,6), false, (180957/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [12, 15, 331, 74, 302, 2, 54], ⟨areaIndex (3,5,6), false, (121867/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,1, true⟩, [13, 16, 332, 75, 302, 53, 54], ⟨areaIndex (3,1,6), false, (387913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [14, 17, 333, 76, 299, 32], ⟨areaIndex (5,6,8), false, (315227/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,6,8), false, (315227/500000)⟩, ⟨areaIndex (3,1,6), false, (387913/1000000)⟩, ⟨areaIndex (3,5,6), false, (121867/200000)⟩, ⟨areaIndex (2,5,6), false, (180957/500000)⟩, ⟨areaIndex (0,1,6), true, (61633/500000)⟩, ⟨areaIndex (3,5,7), false, (228797/1000000)⟩, ⟨areaIndex (2,3,7), true, (11461/40000)⟩, ⟨areaIndex (2,3,6), true, (4099/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [45, 319, 327, 6, 44, 40], ⟨areaIndex (0,5,7), true, (81207/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [46, 320, 328, 7, 44, 39, 25], ⟨areaIndex (0,1,7), true, (321089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 22, 23, 321, 307, 19], ⟨areaIndex (0,3,7), false, (30581/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [5, 23, 24, 322, 44, 39, 346], ⟨areaIndex (0,4,7), false, (15943/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 24, 25, 323, 69, 304, 16], ⟨areaIndex (0,7,8), false, (587601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 25, 26, 324, 7], ⟨areaIndex (3,6,7), false, (402641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 26, 27, 325, 35, 15], ⟨areaIndex (5,1,7), true, (69309/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [304, 0, 321, 323, 350, 17, 11], ⟨areaIndex (0,6,7), true, (107403/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,6,7), true, (107403/1000000)⟩, ⟨areaIndex (5,1,7), true, (69309/500000)⟩, ⟨areaIndex (3,6,7), false, (402641/1000000)⟩, ⟨areaIndex (0,7,8), false, (587601/1000000)⟩, ⟨areaIndex (0,4,7), false, (15943/50000)⟩, ⟨areaIndex (0,3,7), false, (30581/50000)⟩, ⟨areaIndex (0,1,7), true, (321089/1000000)⟩, ⟨areaIndex (0,5,7), true, (81207/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 72, [358, 0, 58], ⟨areaIndex (0,2,7), true, (9087/25000)⟩⟩, ⟨.polynomial 86, [17, 19, 31], ⟨areaIndex (0,3,5), true, (47799/62500)⟩⟩, ⟨.polynomial 51, [18, 2, 31], ⟨areaIndex (0,3,7), true, (511231/1000000)⟩⟩, ⟨.polynomial 53, [354, 345, 27], ⟨areaIndex (0,4,8), true, (253159/500000)⟩⟩, ⟨.polynomial 73, [22, 346, 31], ⟨areaIndex (0,5,8), true, (76699/100000)⟩⟩, ⟨.polynomial 74, [17, 347, 61], ⟨areaIndex (0,1,8), true, (112849/250000)⟩⟩, ⟨.polynomial 75, [6, 348, 32], ⟨areaIndex (0,7,8), true, (31497/62500)⟩⟩, ⟨.polynomial 75, [10, 7, 349], ⟨areaIndex (6,7,8), false, (193599/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (6,7,8), false, (193599/500000)⟩, ⟨areaIndex (0,7,8), true, (31497/62500)⟩, ⟨areaIndex (0,1,8), true, (112849/250000)⟩, ⟨areaIndex (0,5,8), true, (76699/100000)⟩, ⟨areaIndex (0,4,8), true, (253159/500000)⟩, ⟨areaIndex (0,3,7), true, (511231/1000000)⟩, ⟨areaIndex (0,3,5), true, (47799/62500)⟩, ⟨areaIndex (0,2,7), true, (9087/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [22, 343, 335], ⟨areaIndex (2,3,5), true, (18901/40000)⟩⟩, ⟨.polynomial 98, [7, 9, 25, 16, 14], ⟨areaIndex (0,5,6), true, (159847/1000000)⟩⟩, ⟨.polynomial 99, [8, 352, 83, 0, 318], ⟨areaIndex (0,3,6), true, (633/6250)⟩⟩, ⟨.polynomial 77, [17, 353, 5, 11, 14], ⟨areaIndex (0,1,6), true, (66663/500000)⟩⟩, ⟨.polynomial 10, [373, 77, 10, 350, 65], ⟨areaIndex (0,3,8), true, (119087/1000000)⟩⟩, ⟨.polynomial 100, [2, 41, 13, 43, 15], ⟨areaIndex (0,5,6), true, (6657/40000)⟩⟩, ⟨.polynomial 101, [0, 45, 356, 44, 22], ⟨areaIndex (0,3,6), true, (25689/250000)⟩⟩, ⟨.polynomial 88, [15, 42, 357, 43, 7], ⟨areaIndex (0,5,6), true, (86067/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,6), true, (86067/500000)⟩, ⟨areaIndex (0,3,6), true, (25689/250000)⟩, ⟨areaIndex (0,5,6), true, (6657/40000)⟩, ⟨areaIndex (0,3,8), true, (119087/1000000)⟩, ⟨areaIndex (0,1,6), true, (66663/500000)⟩, ⟨areaIndex (0,3,6), true, (633/6250)⟩, ⟨areaIndex (0,5,6), true, (159847/1000000)⟩, ⟨areaIndex (2,3,5), true, (18901/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 89, [31, 33, 349, 46, 25], ⟨areaIndex (2,5,6), true, (29219/125000)⟩⟩, ⟨.polynomial 89, [32, 34, 350, 47, 28], ⟨areaIndex (3,1,6), true, (15659/62500)⟩⟩, ⟨.polynomial 102, [33, 45, 1, 49, 28], ⟨areaIndex (2,6,8), true, (37739/250000)⟩⟩, ⟨.polynomial 90, [352, 46, 0, 36, 30], ⟨areaIndex (1,6,8), true, (134851/500000)⟩⟩, ⟨.polynomial 103, [17, 48, 20, 347, 22], ⟨areaIndex (0,5,7), true, (42291/250000)⟩⟩, ⟨.polynomial 104, [0, 40, 14, 348, 26], ⟨areaIndex (5,7,8), true, (26009/250000)⟩⟩, ⟨.polynomial 91, [28, 44, 15, 344, 26], ⟨areaIndex (1,7,8), true, (140917/500000)⟩⟩, ⟨.polynomial 105, [23, 1, 16, 51, 15], ⟨areaIndex (0,5,7), true, (88417/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,5,7), true, (88417/500000)⟩, ⟨areaIndex (1,7,8), true, (140917/500000)⟩, ⟨areaIndex (5,7,8), true, (26009/250000)⟩, ⟨areaIndex (0,5,7), true, (42291/250000)⟩, ⟨areaIndex (1,6,8), true, (134851/500000)⟩, ⟨areaIndex (2,6,8), true, (37739/250000)⟩, ⟨areaIndex (3,1,6), true, (15659/62500)⟩, ⟨areaIndex (2,5,6), true, (29219/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 106, [52, 1, 2, 57, 16], ⟨areaIndex (5,1,7), true, (72669/500000)⟩⟩, ⟨.polynomial 13, [12, 348, 20, 354, 68], ⟨areaIndex (3,5,8), true, (23423/200000)⟩⟩, ⟨.polynomial 92, [57, 3, 45, 6, 18], ⟨areaIndex (3,1,8), true, (35549/250000)⟩⟩, ⟨.polynomial 107, [4, 25, 46, 59, 0, 3, 335], ⟨areaIndex (3,1,7), true, (154481/500000)⟩⟩, ⟨.polynomial 79, [4, 366, 6, 389, 21, 19, 336], ⟨areaIndex (2,3,7), true, (150743/500000)⟩⟩, ⟨.polynomial 108, [28, 3, 22, 20, 63, 356, 342], ⟨areaIndex (2,7,8), true, (83933/250000)⟩⟩, ⟨.polynomial 109, [36, 61, 7, 15, 23, 12, 32], ⟨areaIndex (0,1,8), true, (465677/1000000)⟩⟩, ⟨.polynomial 25, [63, 53, 0, 355, 26, 353, 335], ⟨areaIndex (0,4,7), true, (11567/62500)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,7), true, (11567/62500)⟩, ⟨areaIndex (0,1,8), true, (465677/1000000)⟩, ⟨areaIndex (2,7,8), true, (83933/250000)⟩, ⟨areaIndex (2,3,7), true, (150743/500000)⟩, ⟨areaIndex (3,1,7), true, (154481/500000)⟩, ⟨areaIndex (3,1,8), true, (35549/250000)⟩, ⟨areaIndex (3,5,8), true, (23423/200000)⟩, ⟨areaIndex (5,1,7), true, (72669/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [62, 28, 16, 361, 17, 355, 345], ⟨areaIndex (4,6,8), true, (327643/1000000)⟩⟩, ⟨.polynomial 110, [18, 17, 63], ⟨areaIndex (0,3,5), true, (791587/1000000)⟩⟩, ⟨.polynomial 34, [19, 34, 63], ⟨areaIndex (0,3,7), true, (517777/1000000)⟩⟩, ⟨.polynomial 35, [3, 11, 359], ⟨areaIndex (0,4,5), true, (227453/500000)⟩⟩, ⟨.polynomial 70, [0, 344, 291], ⟨areaIndex (0,4,8), false, (670589/1000000)⟩⟩, ⟨.polynomial 36, [388, 379, 4], ⟨areaIndex (0,4,8), true, (513643/1000000)⟩⟩, ⟨.polynomial 82, [22, 380, 65], ⟨areaIndex (0,5,8), true, (787247/1000000)⟩⟩, ⟨.polynomial 39, [10, 374, 366], ⟨areaIndex (2,3,5), true, (243743/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,5), true, (243743/500000)⟩, ⟨areaIndex (0,5,8), true, (787247/1000000)⟩, ⟨areaIndex (0,4,8), true, (513643/1000000)⟩, ⟨areaIndex (0,4,8), false, (670589/1000000)⟩, ⟨areaIndex (0,4,5), true, (227453/500000)⟩, ⟨areaIndex (0,3,7), true, (517777/1000000)⟩, ⟨areaIndex (0,3,5), true, (791587/1000000)⟩, ⟨areaIndex (4,6,8), true, (327643/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 40, [375, 10, 18], ⟨areaIndex (2,5,8), true, (16649/31250)⟩⟩, ⟨.polynomial 84, [368, 13, 16], ⟨areaIndex (3,5,1), true, (5473/10000)⟩⟩, ⟨.polynomial 41, [17, 20, 19], ⟨areaIndex (5,1,8), true, (66401/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [358, 376, 31, 401, 9, 3, 1], ⟨areaIndex (3,5,6), true, (282787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [359, 377, 32, 402, 9, 15, 16], ⟨areaIndex (3,6,7), true, (349501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [360, 378, 33, 403, 21, 380, 20], ⟨areaIndex (5,6,7), true, (122219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [361, 379, 34, 404, 7, 5, 3], ⟨areaIndex (5,6,8), true, (146657/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [362, 380, 35, 405, 40, 17, 24], ⟨areaIndex (6,7,8), true, (86519/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (6,7,8), true, (86519/250000)⟩, ⟨areaIndex (5,6,8), true, (146657/250000)⟩, ⟨areaIndex (5,6,7), true, (122219/1000000)⟩, ⟨areaIndex (3,6,7), true, (349501/1000000)⟩, ⟨areaIndex (3,5,6), true, (282787/500000)⟩, ⟨areaIndex (5,1,8), true, (66401/125000)⟩, ⟨areaIndex (3,5,1), true, (5473/10000)⟩, ⟨areaIndex (2,5,8), true, (16649/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [361, 4, 32, 33, 10, 377, 371], ⟨areaIndex (4,6,8), true, (364427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [362, 376, 25, 14, 36, 357], ⟨areaIndex (0,7,8), false, (116527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [363, 377, 26, 15, 11, 24], ⟨areaIndex (5,7,8), true, (53579/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [14, 2, 393, 402, 15, 12], ⟨areaIndex (0,5,6), true, (86133/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [360, 5, 394, 0, 18, 39], ⟨areaIndex (0,3,6), true, (26849/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [361, 6, 395, 1, 361], ⟨areaIndex (0,5,6), false, (196867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [362, 3, 47, 30, 367, 28], ⟨areaIndex (3,5,7), false, (2151/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 7, 397, 55, 368, 0, 29], ⟨areaIndex (3,5,6), false, (290447/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,5,6), false, (290447/500000)⟩, ⟨areaIndex (3,5,7), false, (2151/12500)⟩, ⟨areaIndex (0,5,6), false, (196867/1000000)⟩, ⟨areaIndex (0,3,6), true, (26849/250000)⟩, ⟨areaIndex (0,5,6), true, (86133/500000)⟩, ⟨areaIndex (5,7,8), true, (53579/500000)⟩, ⟨areaIndex (0,7,8), false, (116527/200000)⟩, ⟨areaIndex (4,6,8), true, (364427/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [0, 10, 11, 383, 3, 2], ⟨areaIndex (0,6,7), false, (101333/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,6,7), false, (101333/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hCFQ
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
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 57) (u := 0) (low := (107403/1000000)) (high := (101333/1000000))
    hstate45 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmpp
