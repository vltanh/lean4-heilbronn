module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/EF route rpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpmmpm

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb1 := (Bracket.fact (6,0,9) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (5,6,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (5,6,3) true
    change 0 < sarea (W 5) (W 6) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (5,6,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (5,0,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (7,0,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb4 := (Bracket.fact (7,0,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb5 := (Bracket.fact (6,9,3) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb6 := (Bracket.fact (7,2,5) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,0)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb8 := (Bracket.fact (4,6,0) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb10 := (Bracket.fact (4,6,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,5) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,1) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb15 := (Bracket.fact (6,8,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb16 := (Bracket.fact (7,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,2) true) :: tb16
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
  have hf18 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb19 := (Bracket.fact (7,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (0,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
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
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 4 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.supportPent (3,7,5,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,5,6,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 58, 53], ⟨areaIndex (2,3,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [62, 52, 60, 56, 15], ⟨areaIndex (0,3,1), true, (9167/62500)⟩⟩, ⟨.polynomial 2, [63, 52, 59, 57, 16], ⟨areaIndex (0,3,7), true, (8699/62500)⟩⟩, ⟨.polynomial 3, [64, 45, 63, 49, 17], ⟨areaIndex (2,3,5), true, (150417/1000000)⟩⟩, ⟨.polynomial 4, [65, 45, 63, 50, 12], ⟨areaIndex (0,2,4), true, (153241/500000)⟩⟩, ⟨.polynomial 4, [66, 46, 64, 51, 19], ⟨areaIndex (2,3,1), true, (9161/31250)⟩⟩, ⟨.polynomial 5, [67, 46, 1, 49, 18], ⟨areaIndex (2,3,4), true, (94599/1000000)⟩⟩, ⟨.polynomial 6, [68, 46, 63, 0, 21], ⟨areaIndex (2,3,9), true, (293367/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,9), true, (293367/1000000)⟩, ⟨areaIndex (2,3,4), true, (94599/1000000)⟩, ⟨areaIndex (2,3,1), true, (9161/31250)⟩, ⟨areaIndex (0,2,4), true, (153241/500000)⟩, ⟨areaIndex (2,3,5), true, (150417/1000000)⟩, ⟨areaIndex (0,3,7), true, (8699/62500)⟩, ⟨areaIndex (0,3,1), true, (9167/62500)⟩, ⟨areaIndex (2,3,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [3, 41, 67, 47, 14], ⟨areaIndex (0,2,9), true, (21231/200000)⟩⟩, ⟨.polynomial 8, [3, 49, 52, 50, 11], ⟨areaIndex (2,3,4), true, (109379/1000000)⟩⟩, ⟨.polynomial 9, [52, 41, 49, 47, 13], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [6, 32, 61, 52, 21], ⟨areaIndex (2,4,7), true, (123567/1000000)⟩⟩, ⟨.polynomial 11, [66, 35, 64, 37, 13], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 12, [9, 35, 49, 42, 20], ⟨areaIndex (3,5,9), true, (66543/500000)⟩⟩, ⟨.polynomial 13, [73, 34, 61, 55, 24], ⟨areaIndex (2,1,9), true, (243/2500)⟩⟩, ⟨.polynomial 14, [54, 32, 0, 37, 18], ⟨areaIndex (4,1,9), true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,9), true, (97719/1000000)⟩, ⟨areaIndex (2,1,9), true, (243/2500)⟩, ⟨areaIndex (3,5,9), true, (66543/500000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (123567/1000000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (109379/1000000)⟩, ⟨areaIndex (0,2,9), true, (21231/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [0, 77, 1, 71, 55, 14, 22], ⟨areaIndex (0,3,9), true, (87549/500000)⟩⟩, ⟨.polynomial 16, [55, 70, 52, 71, 54, 15, 32], ⟨areaIndex (5,1,6), true, (182411/1000000)⟩⟩, ⟨.polynomial 17, [55, 1, 49, 72, 54, 71, 33], ⟨areaIndex (5,6,9), true, (188511/1000000)⟩⟩, ⟨.polynomial 18, [51, 2, 49, 72, 50, 16, 34], ⟨areaIndex (6,7,9), true, (63653/500000)⟩⟩, ⟨.polynomial 19, [10, 68, 48, 78, 61, 73, 28], ⟨areaIndex (0,4,6), true, (17301/100000)⟩⟩, ⟨.polynomial 20, [47, 9, 39, 11, 46, 62, 28], ⟨areaIndex (3,1,7), true, (184287/1000000)⟩⟩, ⟨.polynomial 21, [4, 12, 57, 51, 59, 50, 26], ⟨areaIndex (3,4,6), true, (101711/1000000)⟩⟩, ⟨.polynomial 22, [74, 48, 44, 77, 73, 49, 24], ⟨areaIndex (0,1,7), true, (18223/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,1,7), true, (18223/100000)⟩, ⟨areaIndex (3,4,6), true, (101711/1000000)⟩, ⟨areaIndex (3,1,7), true, (184287/1000000)⟩, ⟨areaIndex (0,4,6), true, (17301/100000)⟩, ⟨areaIndex (6,7,9), true, (63653/500000)⟩, ⟨areaIndex (5,6,9), true, (188511/1000000)⟩, ⟨areaIndex (5,1,6), true, (182411/1000000)⟩, ⟨areaIndex (0,3,9), true, (87549/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [74, 10, 43, 78, 73, 49, 25], ⟨areaIndex (0,7,9), true, (67579/500000)⟩⟩, ⟨.polynomial 24, [66, 78, 76, 70, 84, 2, 39], ⟨areaIndex (3,1,6), true, (36213/250000)⟩⟩, ⟨.polynomial 25, [65, 79, 75, 71, 17, 3, 40], ⟨areaIndex (3,6,9), true, (146791/1000000)⟩⟩, ⟨.polynomial 26, [49, 71, 63, 54, 66, 52, 34], ⟨areaIndex (3,7,9), true, (71839/500000)⟩⟩, ⟨.polynomial 27, [18, 44, 67, 53, 20, 51, 28], ⟨areaIndex (2,5,7), true, (60761/500000)⟩⟩, ⟨.polynomial 28, [74, 5, 82, 63, 87, 7, 44], ⟨areaIndex (1,6,7), true, (69257/500000)⟩⟩, ⟨.polynomial 29, [88, 9, 19], ⟨areaIndex (0,2,4), true, (386183/1000000)⟩⟩, ⟨.polynomial 30, [81, 18, 54], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,2,4), true, (386183/1000000)⟩, ⟨areaIndex (1,6,7), true, (69257/500000)⟩, ⟨areaIndex (2,5,7), true, (60761/500000)⟩, ⟨areaIndex (3,7,9), true, (71839/500000)⟩, ⟨areaIndex (3,6,9), true, (146791/1000000)⟩, ⟨areaIndex (3,1,6), true, (36213/250000)⟩, ⟨areaIndex (0,7,9), true, (67579/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [82, 8, 53], ⟨areaIndex (0,4,1), true, (36823/100000)⟩⟩, ⟨.polynomial 32, [83, 8, 52], ⟨areaIndex (0,4,9), true, (160579/500000)⟩⟩, ⟨.polynomial 33, [79, 69, 8], ⟨areaIndex (2,3,1), true, (82713/250000)⟩⟩, ⟨.polynomial 34, [80, 66, 8], ⟨areaIndex (2,3,9), true, (332791/1000000)⟩⟩, ⟨.polynomial 35, [24, 7, 59], ⟨areaIndex (2,4,5), true, (338089/1000000)⟩⟩, ⟨.polynomial 36, [74, 72, 19], ⟨areaIndex (2,5,1), true, (368411/1000000)⟩⟩, ⟨.polynomial 37, [75, 69, 19], ⟨areaIndex (2,5,9), true, (374511/1000000)⟩⟩, ⟨.polynomial 38, [74, 71, 9], ⟨areaIndex (2,1,7), true, (162257/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,7), true, (162257/500000)⟩, ⟨areaIndex (2,5,9), true, (374511/1000000)⟩, ⟨areaIndex (2,5,1), true, (368411/1000000)⟩, ⟨areaIndex (2,4,5), true, (338089/1000000)⟩, ⟨areaIndex (2,3,9), true, (332791/1000000)⟩, ⟨areaIndex (2,3,1), true, (82713/250000)⟩, ⟨areaIndex (0,4,9), true, (160579/500000)⟩, ⟨areaIndex (0,4,1), true, (36823/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [72, 71, 20], ⟨areaIndex (2,7,9), true, (156653/500000)⟩⟩, ⟨.polynomial 40, [68, 13, 60], ⟨areaIndex (3,4,9), true, (164839/500000)⟩⟩, ⟨.polynomial 41, [6, 57], ⟨areaIndex (0,3,9), true, (959/5000)⟩⟩, ⟨.polynomial 42, [4, 56], ⟨areaIndex (0,5,9), true, (30477/250000)⟩⟩, ⟨.polynomial 43, [11, 55], ⟨areaIndex (0,5,1), true, (119863/1000000)⟩⟩, ⟨.polynomial 44, [106], ⟨areaIndex (2,3,4), true, (279/1000)⟩⟩, ⟨.polynomial 45, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.polynomial 46, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,5,1), true, (119863/1000000)⟩, ⟨areaIndex (0,5,9), true, (30477/250000)⟩, ⟨areaIndex (0,3,9), true, (959/5000)⟩, ⟨areaIndex (3,4,9), true, (164839/500000)⟩, ⟨areaIndex (2,7,9), true, (156653/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [63, 93, 101, 106, 16, 11, 77], ⟨areaIndex (4,5,6), true, (296111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [64, 94, 102, 107, 16, 90, 77], ⟨areaIndex (4,1,6), true, (45019/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [65, 95, 103, 108, 100, 38, 77], ⟨areaIndex (4,6,7), true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [66, 96, 104, 109, 17, 90, 9], ⟨areaIndex (4,6,9), true, (40299/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [67, 97, 105, 110, 7, 14, 78], ⟨areaIndex (5,1,6), true, (238547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [68, 98, 106, 111, 29, 13, 31], ⟨areaIndex (1,6,7), true, (106601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [68, 43, 33, 112, 101, 39, 38], ⟨areaIndex (1,6,9), true, (94689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [65, 76, 31, 105, 116, 9, 20], ⟨areaIndex (2,3,7), true, (71351/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,7), true, (71351/250000)⟩, ⟨areaIndex (1,6,9), true, (94689/1000000)⟩, ⟨areaIndex (1,6,7), true, (106601/500000)⟩, ⟨areaIndex (5,1,6), true, (238547/1000000)⟩, ⟨areaIndex (4,6,9), true, (40299/100000)⟩, ⟨areaIndex (4,6,7), true, (99559/1000000)⟩, ⟨areaIndex (4,1,6), true, (45019/100000)⟩, ⟨areaIndex (4,5,6), true, (296111/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [66, 77, 32, 106, 25, 97], ⟨areaIndex (2,4,7), true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [67, 78, 33, 107, 48, 62, 42], ⟨areaIndex (2,7,9), false, (634871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [65, 81, 29, 1, 43, 42, 75], ⟨areaIndex (1,7,9), true, (94397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 9, 94, 48, 20, 81, 76], ⟨areaIndex (5,6,9), true, (237591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [66, 81, 20, 3, 74, 12], ⟨areaIndex (0,2,7), false, (17177/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [67, 82, 21, 4, 15, 89], ⟨areaIndex (3,4,7), true, (94203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 83, 22, 5, 23, 84, 79], ⟨areaIndex (5,7,9), true, (122869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [68, 11, 94, 52, 122, 30, 110], ⟨areaIndex (0,1,6), true, (122203/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,6), true, (122203/1000000)⟩, ⟨areaIndex (5,7,9), true, (122869/1000000)⟩, ⟨areaIndex (3,4,7), true, (94203/1000000)⟩, ⟨areaIndex (0,2,7), false, (17177/31250)⟩, ⟨areaIndex (5,6,9), true, (237591/1000000)⟩, ⟨areaIndex (1,7,9), true, (94397/1000000)⟩, ⟨areaIndex (2,7,9), false, (634871/1000000)⟩, ⟨areaIndex (2,4,7), true, (133411/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [69, 83, 23, 7, 123, 31, 111], ⟨areaIndex (0,1,7), true, (191381/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [69, 12, 100, 102, 19, 94, 93], ⟨areaIndex (3,4,6), true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [69, 6, 97, 103, 29, 105], ⟨areaIndex (2,4,6), true, (127471/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [70, 7, 98, 104, 73, 91, 51], ⟨areaIndex (4,1,6), false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [69, 91, 93, 6, 122, 36], ⟨areaIndex (0,5,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [70, 92, 94, 7, 26, 35, 25], ⟨areaIndex (0,7,9), true, (82697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [71, 93, 95, 8, 115, 3, 107], ⟨areaIndex (2,6,7), true, (98569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 94, 96, 9, 35, 110, 32], ⟨areaIndex (2,7,9), true, (397981/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,7,9), true, (397981/1000000)⟩, ⟨areaIndex (2,6,7), true, (98569/1000000)⟩, ⟨areaIndex (0,7,9), true, (82697/500000)⟩, ⟨areaIndex (0,5,7), true, (1828/15625)⟩, ⟨areaIndex (4,1,6), false, (79083/125000)⟩, ⟨areaIndex (2,4,6), true, (127471/1000000)⟩, ⟨areaIndex (3,4,6), true, (36889/125000)⟩, ⟨areaIndex (0,1,7), true, (191381/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [4, 18, 21, 93, 100, 6], ⟨areaIndex (3,4,7), true, (110169/1000000)⟩⟩, ⟨.polynomial 47, [131, 52, 6], ⟨areaIndex (0,2,4), true, (393481/1000000)⟩⟩, ⟨.polynomial 48, [124, 5, 97], ⟨areaIndex (0,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 49, [125, 10, 96], ⟨areaIndex (0,4,1), true, (377381/1000000)⟩⟩, ⟨.polynomial 50, [126, 6, 95], ⟨areaIndex (0,4,9), true, (175697/500000)⟩⟩, ⟨.polynomial 51, [20, 48, 100], ⟨areaIndex (2,4,5), true, (347933/1000000)⟩⟩, ⟨.polynomial 52, [115, 113, 25], ⟨areaIndex (2,5,1), true, (424547/1000000)⟩⟩, ⟨.polynomial 53, [116, 110, 19], ⟨areaIndex (2,5,9), true, (423591/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,9), true, (423591/1000000)⟩, ⟨areaIndex (2,5,1), true, (424547/1000000)⟩, ⟨areaIndex (2,4,5), true, (347933/1000000)⟩, ⟨areaIndex (0,4,9), true, (175697/500000)⟩, ⟨areaIndex (0,4,1), true, (377381/1000000)⟩, ⟨areaIndex (0,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,2,4), true, (393481/1000000)⟩, ⟨areaIndex (3,4,7), true, (110169/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [115, 9, 26], ⟨areaIndex (2,1,7), true, (404771/1000000)⟩⟩, ⟨.polynomial 55, [8, 106, 104], ⟨areaIndex (3,4,5), true, (296169/1000000)⟩⟩, ⟨.polynomial 56, [143, 11, 140, 26, 21], ⟨areaIndex (2,3,6), true, (1229/12500)⟩⟩, ⟨.polynomial 7, [9, 68, 142, 122, 89], ⟨areaIndex (0,2,9), true, (14659/125000)⟩⟩, ⟨.polynomial 9, [6, 115, 123, 121, 87], ⟨areaIndex (2,4,6), true, (64343/500000)⟩⟩, ⟨.polynomial 57, [50, 110, 29, 111, 94], ⟨areaIndex (3,1,7), true, (201729/1000000)⟩⟩, ⟨.polynomial 10, [12, 107, 136, 127, 96], ⟨areaIndex (2,4,7), true, (16789/125000)⟩⟩, ⟨.polynomial 13, [146, 71, 134, 128, 97], ⟨areaIndex (2,1,9), true, (97783/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,1,9), true, (97783/1000000)⟩, ⟨areaIndex (2,4,7), true, (16789/125000)⟩, ⟨areaIndex (3,1,7), true, (201729/1000000)⟩, ⟨areaIndex (2,4,6), true, (64343/500000)⟩, ⟨areaIndex (0,2,9), true, (14659/125000)⟩, ⟨areaIndex (2,3,6), true, (1229/12500)⟩, ⟨areaIndex (3,4,5), true, (296169/1000000)⟩, ⟨areaIndex (2,1,7), true, (404771/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [9, 109, 7, 112, 94], ⟨areaIndex (5,1,7), true, (51041/500000)⟩⟩, ⟨.polynomial 14, [128, 106, 1, 111, 92], ⟨areaIndex (4,1,9), true, (97791/1000000)⟩⟩, ⟨.polynomial 59, [12, 137, 10, 14, 43, 42, 95], ⟨areaIndex (0,5,1), true, (1857/12500)⟩⟩, ⟨.polynomial 19, [45, 27, 119, 149, 132, 144, 99], ⟨areaIndex (0,4,6), true, (209257/1000000)⟩⟩, ⟨.polynomial 60, [6, 150, 11, 145, 36, 28, 100], ⟨areaIndex (0,6,7), true, (138307/1000000)⟩⟩, ⟨.polynomial 20, [119, 6, 4, 47, 118, 134, 100], ⟨areaIndex (3,1,7), true, (21743/100000)⟩⟩, ⟨.polynomial 61, [19, 125, 45, 10, 2, 14, 99], ⟨areaIndex (0,5,6), true, (5403/31250)⟩⟩, ⟨.polynomial 22, [19, 120, 116, 149, 145, 121, 96], ⟨areaIndex (0,1,7), true, (99063/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,1,7), true, (99063/500000)⟩, ⟨areaIndex (0,5,6), true, (5403/31250)⟩, ⟨areaIndex (3,1,7), true, (21743/100000)⟩, ⟨areaIndex (0,6,7), true, (138307/1000000)⟩, ⟨areaIndex (0,4,6), true, (209257/1000000)⟩, ⟨areaIndex (0,5,1), true, (1857/12500)⟩, ⟨areaIndex (4,1,9), true, (97791/1000000)⟩, ⟨areaIndex (5,1,7), true, (51041/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [137, 149, 20, 13, 155, 30, 110], ⟨areaIndex (3,1,6), true, (187089/1000000)⟩⟩, ⟨.polynomial 25, [136, 150, 20, 14, 13, 31, 111], ⟨areaIndex (3,6,9), true, (193767/1000000)⟩⟩, ⟨.polynomial 26, [120, 42, 18, 25, 137, 123, 105], ⟨areaIndex (3,7,9), true, (199639/1000000)⟩⟩, ⟨.polynomial 27, [53, 36, 138, 124, 63, 122, 99], ⟨areaIndex (2,5,7), true, (154613/1000000)⟩⟩, ⟨.polynomial 62, [50, 20, 135, 122, 15, 117, 106], ⟨areaIndex (5,6,9), true, (241089/1000000)⟩⟩, ⟨.polynomial 63, [23, 46, 123, 136, 21, 51, 106], ⟨areaIndex (5,1,6), true, (132511/500000)⟩⟩, ⟨.polynomial 64, [24, 43, 124, 21, 22, 123, 107], ⟨areaIndex (5,1,7), true, (31341/250000)⟩⟩, ⟨.polynomial 65, [29, 44, 27, 31, 162, 122, 109], ⟨areaIndex (0,7,9), true, (111799/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,7,9), true, (111799/500000)⟩, ⟨areaIndex (5,1,7), true, (31341/250000)⟩, ⟨areaIndex (5,1,6), true, (132511/500000)⟩, ⟨areaIndex (5,6,9), true, (241089/1000000)⟩, ⟨areaIndex (2,5,7), true, (154613/1000000)⟩, ⟨areaIndex (3,7,9), true, (199639/1000000)⟩, ⟨areaIndex (3,6,9), true, (193767/1000000)⟩, ⟨areaIndex (3,1,6), true, (187089/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [162, 157, 21], ⟨areaIndex (0,2,3), true, (1777/6250)⟩⟩, ⟨.polynomial 67, [31, 57, 111], ⟨areaIndex (0,4,1), false, (366007/500000)⟩⟩, ⟨.polynomial 29, [164, 14, 21], ⟨areaIndex (0,2,4), true, (430943/1000000)⟩⟩, ⟨.polynomial 68, [165, 12, 144], ⟨areaIndex (0,2,5), true, (22431/62500)⟩⟩, ⟨.polynomial 69, [166, 15, 37], ⟨areaIndex (0,2,7), true, (82469/250000)⟩⟩, ⟨.polynomial 31, [159, 13, 130], ⟨areaIndex (0,4,1), true, (192063/500000)⟩⟩, ⟨.polynomial 32, [160, 6, 129], ⟨areaIndex (0,4,9), true, (204799/500000)⟩⟩, ⟨.polynomial 33, [28, 146, 14], ⟨areaIndex (2,3,1), true, (378409/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,3,1), true, (378409/1000000)⟩, ⟨areaIndex (0,4,9), true, (204799/500000)⟩, ⟨areaIndex (0,4,1), true, (192063/500000)⟩, ⟨areaIndex (0,2,7), true, (82469/250000)⟩, ⟨areaIndex (0,2,5), true, (22431/62500)⟩, ⟨areaIndex (0,2,4), true, (430943/1000000)⟩, ⟨areaIndex (0,4,1), false, (366007/500000)⟩, ⟨areaIndex (0,2,3), true, (1777/6250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [29, 143, 14], ⟨areaIndex (2,3,9), true, (385087/1000000)⟩⟩, ⟨.polynomial 35, [26, 13, 136], ⟨areaIndex (2,4,5), true, (15277/40000)⟩⟩, ⟨.polynomial 70, [0, 119, 67], ⟨areaIndex (2,5,9), false, (74357/100000)⟩⟩, ⟨.polynomial 36, [152, 150, 13], ⟨areaIndex (2,5,1), true, (225511/500000)⟩⟩, ⟨.polynomial 37, [153, 147, 15], ⟨areaIndex (2,5,9), true, (427089/1000000)⟩⟩, ⟨.polynomial 40, [44, 18, 136], ⟨areaIndex (3,4,9), true, (50351/125000)⟩⟩, ⟨.polynomial 71, [9, 60], ⟨areaIndex (0,2,9), true, (25031/200000)⟩⟩, ⟨.polynomial 44, [14], ⟨areaIndex (2,3,4), true, (1777/6250)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,4), true, (1777/6250)⟩, ⟨areaIndex (0,2,9), true, (25031/200000)⟩, ⟨areaIndex (3,4,9), true, (50351/125000)⟩, ⟨areaIndex (2,5,9), true, (427089/1000000)⟩, ⟨areaIndex (2,5,1), true, (225511/500000)⟩, ⟨areaIndex (2,5,9), false, (74357/100000)⟩, ⟨areaIndex (2,4,5), true, (15277/40000)⟩, ⟨areaIndex (2,3,9), true, (385087/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [135, 37, 173, 178, 10, 161, 148], ⟨areaIndex (4,1,6), true, (7176/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [136, 38, 174, 179, 171, 34, 48], ⟨areaIndex (4,6,7), true, (26387/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [137, 39, 175, 180, 11, 161, 4], ⟨areaIndex (4,6,9), true, (29177/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [138, 40, 176, 181, 32, 7, 149], ⟨areaIndex (5,1,6), true, (54531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [139, 41, 177, 182, 28, 43, 30], ⟨areaIndex (1,6,7), true, (246609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [140, 42, 178, 183, 21, 53, 26], ⟨areaIndex (6,7,9), true, (123817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [140, 41, 34, 184, 173, 38, 36], ⟨areaIndex (1,6,9), true, (11887/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [21, 148, 31, 177, 22, 7, 15], ⟨areaIndex (2,3,7), true, (296273/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,7), true, (296273/1000000)⟩, ⟨areaIndex (1,6,9), true, (11887/125000)⟩, ⟨areaIndex (6,7,9), true, (123817/500000)⟩, ⟨areaIndex (1,6,7), true, (246609/1000000)⟩, ⟨areaIndex (5,1,6), true, (54531/200000)⟩, ⟨areaIndex (4,6,9), true, (29177/62500)⟩, ⟨areaIndex (4,6,7), true, (26387/250000)⟩, ⟨areaIndex (4,1,6), true, (7176/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [22, 149, 32, 178, 21, 169], ⟨areaIndex (2,4,7), true, (3573/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [136, 152, 29, 0, 41, 39, 146], ⟨areaIndex (1,7,9), true, (47359/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [136, 9, 165, 45, 13, 152, 147], ⟨areaIndex (5,6,9), true, (53611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [137, 152, 50, 2, 137], ⟨areaIndex (2,1,7), false, (25623/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [138, 153, 51, 3, 137, 44], ⟨areaIndex (2,7,9), false, (62463/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [139, 154, 52, 4, 16, 155, 150], ⟨areaIndex (5,7,9), true, (2007/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [139, 11, 165, 49, 193, 24, 181], ⟨areaIndex (0,1,6), true, (123889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [140, 154, 63, 6, 194, 25, 182], ⟨areaIndex (0,1,7), true, (56297/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,7), true, (56297/250000)⟩, ⟨areaIndex (0,1,6), true, (123889/1000000)⟩, ⟨areaIndex (5,7,9), true, (2007/15625)⟩, ⟨areaIndex (2,7,9), false, (62463/100000)⟩, ⟨areaIndex (2,1,7), false, (25623/40000)⟩, ⟨areaIndex (5,6,9), true, (53611/200000)⟩, ⟨areaIndex (1,7,9), true, (47359/500000)⟩, ⟨areaIndex (2,4,7), true, (3573/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [140, 12, 171, 173, 16, 54, 164], ⟨areaIndex (3,4,6), true, (75289/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [22, 6, 168, 174, 23, 176], ⟨areaIndex (2,4,6), true, (16821/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [23, 7, 169, 175, 144, 162, 48], ⟨areaIndex (4,1,6), false, (314783/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [7, 14, 68, 174, 51, 6], ⟨areaIndex (2,6,9), false, (136499/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [7, 14, 171, 69, 154, 190, 29], ⟨areaIndex (0,4,6), false, (3999/10000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [8, 15, 172, 70, 13, 28], ⟨areaIndex (2,3,6), true, (104879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [143, 165, 167, 69, 30, 183, 26], ⟨areaIndex (2,1,7), true, (443299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [144, 166, 168, 70, 1, 5, 180], ⟨areaIndex (2,6,7), true, (20327/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,6,7), true, (20327/200000)⟩, ⟨areaIndex (2,1,7), true, (443299/1000000)⟩, ⟨areaIndex (2,3,6), true, (104879/1000000)⟩, ⟨areaIndex (0,4,6), false, (3999/10000)⟩, ⟨areaIndex (2,6,9), false, (136499/500000)⟩, ⟨areaIndex (4,1,6), false, (314783/500000)⟩, ⟨areaIndex (2,4,6), true, (16821/125000)⟩, ⟨areaIndex (3,4,6), true, (75289/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [145, 167, 169, 71, 47, 23, 20], ⟨areaIndex (1,6,7), true, (247443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [146, 168, 170, 72, 47, 22, 14], ⟨areaIndex (6,7,9), true, (126053/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 1, 24, 167, 151, 58, 6], ⟨areaIndex (2,7,9), false, (312003/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 2, 25, 168, 175, 10], ⟨areaIndex (3,4,7), true, (115641/1000000)⟩⟩, ⟨.polynomial 47, [206, 56, 10], ⟨areaIndex (0,2,4), true, (17473/40000)⟩⟩, ⟨.polynomial 72, [207, 56, 5], ⟨areaIndex (0,2,7), true, (166471/500000)⟩⟩, ⟨.polynomial 49, [200, 14, 171], ⟨areaIndex (0,4,1), true, (102797/250000)⟩⟩, ⟨.polynomial 73, [9, 182, 53], ⟨areaIndex (2,3,9), true, (195823/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,3,9), true, (195823/500000)⟩, ⟨areaIndex (0,4,1), true, (102797/250000)⟩, ⟨areaIndex (0,2,7), true, (166471/500000)⟩, ⟨areaIndex (0,2,4), true, (17473/40000)⟩, ⟨areaIndex (3,4,7), true, (115641/1000000)⟩, ⟨areaIndex (2,7,9), false, (312003/500000)⟩, ⟨areaIndex (6,7,9), true, (126053/500000)⟩, ⟨areaIndex (1,6,7), true, (247443/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [23, 52, 175], ⟨areaIndex (2,4,5), true, (390533/1000000)⟩⟩, ⟨.polynomial 74, [15, 184, 30], ⟨areaIndex (2,4,9), true, (434/625)⟩⟩, ⟨.polynomial 53, [191, 185, 23], ⟨areaIndex (2,5,9), true, (90811/200000)⟩⟩, ⟨.polynomial 75, [11, 186, 9], ⟨areaIndex (2,7,9), true, (446741/1000000)⟩⟩, ⟨.polynomial 76, [8, 62, 177], ⟨areaIndex (3,4,1), true, (426071/1000000)⟩⟩, ⟨.polynomial 77, [29, 188, 5, 13, 10], ⟨areaIndex (2,3,6), true, (21589/200000)⟩⟩, ⟨.polynomial 9, [5, 189, 4, 195, 43], ⟨areaIndex (2,4,6), true, (27139/200000)⟩⟩, ⟨.polynomial 10, [10, 180, 209, 200, 53], ⟨areaIndex (2,4,7), true, (143667/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,7), true, (143667/1000000)⟩, ⟨areaIndex (2,4,6), true, (27139/200000)⟩, ⟨areaIndex (2,3,6), true, (21589/200000)⟩, ⟨areaIndex (3,4,1), true, (426071/1000000)⟩, ⟨areaIndex (2,7,9), true, (446741/1000000)⟩, ⟨areaIndex (2,5,9), true, (90811/200000)⟩, ⟨areaIndex (2,4,9), true, (434/625)⟩, ⟨areaIndex (2,4,5), true, (390533/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 78, [3, 38, 23, 181, 21], ⟨areaIndex (3,4,7), true, (57959/500000)⟩⟩, ⟨.polynomial 13, [220, 71, 208, 202, 55], ⟨areaIndex (2,1,9), true, (50297/500000)⟩⟩, ⟨.polynomial 79, [215, 41, 27, 25, 21], ⟨areaIndex (3,1,6), true, (200103/1000000)⟩⟩, ⟨.polynomial 14, [9, 180, 1, 185, 48], ⟨areaIndex (4,1,9), true, (99431/1000000)⟩⟩, ⟨.polynomial 59, [11, 211, 9, 13, 117, 116, 169], ⟨areaIndex (0,5,1), true, (183709/1000000)⟩⟩, ⟨.polynomial 80, [5, 212, 184, 224, 9, 14, 170], ⟨areaIndex (0,1,7), true, (23469/100000)⟩⟩, ⟨.polynomial 19, [46, 31, 9, 224, 207, 219, 174], ⟨areaIndex (0,4,6), true, (211201/1000000)⟩⟩, ⟨.polynomial 60, [73, 225, 24, 220, 39, 32, 175], ⟨areaIndex (0,6,7), true, (74359/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,6,7), true, (74359/500000)⟩, ⟨areaIndex (0,4,6), true, (211201/1000000)⟩, ⟨areaIndex (0,1,7), true, (23469/100000)⟩, ⟨areaIndex (0,5,1), true, (183709/1000000)⟩, ⟨areaIndex (4,1,9), true, (99431/1000000)⟩, ⟨areaIndex (3,1,6), true, (200103/1000000)⟩, ⟨areaIndex (2,1,9), true, (50297/500000)⟩, ⟨areaIndex (3,4,7), true, (57959/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [194, 8, 65, 48, 193, 209, 175], ⟨areaIndex (3,1,7), true, (46713/200000)⟩⟩, ⟨.polynomial 25, [15, 222, 58, 11, 50, 32, 183], ⟨areaIndex (3,6,9), true, (26537/125000)⟩⟩, ⟨.polynomial 26, [192, 42, 15, 9, 16, 195, 177], ⟨areaIndex (3,7,9), true, (41961/200000)⟩⟩, ⟨.polynomial 81, [63, 192, 71, 20, 21, 195, 177], ⟨areaIndex (0,5,7), true, (19691/125000)⟩⟩, ⟨.polynomial 27, [52, 38, 18, 197, 20, 195, 172], ⟨areaIndex (2,5,7), true, (20481/125000)⟩⟩, ⟨.polynomial 63, [20, 46, 195, 208, 18, 52, 178], ⟨areaIndex (5,1,6), true, (290153/1000000)⟩⟩, ⟨.polynomial 64, [21, 44, 196, 31, 19, 195, 179], ⟨areaIndex (5,1,7), true, (17177/125000)⟩⟩, ⟨.polynomial 82, [26, 48, 24, 206, 234, 52, 181], ⟨areaIndex (0,6,9), true, (28111/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,6,9), true, (28111/200000)⟩, ⟨areaIndex (5,1,7), true, (17177/125000)⟩, ⟨areaIndex (5,1,6), true, (290153/1000000)⟩, ⟨areaIndex (2,5,7), true, (20481/125000)⟩, ⟨areaIndex (0,5,7), true, (19691/125000)⟩, ⟨areaIndex (3,7,9), true, (41961/200000)⟩, ⟨areaIndex (3,6,9), true, (26537/125000)⟩, ⟨areaIndex (3,1,7), true, (46713/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [27, 46, 25, 20, 235, 195, 182], ⟨areaIndex (0,7,9), true, (266651/1000000)⟩⟩, ⟨.polynomial 66, [235, 230, 19], ⟨areaIndex (0,2,3), true, (58789/200000)⟩⟩, ⟨.polynomial 67, [29, 130, 184], ⟨areaIndex (0,4,1), false, (68867/100000)⟩⟩, ⟨.polynomial 29, [237, 12, 20], ⟨areaIndex (0,2,4), true, (54987/125000)⟩⟩, ⟨.polynomial 69, [238, 12, 36], ⟨areaIndex (0,2,7), true, (343353/1000000)⟩⟩, ⟨.polynomial 30, [231, 9, 204], ⟨areaIndex (0,4,5), true, (42941/125000)⟩⟩, ⟨.polynomial 31, [232, 16, 203], ⟨areaIndex (0,4,1), true, (42069/100000)⟩⟩, ⟨.polynomial 32, [233, 6, 202], ⟨areaIndex (0,4,9), true, (452651/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,9), true, (452651/1000000)⟩, ⟨areaIndex (0,4,1), true, (42069/100000)⟩, ⟨areaIndex (0,4,5), true, (42941/125000)⟩, ⟨areaIndex (0,2,7), true, (343353/1000000)⟩, ⟨areaIndex (0,2,4), true, (54987/125000)⟩, ⟨areaIndex (0,4,1), false, (68867/100000)⟩, ⟨areaIndex (0,2,3), true, (58789/200000)⟩, ⟨areaIndex (0,7,9), true, (266651/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [26, 219, 21], ⟨areaIndex (2,3,1), true, (50131/125000)⟩⟩, ⟨.polynomial 34, [27, 216, 15], ⟨areaIndex (2,3,9), true, (413241/1000000)⟩⟩, ⟨.polynomial 35, [26, 13, 209], ⟨areaIndex (2,4,5), true, (80103/200000)⟩⟩, ⟨.polynomial 70, [192, 32, 140], ⟨areaIndex (2,4,5), false, (8393/12500)⟩⟩, ⟨.polynomial 70, [1, 193, 141], ⟨areaIndex (2,5,9), false, (36249/50000)⟩⟩, ⟨.polynomial 83, [30, 220, 66], ⟨areaIndex (2,4,9), true, (695527/1000000)⟩⟩, ⟨.polynomial 36, [227, 225, 16], ⟨areaIndex (2,5,1), true, (476153/1000000)⟩⟩, ⟨.polynomial 84, [30, 216, 214], ⟨areaIndex (3,4,5), true, (150959/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,5), true, (150959/500000)⟩, ⟨areaIndex (2,5,1), true, (476153/1000000)⟩, ⟨areaIndex (2,4,9), true, (695527/1000000)⟩, ⟨areaIndex (2,5,9), false, (36249/50000)⟩, ⟨areaIndex (2,4,5), false, (8393/12500)⟩, ⟨areaIndex (2,4,5), true, (80103/200000)⟩, ⟨areaIndex (2,3,9), true, (413241/1000000)⟩, ⟨areaIndex (2,3,1), true, (50131/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 85, [31, 23, 213], ⟨areaIndex (3,4,1), true, (442483/1000000)⟩⟩, ⟨.polynomial 40, [32, 22, 212], ⟨areaIndex (3,4,9), true, (418723/1000000)⟩⟩, ⟨.polynomial 71, [13, 47], ⟨areaIndex (0,2,9), true, (26783/200000)⟩⟩, ⟨.polynomial 44, [17], ⟨areaIndex (2,3,4), true, (58789/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [211, 38, 249, 254, 14, 9, 4], ⟨areaIndex (4,5,6), true, (166719/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [212, 39, 250, 255, 14, 238, 4], ⟨areaIndex (4,1,6), true, (121003/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [213, 40, 251, 256, 248, 38, 37], ⟨areaIndex (4,6,7), true, (108789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [214, 41, 252, 257, 15, 9, 5], ⟨areaIndex (4,6,9), true, (486569/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,6,9), true, (486569/1000000)⟩, ⟨areaIndex (4,6,7), true, (108789/1000000)⟩, ⟨areaIndex (4,1,6), true, (121003/250000)⟩, ⟨areaIndex (4,5,6), true, (166719/500000)⟩, ⟨areaIndex (2,3,4), true, (58789/200000)⟩, ⟨areaIndex (0,2,9), true, (26783/200000)⟩, ⟨areaIndex (3,4,9), true, (418723/1000000)⟩, ⟨areaIndex (3,4,1), true, (442483/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [215, 42, 253, 258, 35, 9, 226], ⟨areaIndex (5,1,6), true, (4658/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [216, 43, 254, 259, 35, 58, 32], ⟨areaIndex (1,6,7), true, (278849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [217, 44, 255, 260, 25, 46, 31], ⟨areaIndex (6,7,9), true, (68701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [217, 44, 36, 261, 250, 41, 39], ⟨areaIndex (1,6,9), true, (96191/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [25, 225, 38, 254, 26, 8, 19], ⟨areaIndex (2,3,7), true, (38551/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [26, 226, 39, 255, 25, 246], ⟨areaIndex (2,4,7), true, (38281/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [27, 227, 40, 256, 265, 212], ⟨areaIndex (2,1,7), false, (627207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [28, 228, 41, 257, 12, 212, 45], ⟨areaIndex (2,7,9), false, (608097/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,7,9), false, (608097/1000000)⟩, ⟨areaIndex (2,1,7), false, (627207/1000000)⟩, ⟨areaIndex (2,4,7), true, (38281/250000)⟩, ⟨areaIndex (2,3,7), true, (38551/125000)⟩, ⟨areaIndex (1,6,9), true, (96191/1000000)⟩, ⟨areaIndex (6,7,9), true, (68701/250000)⟩, ⟨areaIndex (1,6,7), true, (278849/1000000)⟩, ⟨areaIndex (5,1,6), true, (4658/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [20, 231, 35, 2, 46, 44, 225], ⟨areaIndex (1,7,9), true, (95621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [215, 11, 244, 50, 54, 231, 226], ⟨areaIndex (5,6,9), true, (292379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [216, 231, 67, 4, 55, 232, 227], ⟨areaIndex (5,7,9), true, (131309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [216, 11, 242, 52, 270, 28, 258], ⟨areaIndex (0,1,6), true, (127769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [217, 231, 56, 6, 271, 29, 259], ⟨areaIndex (0,1,7), true, (13001/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [218, 232, 57, 7, 219, 49], ⟨areaIndex (4,1,7), false, (259259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [218, 13, 249, 251, 18, 22, 21], ⟨areaIndex (3,4,6), true, (155643/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [26, 5, 246, 252, 28, 25], ⟨areaIndex (2,4,6), true, (140599/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,4,6), true, (140599/1000000)⟩, ⟨areaIndex (3,4,6), true, (155643/500000)⟩, ⟨areaIndex (4,1,7), false, (259259/1000000)⟩, ⟨areaIndex (0,1,7), true, (13001/50000)⟩, ⟨areaIndex (0,1,6), true, (127769/1000000)⟩, ⟨areaIndex (5,7,9), true, (131309/1000000)⟩, ⟨areaIndex (5,6,9), true, (292379/1000000)⟩, ⟨areaIndex (1,7,9), true, (95621/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [9, 14, 72, 251, 54, 8], ⟨areaIndex (2,6,9), false, (111453/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [9, 14, 248, 73, 231, 267, 33], ⟨areaIndex (0,4,6), false, (379273/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [10, 15, 249, 74, 13, 32], ⟨areaIndex (2,3,6), true, (58117/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [11, 16, 250, 75, 225, 5, 55], ⟨areaIndex (4,1,6), false, (123797/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [221, 243, 245, 59, 1, 4, 257], ⟨areaIndex (2,6,7), true, (26111/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [1, 19, 22, 242, 33, 30, 258], ⟨areaIndex (2,5,7), false, (354893/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [2, 20, 23, 243, 227, 60, 5], ⟨areaIndex (2,7,9), false, (606569/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 21, 24, 244, 30, 8], ⟨areaIndex (3,4,7), true, (124537/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,7), true, (124537/1000000)⟩, ⟨areaIndex (2,7,9), false, (606569/1000000)⟩, ⟨areaIndex (2,5,7), false, (354893/1000000)⟩, ⟨areaIndex (2,6,7), true, (26111/250000)⟩, ⟨areaIndex (4,1,6), false, (123797/200000)⟩, ⟨areaIndex (2,3,6), true, (58117/500000)⟩, ⟨areaIndex (0,4,6), false, (379273/1000000)⟩, ⟨areaIndex (2,6,9), false, (111453/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [282, 57, 8], ⟨areaIndex (0,2,4), true, (278/625)⟩⟩, ⟨.polynomial 49, [275, 12, 246], ⟨areaIndex (0,4,1), true, (22301/50000)⟩⟩, ⟨.polynomial 73, [7, 257, 56], ⟨areaIndex (2,3,9), true, (42153/100000)⟩⟩, ⟨.polynomial 86, [11, 262, 29], ⟨areaIndex (2,4,1), true, (717611/1000000)⟩⟩, ⟨.polynomial 74, [12, 259, 28], ⟨areaIndex (2,4,9), true, (90021/125000)⟩⟩, ⟨.polynomial 53, [266, 260, 19], ⟨areaIndex (2,5,9), true, (478379/1000000)⟩⟩, ⟨.polynomial 54, [265, 9, 28], ⟨areaIndex (2,1,7), true, (476293/1000000)⟩⟩, ⟨.polynomial 75, [10, 262, 28], ⟨areaIndex (2,7,9), true, (59031/125000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,7,9), true, (59031/125000)⟩, ⟨areaIndex (2,1,7), true, (476293/1000000)⟩, ⟨areaIndex (2,5,9), true, (478379/1000000)⟩, ⟨areaIndex (2,4,9), true, (90021/125000)⟩, ⟨areaIndex (2,4,1), true, (717611/1000000)⟩, ⟨areaIndex (2,3,9), true, (42153/100000)⟩, ⟨areaIndex (0,4,1), true, (22301/50000)⟩, ⟨areaIndex (0,2,4), true, (278/625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 75, [9, 11, 263], ⟨areaIndex (6,7,9), false, (3273/8000)⟩⟩, ⟨.polynomial 76, [9, 64, 254], ⟨areaIndex (3,4,1), true, (225551/500000)⟩⟩, ⟨.polynomial 77, [29, 265, 7, 13, 11], ⟨areaIndex (2,3,6), true, (29967/250000)⟩⟩, ⟨.polynomial 10, [10, 256, 285, 7, 56], ⟨areaIndex (2,4,7), true, (6279/40000)⟩⟩, ⟨.polynomial 87, [0, 72, 7, 257, 242], ⟨areaIndex (4,7,9), true, (4711/50000)⟩⟩, ⟨.polynomial 78, [3, 38, 22, 258, 17], ⟨areaIndex (3,4,7), true, (31513/250000)⟩⟩, ⟨.polynomial 13, [297, 74, 285, 10, 59], ⟨areaIndex (2,1,9), true, (22067/200000)⟩⟩, ⟨.polynomial 79, [292, 41, 27, 24, 21], ⟨areaIndex (3,1,6), true, (55887/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,1,6), true, (55887/250000)⟩, ⟨areaIndex (2,1,9), true, (22067/200000)⟩, ⟨areaIndex (3,4,7), true, (31513/250000)⟩, ⟨areaIndex (4,7,9), true, (4711/50000)⟩, ⟨areaIndex (2,4,7), true, (6279/40000)⟩, ⟨areaIndex (2,3,6), true, (29967/250000)⟩, ⟨areaIndex (3,4,1), true, (225551/500000)⟩, ⟨areaIndex (6,7,9), false, (3273/8000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 88, [293, 40, 64, 25, 22], ⟨areaIndex (3,6,9), true, (234669/1000000)⟩⟩, ⟨.polynomial 89, [20, 41, 272, 42, 8], ⟨areaIndex (2,4,6), true, (148943/1000000)⟩⟩, ⟨.polynomial 90, [37, 31, 10, 267, 20], ⟨areaIndex (3,7,9), true, (118931/500000)⟩⟩, ⟨.polynomial 14, [14, 260, 4, 265, 54], ⟨areaIndex (4,1,9), true, (13317/125000)⟩⟩, ⟨.polynomial 91, [3, 35, 1, 40, 11], ⟨areaIndex (3,1,9), true, (110771/1000000)⟩⟩, ⟨.polynomial 80, [9, 292, 8, 304, 13, 19, 250], ⟨areaIndex (0,1,7), true, (66741/250000)⟩⟩, ⟨.polynomial 19, [50, 34, 12, 304, 18, 299, 254], ⟨areaIndex (0,4,6), true, (22159/100000)⟩⟩, ⟨.polynomial 20, [273, 11, 72, 51, 272, 19, 59], ⟨areaIndex (3,1,7), true, (258777/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,1,7), true, (258777/1000000)⟩, ⟨areaIndex (0,4,6), true, (22159/100000)⟩, ⟨areaIndex (0,1,7), true, (66741/250000)⟩, ⟨areaIndex (3,1,9), true, (110771/1000000)⟩, ⟨areaIndex (4,1,9), true, (13317/125000)⟩, ⟨areaIndex (3,7,9), true, (118931/500000)⟩, ⟨areaIndex (2,4,6), true, (148943/1000000)⟩, ⟨areaIndex (3,6,9), true, (234669/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [265, 12, 4, 75, 270, 17, 25], ⟨areaIndex (4,5,1), true, (125871/1000000)⟩⟩, ⟨.polynomial 93, [0, 280, 51, 19, 52, 10, 254], ⟨areaIndex (5,1,6), true, (39937/125000)⟩⟩, ⟨.polynomial 94, [6, 15, 11, 35, 21, 10, 256], ⟨areaIndex (3,6,9), true, (29679/125000)⟩⟩, ⟨.polynomial 27, [55, 40, 22, 276, 24, 274, 251], ⟨areaIndex (2,5,7), true, (172489/1000000)⟩⟩, ⟨.polynomial 65, [27, 43, 26, 20, 311, 15, 258], ⟨areaIndex (0,7,9), true, (149417/500000)⟩⟩, ⟨.polynomial 66, [311, 306, 18], ⟨areaIndex (0,2,3), true, (76467/250000)⟩⟩, ⟨.polynomial 67, [206, 28, 260], ⟨areaIndex (0,2,4), false, (27179/40000)⟩⟩, ⟨.polynomial 67, [30, 207, 261], ⟨areaIndex (0,4,1), false, (136139/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,1), false, (136139/200000)⟩, ⟨areaIndex (0,2,4), false, (27179/40000)⟩, ⟨areaIndex (0,2,3), true, (76467/250000)⟩, ⟨areaIndex (0,7,9), true, (149417/500000)⟩, ⟨areaIndex (2,5,7), true, (172489/1000000)⟩, ⟨areaIndex (3,6,9), true, (29679/125000)⟩, ⟨areaIndex (5,1,6), true, (39937/125000)⟩, ⟨areaIndex (4,5,1), true, (125871/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 29, [314, 9, 14], ⟨areaIndex (0,2,4), true, (463533/1000000)⟩⟩, ⟨.polynomial 31, [307, 11, 278], ⟨areaIndex (0,4,1), true, (113241/250000)⟩⟩, ⟨.polynomial 32, [308, 5, 21], ⟨areaIndex (0,4,9), true, (243027/500000)⟩⟩, ⟨.polynomial 33, [24, 294, 19], ⟨areaIndex (2,3,1), true, (6819/15625)⟩⟩, ⟨.polynomial 34, [25, 291, 9], ⟨areaIndex (2,3,9), true, (4503/10000)⟩⟩, ⟨.polynomial 35, [25, 9, 284], ⟨areaIndex (2,4,5), true, (6601/15625)⟩⟩, ⟨.polynomial 70, [267, 32, 215], ⟨areaIndex (2,4,5), false, (161779/250000)⟩⟩, ⟨.polynomial 70, [1, 268, 216], ⟨areaIndex (2,5,9), false, (703031/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,9), false, (703031/1000000)⟩, ⟨areaIndex (2,4,5), false, (161779/250000)⟩, ⟨areaIndex (2,4,5), true, (6601/15625)⟩, ⟨areaIndex (2,3,9), true, (4503/10000)⟩, ⟨areaIndex (2,3,1), true, (6819/15625)⟩, ⟨areaIndex (0,4,9), true, (243027/500000)⟩, ⟨areaIndex (0,4,1), true, (113241/250000)⟩, ⟨areaIndex (0,2,4), true, (463533/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 95, [28, 33, 285], ⟨areaIndex (2,4,1), true, (181567/250000)⟩⟩, ⟨.polynomial 83, [23, 296, 65], ⟨areaIndex (2,4,9), true, (11383/15625)⟩⟩, ⟨.polynomial 36, [303, 301, 16], ⟨areaIndex (2,5,1), true, (63187/125000)⟩⟩, ⟨.polynomial 84, [29, 292, 290], ⟨areaIndex (3,4,5), true, (78013/250000)⟩⟩, ⟨.polynomial 85, [30, 20, 289], ⟨areaIndex (3,4,1), true, (477829/1000000)⟩⟩, ⟨.polynomial 40, [31, 26, 32], ⟨areaIndex (3,4,9), true, (229067/500000)⟩⟩, ⟨.polynomial 96, [65, 269], ⟨areaIndex (3,6,7), true, (233821/1000000)⟩⟩, ⟨.polynomial 44, [17], ⟨areaIndex (2,3,4), true, (76467/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,4), true, (76467/250000)⟩, ⟨areaIndex (3,6,7), true, (233821/1000000)⟩, ⟨areaIndex (3,4,9), true, (229067/500000)⟩, ⟨areaIndex (3,4,1), true, (477829/1000000)⟩, ⟨areaIndex (3,4,5), true, (78013/250000)⟩, ⟨areaIndex (2,5,1), true, (63187/125000)⟩, ⟨areaIndex (2,4,9), true, (11383/15625)⟩, ⟨areaIndex (2,4,1), true, (181567/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [287, 37, 325, 330, 14, 7, 3], ⟨areaIndex (4,1,6), true, (32309/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [288, 38, 326, 331, 323, 37, 35], ⟨areaIndex (4,6,7), true, (113819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [289, 39, 327, 332, 15, 8, 4], ⟨areaIndex (4,6,9), true, (523873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [290, 40, 328, 333, 29, 44, 27], ⟨areaIndex (1,6,7), true, (61543/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [291, 41, 329, 334, 323, 37, 31], ⟨areaIndex (1,6,9), true, (100533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [292, 42, 330, 335, 24, 45, 34], ⟨areaIndex (6,7,9), true, (305019/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [22, 299, 32, 328, 24, 6, 18], ⟨areaIndex (2,3,7), true, (40463/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [23, 300, 33, 329, 22, 14], ⟨areaIndex (2,4,7), true, (40639/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,4,7), true, (40639/250000)⟩, ⟨areaIndex (2,3,7), true, (40463/125000)⟩, ⟨areaIndex (6,7,9), true, (305019/1000000)⟩, ⟨areaIndex (1,6,9), true, (100533/1000000)⟩, ⟨areaIndex (1,6,7), true, (61543/200000)⟩, ⟨areaIndex (4,6,9), true, (523873/1000000)⟩, ⟨areaIndex (4,6,7), true, (113819/1000000)⟩, ⟨areaIndex (4,1,6), true, (32309/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [17, 303, 28, 0, 41, 36, 297], ⟨areaIndex (1,7,9), true, (99099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [287, 8, 316, 39, 51, 303, 298], ⟨areaIndex (5,6,9), true, (320291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [288, 303, 51, 2, 288], ⟨areaIndex (2,1,7), false, (620939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [289, 304, 52, 3, 288, 44], ⟨areaIndex (2,7,9), false, (150119/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [290, 305, 53, 4, 18, 40], ⟨areaIndex (4,7,9), true, (3033/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [291, 306, 54, 5, 55, 307, 302], ⟨areaIndex (5,7,9), true, (13389/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [291, 11, 317, 44, 345, 28, 333], ⟨areaIndex (0,1,6), true, (131193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [292, 12, 318, 45, 22, 48], ⟨areaIndex (2,1,6), true, (95809/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,1,6), true, (95809/1000000)⟩, ⟨areaIndex (0,1,6), true, (131193/1000000)⟩, ⟨areaIndex (5,7,9), true, (13389/100000)⟩, ⟨areaIndex (4,7,9), true, (3033/31250)⟩, ⟨areaIndex (2,7,9), false, (150119/250000)⟩, ⟨areaIndex (2,1,7), false, (620939/1000000)⟩, ⟨areaIndex (5,6,9), true, (320291/1000000)⟩, ⟨areaIndex (1,7,9), true, (99099/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [293, 3, 56, 8, 347, 30, 335], ⟨areaIndex (0,1,7), true, (57389/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [294, 4, 57, 9, 295, 45], ⟨areaIndex (4,1,7), false, (55483/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [295, 5, 58, 10, 295], ⟨areaIndex (4,7,9), false, (241691/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [27, 9, 322, 328, 29, 25], ⟨areaIndex (2,4,6), true, (2379/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [28, 10, 323, 329, 20, 24, 22], ⟨areaIndex (3,4,6), true, (81707/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [10, 17, 72, 5, 10], ⟨areaIndex (2,1,6), false, (10439/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [11, 18, 73, 6, 55, 10], ⟨areaIndex (2,6,9), false, (183341/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [11, 17, 326, 74, 40, 345, 36], ⟨areaIndex (0,4,6), false, (35711/100000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,6), false, (35711/100000)⟩, ⟨areaIndex (2,6,9), false, (183341/1000000)⟩, ⟨areaIndex (2,1,6), false, (10439/50000)⟩, ⟨areaIndex (3,4,6), true, (81707/250000)⟩, ⟨areaIndex (2,4,6), true, (2379/15625)⟩, ⟨areaIndex (4,7,9), false, (241691/1000000)⟩, ⟨areaIndex (4,1,7), false, (55483/250000)⟩, ⟨areaIndex (0,1,7), true, (57389/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [12, 18, 327, 75, 17, 35], ⟨areaIndex (2,3,6), true, (128457/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,1, true⟩, [13, 19, 328, 76, 305, 49, 52], ⟨areaIndex (3,1,6), false, (23977/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [14, 20, 329, 77, 304, 8, 54], ⟨areaIndex (4,1,6), false, (302067/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [15, 21, 330, 78, 304, 8], ⟨areaIndex (4,6,9), false, (25029/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [301, 323, 325, 62, 3, 8, 337], ⟨areaIndex (2,6,7), true, (108303/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [2, 25, 27, 322, 38, 34, 338], ⟨areaIndex (2,5,7), false, (316031/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [3, 26, 28, 323, 308, 8], ⟨areaIndex (2,1,7), false, (24343/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [4, 27, 29, 324, 308, 64, 8], ⟨areaIndex (2,7,9), false, (9123/15625)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,7,9), false, (9123/15625)⟩, ⟨areaIndex (2,1,7), false, (24343/40000)⟩, ⟨areaIndex (2,5,7), false, (316031/1000000)⟩, ⟨areaIndex (2,6,7), true, (108303/1000000)⟩, ⟨areaIndex (4,6,9), false, (25029/40000)⟩, ⟨areaIndex (4,1,6), false, (302067/500000)⟩, ⟨areaIndex (3,1,6), false, (23977/62500)⟩, ⟨areaIndex (2,3,6), true, (128457/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 28, 30, 325, 35, 11], ⟨areaIndex (3,4,7), true, (70167/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [6, 29, 31, 326, 61, 30], ⟨areaIndex (4,7,9), true, (25179/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [7, 30, 32, 327, 7], ⟨areaIndex (1,6,7), false, (79463/200000)⟩⟩, ⟨.polynomial 49, [357, 18, 328], ⟨areaIndex (0,4,1), true, (94589/200000)⟩⟩, ⟨.polynomial 50, [358, 55, 2], ⟨areaIndex (0,4,9), true, (9851/20000)⟩⟩, ⟨.polynomial 73, [12, 340, 58], ⟨areaIndex (2,3,9), true, (458889/1000000)⟩⟩, ⟨.polynomial 86, [18, 22, 37], ⟨areaIndex (2,4,1), true, (765009/1000000)⟩⟩, ⟨.polynomial 54, [23, 10, 35], ⟨areaIndex (2,1,7), true, (511827/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,1,7), true, (511827/1000000)⟩, ⟨areaIndex (2,4,1), true, (765009/1000000)⟩, ⟨areaIndex (2,3,9), true, (458889/1000000)⟩, ⟨areaIndex (0,4,9), true, (9851/20000)⟩, ⟨areaIndex (0,4,1), true, (94589/200000)⟩, ⟨areaIndex (1,6,7), false, (79463/200000)⟩, ⟨areaIndex (4,7,9), true, (25179/250000)⟩, ⟨areaIndex (3,4,7), true, (70167/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [11, 343, 34], ⟨areaIndex (2,7,9), true, (253161/500000)⟩⟩, ⟨.polynomial 75, [9, 12, 344], ⟨areaIndex (6,7,9), false, (382569/1000000)⟩⟩, ⟨.polynomial 76, [9, 66, 335], ⟨areaIndex (3,4,1), true, (492111/1000000)⟩⟩, ⟨.polynomial 77, [36, 346, 5, 14, 11], ⟨areaIndex (2,3,6), true, (136679/1000000)⟩⟩, ⟨.polynomial 97, [4, 347, 77, 15, 12], ⟨areaIndex (2,1,6), true, (10199/100000)⟩⟩, ⟨.polynomial 13, [376, 73, 364, 6, 61], ⟨areaIndex (2,1,9), true, (59537/500000)⟩⟩, ⟨.polynomial 79, [371, 45, 31, 25, 20], ⟨areaIndex (0,4,6), true, (59271/250000)⟩⟩, ⟨.polynomial 79, [23, 21, 372, 46, 26], ⟨areaIndex (0,1,6), false, (272079/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,1,6), false, (272079/1000000)⟩, ⟨areaIndex (0,4,6), true, (59271/250000)⟩, ⟨areaIndex (2,1,9), true, (59537/500000)⟩, ⟨areaIndex (2,1,6), true, (10199/100000)⟩, ⟨areaIndex (2,3,6), true, (136679/1000000)⟩, ⟨areaIndex (3,4,1), true, (492111/1000000)⟩, ⟨areaIndex (6,7,9), false, (382569/1000000)⟩, ⟨areaIndex (2,7,9), true, (253161/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 98, [3, 46, 19, 47, 13], ⟨areaIndex (2,4,6), true, (170129/1000000)⟩⟩, ⟨.polynomial 99, [0, 44, 352, 48, 21], ⟨areaIndex (2,1,6), true, (52083/500000)⟩⟩, ⟨.polynomial 89, [21, 47, 353, 48, 8], ⟨areaIndex (2,4,6), true, (175973/1000000)⟩⟩, ⟨.polynomial 90, [44, 37, 10, 348, 21], ⟨areaIndex (3,7,9), true, (143069/500000)⟩⟩, ⟨.polynomial 100, [12, 50, 23, 345, 17], ⟨areaIndex (2,4,7), true, (171973/1000000)⟩⟩, ⟨.polynomial 101, [0, 44, 12, 346, 22], ⟨areaIndex (4,7,9), true, (105377/1000000)⟩⟩, ⟨.polynomial 102, [25, 0, 13, 52, 12], ⟨areaIndex (2,4,7), true, (45117/250000)⟩⟩, ⟨.polynomial 103, [56, 1, 3, 53, 13], ⟨areaIndex (3,4,7), true, (74767/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,7), true, (74767/500000)⟩, ⟨areaIndex (2,4,7), true, (45117/250000)⟩, ⟨areaIndex (4,7,9), true, (105377/1000000)⟩, ⟨areaIndex (2,4,7), true, (171973/1000000)⟩, ⟨areaIndex (3,7,9), true, (143069/500000)⟩, ⟨areaIndex (2,4,6), true, (175973/1000000)⟩, ⟨areaIndex (2,1,6), true, (52083/500000)⟩, ⟨areaIndex (2,4,6), true, (170129/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 104, [27, 19, 15, 9, 359, 378, 14], ⟨areaIndex (0,2,4), true, (475821/1000000)⟩⟩, ⟨.polynomial 80, [2, 376, 3, 388, 16, 21, 334], ⟨areaIndex (0,1,7), true, (151767/500000)⟩⟩, ⟨.polynomial 19, [58, 43, 15, 388, 19, 383, 338], ⟨areaIndex (0,4,6), true, (237943/1000000)⟩⟩, ⟨.polynomial 65, [2, 50, 23, 18, 390, 5, 337], ⟨areaIndex (0,7,9), true, (338183/1000000)⟩⟩, ⟨.polynomial 29, [390, 1, 9], ⟨areaIndex (0,2,4), true, (126729/250000)⟩⟩, ⟨.polynomial 105, [2, 13, 34], ⟨areaIndex (0,4,1), false, (63827/100000)⟩⟩, ⟨.polynomial 32, [384, 2, 8], ⟨areaIndex (0,4,9), true, (6707/12500)⟩⟩, ⟨.polynomial 106, [12, 13, 62], ⟨areaIndex (2,4,1), true, (797083/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,4,1), true, (797083/1000000)⟩, ⟨areaIndex (0,4,9), true, (6707/12500)⟩, ⟨areaIndex (0,4,1), false, (63827/100000)⟩, ⟨areaIndex (0,2,4), true, (126729/250000)⟩, ⟨areaIndex (0,7,9), true, (338183/1000000)⟩, ⟨areaIndex (0,4,6), true, (237943/1000000)⟩, ⟨areaIndex (0,1,7), true, (151767/500000)⟩, ⟨areaIndex (0,2,4), true, (475821/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 83, [13, 367, 61], ⟨areaIndex (2,4,9), true, (396423/500000)⟩⟩, ⟨.polynomial 38, [15, 36, 61], ⟨areaIndex (2,1,7), true, (65023/125000)⟩⟩, ⟨.polynomial 40, [10, 14, 12], ⟨areaIndex (3,4,9), true, (541049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [354, 23, 392, 397, 4, 2, 0], ⟨areaIndex (4,6,9), true, (148129/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [6, 361, 10, 390, 7, 4], ⟨areaIndex (2,4,7), true, (19/100)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [347, 362, 3, 0, 346, 23], ⟨areaIndex (2,7,9), false, (567683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,7, true⟩, [347, 2, 373, 19, 1, 0], ⟨areaIndex (2,6,7), false, (25883/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,6,7), false, (25883/250000)⟩, ⟨areaIndex (2,7,9), false, (567683/1000000)⟩, ⟨areaIndex (2,4,7), true, (19/100)⟩, ⟨areaIndex (4,6,9), true, (148129/250000)⟩, ⟨areaIndex (3,4,9), true, (541049/1000000)⟩, ⟨areaIndex (2,1,7), true, (65023/125000)⟩, ⟨areaIndex (2,4,9), true, (396423/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBHP hBPS hCFQ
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
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 42) (u := 0) (low := (108303/1000000)) (high := (25883/250000))
    hstate42 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpmmpm
