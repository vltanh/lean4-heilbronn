module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the HA/CR route rpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpp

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,5,8) false, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, base_holds p hc⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb2 := (Bracket.fact (2,7,4) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 0) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,5)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,3,5)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb3 := (Bracket.fact (3,6,5) false) :: tb2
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
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb5 := (Bracket.fact (4,6,1) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (6,8,5) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,4,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 4) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,0)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (5,6,0)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,4,0) false
    exact h
  let tb7 := (Bracket.fact (6,4,0) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb8 := (Bracket.fact (6,4,2) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb9 := (Bracket.fact (6,8,0) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb10 := (Bracket.fact (6,8,2) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb11 := (Bracket.fact (7,8,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb12 := (Bracket.fact (7,8,2) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 7) (W 8) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 7).le) (p.vertex_edge_nonneg 7 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,8,1)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (8,4,1)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (4,7,1) false
    exact h
  let tb13 := (Bracket.fact (4,7,1) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 7) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hQ 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,7,8)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,5,8) false
    exact h
  let tb14 := (Bracket.fact (7,5,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb15 := (Bracket.fact (6,9,3) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb16 := (Bracket.fact (6,9,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb17 := (Bracket.fact (6,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hQ 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,7,8)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,8) false
    exact h
  let tb18 := (Bracket.fact (7,9,8) false) :: tb17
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
  have hf19 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 5) (W 1) := ⟨Bracket.read_sound (b := (0,5,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,0,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 5) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 5) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.afh_small
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,0,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,7) false
    exact h
  let tb20 := (Bracket.fact (0,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,7,9⟩) ht20
      (by decide : Plucker.infer ⟨0,2,5,7,9⟩ tb20 = some (Bracket.fact (0,7,9) true))
  let tb21 := (Bracket.fact (0,7,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (279/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (347/500)⟩, ⟨areaIndex (0,1,7), true, (279/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (347/500)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 4 1 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 4 5 0 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 6 8 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 30, 16], ⟨areaIndex (0,4,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [7, 34, 30], ⟨areaIndex (4,1,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [5, 32, 12], ⟨areaIndex (0,6,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [42, 31, 41, 39, 11], ⟨areaIndex (0,2,8), true, (110897/1000000)⟩⟩, ⟨.polynomial 4, [37, 32, 36, 33, 10], ⟨areaIndex (0,7,8), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [42, 20, 39, 29, 6], ⟨areaIndex (0,4,8), true, (100291/1000000)⟩⟩, ⟨.polynomial 6, [40, 24, 0, 25, 13], ⟨areaIndex (4,1,8), true, (11149/100000)⟩⟩, ⟨.polynomial 7, [41, 30, 37, 32, 15], ⟨areaIndex (4,1,6), true, (157597/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,6), true, (157597/1000000)⟩, ⟨areaIndex (4,1,8), true, (11149/100000)⟩, ⟨areaIndex (0,4,8), true, (100291/1000000)⟩, ⟨areaIndex (0,7,8), true, (120173/1000000)⟩, ⟨areaIndex (0,2,8), true, (110897/1000000)⟩, ⟨areaIndex (0,6,8), false, (566989/1000000)⟩, ⟨areaIndex (4,1,7), false, (380989/1000000)⟩, ⟨areaIndex (0,4,6), false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 30, 36, 31, 16], ⟨areaIndex (1,6,8), true, (68553/500000)⟩⟩, ⟨.polynomial 9, [43, 21, 36, 28, 13], ⟨areaIndex (4,1,9), true, (23039/200000)⟩⟩, ⟨.polynomial 10, [13, 8, 39, 3, 44], ⟨areaIndex (1,7,8), false, (46069/125000)⟩⟩, ⟨.polynomial 11, [40, 20, 6, 22, 0], ⟨areaIndex (0,6,7), true, (50363/500000)⟩⟩, ⟨.polynomial 12, [8, 34, 40, 38, 14], ⟨areaIndex (0,3,8), true, (711/6250)⟩⟩, ⟨.polynomial 13, [0, 6, 41, 37, 13], ⟨areaIndex (0,4,8), true, (1399/12500)⟩⟩, ⟨.polynomial 14, [35, 0, 23, 51, 34, 47, 13], ⟨areaIndex (3,7,8), true, (52663/500000)⟩⟩, ⟨.polynomial 15, [26, 1, 24, 49, 6, 48, 14], ⟨areaIndex (1,7,8), true, (154679/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,7,8), true, (154679/1000000)⟩, ⟨areaIndex (3,7,8), true, (52663/500000)⟩, ⟨areaIndex (0,4,8), true, (1399/12500)⟩, ⟨areaIndex (0,3,8), true, (711/6250)⟩, ⟨areaIndex (0,6,7), true, (50363/500000)⟩, ⟨areaIndex (1,7,8), false, (46069/125000)⟩, ⟨areaIndex (4,1,9), true, (23039/200000)⟩, ⟨areaIndex (1,6,8), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 34, 0, 51, 11, 35, 19], ⟨areaIndex (4,5,7), true, (111481/1000000)⟩⟩, ⟨.polynomial 17, [51, 26, 10, 5, 3, 28, 20], ⟨areaIndex (4,6,7), true, (114451/1000000)⟩⟩, ⟨.polynomial 18, [52, 27, 47, 32, 51, 9, 15], ⟨areaIndex (4,1,7), true, (45521/250000)⟩⟩, ⟨.polynomial 19, [52, 50, 2], ⟨areaIndex (0,4,5), true, (297481/1000000)⟩⟩, ⟨.polynomial 20, [26, 50, 12], ⟨areaIndex (0,4,6), false, (62799/125000)⟩⟩, ⟨.polynomial 21, [27, 54, 2], ⟨areaIndex (0,1,7), false, (95581/200000)⟩⟩, ⟨.polynomial 22, [52, 10, 33], ⟨areaIndex (0,1,7), true, (143363/500000)⟩⟩, ⟨.polynomial 23, [53, 26, 14], ⟨areaIndex (0,6,8), false, (522883/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,6,8), false, (522883/1000000)⟩, ⟨areaIndex (0,1,7), true, (143363/500000)⟩, ⟨areaIndex (0,1,7), false, (95581/200000)⟩, ⟨areaIndex (0,4,6), false, (62799/125000)⟩, ⟨areaIndex (0,4,5), true, (297481/1000000)⟩, ⟨areaIndex (4,1,7), true, (45521/250000)⟩, ⟨areaIndex (4,6,7), true, (114451/1000000)⟩, ⟨areaIndex (4,5,7), true, (111481/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [12, 19, 33], ⟨areaIndex (0,6,8), true, (313899/1000000)⟩⟩, ⟨.polynomial 25, [46, 10, 34], ⟨areaIndex (3,6,8), true, (145663/500000)⟩⟩, ⟨.polynomial 26, [0, 2], ⟨areaIndex (0,3,8), true, (142421/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, false⟩, [33, 8, 4, 60, 13, 55], ⟨areaIndex (0,7,8), true, (128331/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, false⟩, [34, 9, 5, 61, 31, 21], ⟨areaIndex (1,7,8), false, (330809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 3,8, false⟩, [8, 11, 17, 62, 2, 53, 3], ⟨areaIndex (3,7,8), true, (140971/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [9, 12, 18, 63, 64, 22], ⟨areaIndex (4,1,7), true, (7491/40000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [9, 42, 19, 61, 65, 0], ⟨areaIndex (4,1,6), true, (34299/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,1,6), true, (34299/200000)⟩, ⟨areaIndex (4,1,7), true, (7491/40000)⟩, ⟨areaIndex (3,7,8), true, (140971/1000000)⟩, ⟨areaIndex (1,7,8), false, (330809/1000000)⟩, ⟨areaIndex (0,7,8), true, (128331/1000000)⟩, ⟨areaIndex (0,3,8), true, (142421/1000000)⟩, ⟨areaIndex (3,6,8), true, (145663/500000)⟩, ⟨areaIndex (0,6,8), true, (313899/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [10, 43, 20, 62, 60, 16], ⟨areaIndex (1,6,8), true, (5161/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,4, true⟩, [36, 0, 8, 63, 39, 19], ⟨areaIndex (0,4,6), false, (240507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [37, 1, 9, 64, 37], ⟨areaIndex (0,6,8), false, (494837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [38, 2, 10, 65, 15, 54, 53], ⟨areaIndex (4,5,6), true, (30113/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [1, 45, 8, 24, 16, 0, 54], ⟨areaIndex (4,5,7), true, (146359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [2, 46, 9, 25, 71, 5, 30], ⟨areaIndex (4,1,7), true, (236529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 47, 10, 26, 66, 5], ⟨areaIndex (1,7,8), true, (173261/1000000)⟩⟩, ⟨.polynomial 27, [72, 70, 2], ⟨areaIndex (0,4,5), true, (332359/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,5), true, (332359/1000000)⟩, ⟨areaIndex (1,7,8), true, (173261/1000000)⟩, ⟨areaIndex (4,1,7), true, (236529/1000000)⟩, ⟨areaIndex (4,5,7), true, (146359/1000000)⟩, ⟨areaIndex (4,5,6), true, (30113/200000)⟩, ⟨areaIndex (0,6,8), false, (494837/1000000)⟩, ⟨areaIndex (0,4,6), false, (240507/500000)⟩, ⟨areaIndex (1,6,8), true, (5161/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 1, [46, 73, 2], ⟨areaIndex (0,1,7), false, (21173/50000)⟩⟩, ⟨.polynomial 28, [62, 11, 50], ⟨areaIndex (3,6,8), true, (326971/1000000)⟩⟩, ⟨.polynomial 6, [76, 60, 28, 61, 49], ⟨areaIndex (4,1,8), true, (28393/250000)⟩⟩, ⟨.polynomial 29, [77, 54, 73, 5, 2], ⟨areaIndex (4,1,6), true, (102181/500000)⟩⟩, ⟨.polynomial 30, [74, 5, 72, 55, 3], ⟨areaIndex (1,6,8), true, (190467/1000000)⟩⟩, ⟨.polynomial 11, [22, 54, 17, 56, 16], ⟨areaIndex (0,6,7), true, (29171/250000)⟩⟩, ⟨.polynomial 13, [19, 3, 74, 70, 46], ⟨areaIndex (0,4,8), true, (116981/1000000)⟩⟩, ⟨.polynomial 15, [58, 0, 56, 81, 2, 80, 13], ⟨areaIndex (1,7,8), true, (193621/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,7,8), true, (193621/1000000)⟩, ⟨areaIndex (0,4,8), true, (116981/1000000)⟩, ⟨areaIndex (0,6,7), true, (29171/250000)⟩, ⟨areaIndex (1,6,8), true, (190467/1000000)⟩, ⟨areaIndex (4,1,6), true, (102181/500000)⟩, ⟨areaIndex (4,1,8), true, (28393/250000)⟩, ⟨areaIndex (3,6,8), true, (326971/1000000)⟩, ⟨areaIndex (0,1,7), false, (21173/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 17, [82, 57, 5, 2, 1, 59, 51], ⟨areaIndex (4,6,7), true, (117761/1000000)⟩⟩, ⟨.polynomial 20, [55, 79, 5], ⟨areaIndex (0,4,6), false, (455627/1000000)⟩⟩, ⟨.polynomial 22, [80, 4, 61], ⟨areaIndex (0,1,7), true, (75671/250000)⟩⟩, ⟨.polynomial 23, [81, 54, 6], ⟨areaIndex (0,6,8), false, (234761/500000)⟩⟩, ⟨.polynomial 24, [6, 24, 61], ⟨areaIndex (0,6,8), true, (67603/200000)⟩⟩, ⟨.polynomial 26, [11, 1], ⟨areaIndex (0,3,8), true, (88451/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, false⟩, [60, 16, 3, 87, 7, 82], ⟨areaIndex (0,7,8), true, (66369/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, false⟩, [61, 17, 4, 88, 58, 12], ⟨areaIndex (1,7,8), false, (311651/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,7,8), false, (311651/1000000)⟩, ⟨areaIndex (0,7,8), true, (66369/500000)⟩, ⟨areaIndex (0,3,8), true, (88451/500000)⟩, ⟨areaIndex (0,6,8), true, (67603/200000)⟩, ⟨areaIndex (0,6,8), false, (234761/500000)⟩, ⟨areaIndex (0,1,7), true, (75671/250000)⟩, ⟨areaIndex (0,4,6), false, (455627/1000000)⟩, ⟨areaIndex (4,6,7), true, (117761/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 3,8, false⟩, [6, 7, 10, 89, 2, 80, 14], ⟨areaIndex (3,7,8), true, (81221/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [16, 68, 11, 87, 17, 76, 20], ⟨areaIndex (4,5,6), true, (174393/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [17, 69, 12, 88, 86, 10], ⟨areaIndex (1,6,8), true, (97469/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,4, true⟩, [62, 0, 6, 89, 65, 12], ⟨areaIndex (0,4,6), false, (225301/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [63, 1, 7, 90, 63], ⟨areaIndex (0,6,8), false, (465051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 70, 6, 15, 21, 3, 79], ⟨areaIndex (4,5,7), true, (82049/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [1, 71, 7, 16, 96, 18, 19], ⟨areaIndex (4,1,7), true, (127779/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 72, 8, 17, 91, 4], ⟨areaIndex (1,7,8), true, (7777/40000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,7,8), true, (7777/40000)⟩, ⟨areaIndex (4,1,7), true, (127779/500000)⟩, ⟨areaIndex (4,5,7), true, (82049/500000)⟩, ⟨areaIndex (0,6,8), false, (465051/1000000)⟩, ⟨areaIndex (0,4,6), false, (225301/500000)⟩, ⟨areaIndex (1,6,8), true, (97469/500000)⟩, ⟨areaIndex (4,5,6), true, (174393/1000000)⟩, ⟨areaIndex (3,7,8), true, (81221/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 27, [97, 95, 2], ⟨areaIndex (0,4,5), true, (175049/500000)⟩⟩, ⟨.polynomial 1, [71, 98, 2], ⟨areaIndex (0,1,7), false, (404431/1000000)⟩⟩, ⟨.polynomial 28, [87, 9, 75], ⟨areaIndex (3,6,8), true, (174221/500000)⟩⟩, ⟨.polynomial 6, [101, 85, 20, 86, 74], ⟨areaIndex (4,1,8), true, (57239/500000)⟩⟩, ⟨.polynomial 31, [3, 58, 102, 85, 73], ⟨areaIndex (4,5,1), true, (62473/500000)⟩⟩, ⟨.polynomial 29, [103, 80, 99, 6, 3], ⟨areaIndex (4,1,6), true, (218353/1000000)⟩⟩, ⟨.polynomial 30, [100, 6, 98, 81, 4], ⟨areaIndex (1,6,8), true, (40859/200000)⟩⟩, ⟨.polynomial 11, [20, 80, 16, 82, 15], ⟨areaIndex (0,6,7), true, (64967/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,6,7), true, (64967/500000)⟩, ⟨areaIndex (1,6,8), true, (40859/200000)⟩, ⟨areaIndex (4,1,6), true, (218353/1000000)⟩, ⟨areaIndex (4,5,1), true, (62473/500000)⟩, ⟨areaIndex (4,1,8), true, (57239/500000)⟩, ⟨areaIndex (3,6,8), true, (174221/500000)⟩, ⟨areaIndex (0,1,7), false, (404431/1000000)⟩, ⟨areaIndex (0,4,5), true, (175049/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [18, 4, 100, 96, 72], ⟨areaIndex (0,4,8), true, (15361/125000)⟩⟩, ⟨.polynomial 15, [84, 0, 82, 107, 2, 106, 13], ⟨areaIndex (1,7,8), true, (105381/500000)⟩⟩, ⟨.polynomial 17, [108, 83, 6, 2, 1, 85, 77], ⟨areaIndex (4,6,7), true, (60323/500000)⟩⟩, ⟨.polynomial 20, [81, 105, 5], ⟨areaIndex (0,4,6), false, (110409/250000)⟩⟩, ⟨.polynomial 32, [109, 4, 1], ⟨areaIndex (0,4,6), true, (17179/50000)⟩⟩, ⟨.polynomial 22, [107, 5, 88], ⟨areaIndex (0,1,7), true, (157967/500000)⟩⟩, ⟨.polynomial 23, [108, 81, 7], ⟨areaIndex (0,6,8), false, (227847/500000)⟩⟩, ⟨.polynomial 24, [7, 24, 88], ⟨areaIndex (0,6,8), true, (44459/125000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,6,8), true, (44459/125000)⟩, ⟨areaIndex (0,6,8), false, (227847/500000)⟩, ⟨areaIndex (0,1,7), true, (157967/500000)⟩, ⟨areaIndex (0,4,6), true, (17179/50000)⟩, ⟨areaIndex (0,4,6), false, (110409/250000)⟩, ⟨areaIndex (4,6,7), true, (60323/500000)⟩, ⟨areaIndex (1,7,8), true, (105381/500000)⟩, ⟨areaIndex (0,4,8), true, (15361/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [13, 1], ⟨areaIndex (0,3,8), true, (48307/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [87, 11, 111, 4, 87], ⟨areaIndex (4,1,6), false, (316409/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, false⟩, [88, 19, 4, 115, 9, 110], ⟨areaIndex (0,7,8), true, (5491/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,1, true⟩, [89, 20, 5, 116, 89], ⟨areaIndex (4,1,7), false, (68811/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, false⟩, [90, 21, 6, 117, 87, 16], ⟨areaIndex (1,7,8), false, (296023/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 3,8, false⟩, [9, 10, 13, 118, 4, 109, 18], ⟨areaIndex (3,7,8), true, (174171/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [20, 97, 14, 116, 21, 17, 24], ⟨areaIndex (4,5,6), true, (185723/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [21, 98, 15, 117, 115, 13], ⟨areaIndex (1,6,8), true, (52013/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,6,8), true, (52013/250000)⟩, ⟨areaIndex (4,5,6), true, (185723/1000000)⟩, ⟨areaIndex (3,7,8), true, (174171/1000000)⟩, ⟨areaIndex (1,7,8), false, (296023/1000000)⟩, ⟨areaIndex (4,1,7), false, (68811/200000)⟩, ⟨areaIndex (0,7,8), true, (5491/40000)⟩, ⟨areaIndex (4,1,6), false, (316409/1000000)⟩, ⟨areaIndex (0,3,8), true, (48307/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,4, true⟩, [91, 0, 8, 118, 94, 15], ⟨areaIndex (0,4,6), false, (436759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [92, 1, 9, 119, 92], ⟨areaIndex (0,6,8), false, (451937/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [0, 99, 7, 18, 124, 20, 22], ⟨areaIndex (4,1,7), true, (66321/250000)⟩⟩, ⟨.polynomial 1, [97, 124, 0], ⟨areaIndex (0,1,7), false, (78941/200000)⟩⟩, ⟨.polynomial 28, [113, 6, 101], ⟨areaIndex (3,6,8), true, (360171/1000000)⟩⟩, ⟨.polynomial 6, [127, 111, 20, 24, 100], ⟨areaIndex (4,1,8), true, (115791/1000000)⟩⟩, ⟨.polynomial 30, [124, 20, 122, 105, 2], ⟨areaIndex (1,6,8), true, (213179/1000000)⟩⟩, ⟨.polynomial 33, [128, 21, 17, 108, 11], ⟨areaIndex (0,7,8), true, (4449/31250)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,7,8), true, (4449/31250)⟩, ⟨areaIndex (1,6,8), true, (213179/1000000)⟩, ⟨areaIndex (4,1,8), true, (115791/1000000)⟩, ⟨areaIndex (3,6,8), true, (360171/1000000)⟩, ⟨areaIndex (0,1,7), false, (78941/200000)⟩, ⟨areaIndex (4,1,7), true, (66321/250000)⟩, ⟨areaIndex (0,6,8), false, (451937/1000000)⟩, ⟨areaIndex (0,4,6), false, (436759/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [18, 105, 0, 107, 11], ⟨areaIndex (0,6,7), true, (71991/500000)⟩⟩, ⟨.polynomial 13, [16, 3, 125, 121, 97], ⟨areaIndex (0,4,8), true, (25193/200000)⟩⟩, ⟨.polynomial 15, [109, 0, 107, 132, 3, 131, 9], ⟨areaIndex (1,7,8), true, (219989/1000000)⟩⟩, ⟨.polynomial 22, [129, 2, 110], ⟨areaIndex (0,1,7), true, (164991/500000)⟩⟩, ⟨.polynomial 23, [130, 103, 5], ⟨areaIndex (0,6,8), false, (44681/100000)⟩⟩, ⟨.polynomial 34, [104, 5, 2], ⟨areaIndex (0,1,7), false, (48829/125000)⟩⟩, ⟨.polynomial 24, [5, 6, 111], ⟨areaIndex (0,6,8), true, (7587/20000)⟩⟩, ⟨.polynomial 26, [10, 2], ⟨areaIndex (0,3,8), true, (202861/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,8), true, (202861/1000000)⟩, ⟨areaIndex (0,6,8), true, (7587/20000)⟩, ⟨areaIndex (0,1,7), false, (48829/125000)⟩, ⟨areaIndex (0,6,8), false, (44681/100000)⟩, ⟨areaIndex (0,1,7), true, (164991/500000)⟩, ⟨areaIndex (1,7,8), true, (219989/1000000)⟩, ⟨areaIndex (0,4,8), true, (25193/200000)⟩, ⟨areaIndex (0,6,7), true, (71991/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [17, 22], ⟨areaIndex (4,5,1), true, (128279/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,1, true⟩, [111, 14, 5, 138, 111], ⟨areaIndex (4,1,7), false, (330007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, false⟩, [112, 15, 6, 139, 109, 12], ⟨areaIndex (1,7,8), false, (279263/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [5, 118, 10, 137, 141, 16], ⟨areaIndex (4,1,6), true, (114191/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [6, 119, 11, 138, 136, 9], ⟨areaIndex (1,6,8), true, (108799/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,4, true⟩, [112, 0, 6, 139, 115, 11], ⟨areaIndex (0,4,6), false, (426833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [113, 1, 7, 140, 113], ⟨areaIndex (0,6,8), false, (442391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [0, 120, 15, 14, 145, 3, 17], ⟨areaIndex (4,1,7), true, (34197/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,1,7), true, (34197/125000)⟩, ⟨areaIndex (0,6,8), false, (442391/1000000)⟩, ⟨areaIndex (0,4,6), false, (426833/1000000)⟩, ⟨areaIndex (1,6,8), true, (108799/500000)⟩, ⟨areaIndex (4,1,6), true, (114191/500000)⟩, ⟨areaIndex (1,7,8), false, (279263/1000000)⟩, ⟨areaIndex (4,1,7), false, (330007/1000000)⟩, ⟨areaIndex (4,5,1), true, (128279/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [145, 12, 0], ⟨areaIndex (0,4,1), true, (348279/500000)⟩⟩, ⟨.polynomial 1, [119, 146, 1], ⟨areaIndex (0,1,7), false, (386413/1000000)⟩⟩, ⟨.polynomial 6, [1, 132, 16, 9, 121], ⟨areaIndex (4,1,8), true, (58651/500000)⟩⟩, ⟨.polynomial 30, [145, 16, 143, 126, 1], ⟨areaIndex (1,6,8), true, (109987/500000)⟩⟩, ⟨.polynomial 33, [149, 17, 16, 129, 10], ⟨areaIndex (0,7,8), true, (38747/250000)⟩⟩, ⟨.polynomial 11, [17, 126, 0, 128, 10], ⟨areaIndex (0,6,7), true, (5047/31250)⟩⟩, ⟨.polynomial 13, [14, 3, 146, 142, 118], ⟨areaIndex (0,4,8), true, (64013/500000)⟩⟩, ⟨.polynomial 15, [130, 0, 128, 6, 3, 152, 9], ⟨areaIndex (1,7,8), true, (28449/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,7,8), true, (28449/125000)⟩, ⟨areaIndex (0,4,8), true, (64013/500000)⟩, ⟨areaIndex (0,6,7), true, (5047/31250)⟩, ⟨areaIndex (0,7,8), true, (38747/250000)⟩, ⟨areaIndex (1,6,8), true, (109987/500000)⟩, ⟨areaIndex (4,1,8), true, (58651/500000)⟩, ⟨areaIndex (0,1,7), false, (386413/1000000)⟩, ⟨areaIndex (0,4,1), true, (348279/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [150, 2, 131], ⟨areaIndex (0,1,7), true, (21719/62500)⟩⟩, ⟨.polynomial 34, [124, 4, 1], ⟨areaIndex (0,1,7), false, (370409/1000000)⟩⟩, ⟨.polynomial 34, [1, 125, 5], ⟨areaIndex (1,7,8), false, (250497/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 7,8, true⟩, [1, 134, 5, 153, 6, 0], ⟨areaIndex (6,7,8), false, (42899/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (6,7,8), false, (42899/500000)⟩, ⟨areaIndex (1,7,8), false, (250497/1000000)⟩, ⟨areaIndex (0,1,7), false, (370409/1000000)⟩, ⟨areaIndex (0,1,7), true, (21719/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : False := by
  have hs := signs_hold p hc hAFP hAEQ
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
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 133) (u := 0) (low := (93/1000)) (high := (42899/500000))
    hstate15 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpp
