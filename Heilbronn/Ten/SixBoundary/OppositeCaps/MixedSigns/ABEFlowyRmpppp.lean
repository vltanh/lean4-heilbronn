module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/EF route rmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpppp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open MixedSigns.AB_EF (base)

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (5,6,8) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (1,6,8) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (7,0,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,0,4) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb5 := (Bracket.fact (7,2,1) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,4,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb6 := (Bracket.fact (4,6,1) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,8,5) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb8 := (Bracket.fact (4,6,0) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb9 := (Bracket.fact (6,8,2) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb10 := (Bracket.fact (7,8,0) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb11 := (Bracket.fact (7,8,2) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb12 := (Bracket.fact (7,8,1) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,5,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,5,2) false
    exact h
  let tb13 := (Bracket.fact (6,5,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb14 := (Bracket.fact (6,5,3) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,9,0) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,9,0) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb17 := (Bracket.fact (6,9,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb20 := (Bracket.fact (6,9,4) false) :: tb19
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

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (279/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (3,5,1,6,2) true (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,2,3,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 6 0 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 5 6 4 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 0 3 5 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.supportPent (7,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def terms : SignedPoly := earSupportTerms (3,0,1,7,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨4,1,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,3,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,5,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C140

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 5 1 6 2 true (651/1000) (38/125) (38/125) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,5,1) true (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,6) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C79.terms (by
      have h := p.upper_area.1
      norm_num [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C80.terms (by
      have h := p.upper_area.2
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (7,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 0 1 7 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,7) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel true (by decide) (by decide +kernel),
    equation_clause hs C117.rel true (by decide) (by decide +kernel),
    equation_clause hs C118.rel true (by decide) (by decide +kernel),
    equation_clause hs C119.rel true (by decide) (by decide +kernel),
    equation_clause hs C120.rel false (by decide) (by decide +kernel),
    equation_clause hs C121.rel false (by decide) (by decide +kernel),
    equation_clause hs C122.rel false (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel false (by decide) (by decide +kernel),
    equation_clause hs C126.rel true (by decide) (by decide +kernel),
    equation_clause hs C127.rel false (by decide) (by decide +kernel),
    equation_clause hs C128.rel false (by decide) (by decide +kernel),
    equation_clause hs C129.rel true (by decide) (by decide +kernel),
    equation_clause hs C130.rel false (by decide) (by decide +kernel),
    equation_clause hs C131.rel false (by decide) (by decide +kernel),
    equation_clause hs C132.rel false (by decide) (by decide +kernel),
    equation_clause hs C133.rel false (by decide) (by decide +kernel),
    equation_clause hs C134.rel true (by decide) (by decide +kernel),
    equation_clause hs C135.rel true (by decide) (by decide +kernel),
    equation_clause hs C136.rel true (by decide) (by decide +kernel),
    equation_clause hs C137.rel false (by decide) (by decide +kernel),
    equation_clause hs C138.rel true (by decide) (by decide +kernel),
    equation_clause hs C139.rel false (by decide) (by decide +kernel),
    equation_clause hs C140.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 54, 43], ⟨areaIndex (3,6,8), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [62, 50, 60, 56, 11], ⟨areaIndex (0,2,5), true, (153241/500000)⟩⟩, ⟨.polynomial 1, [63, 51, 61, 57, 17], ⟨areaIndex (0,3,1), true, (9161/31250)⟩⟩, ⟨.polynomial 2, [58, 48, 0, 50, 11], ⟨areaIndex (0,5,1), true, (109379/1000000)⟩⟩, ⟨.polynomial 3, [59, 47, 58, 52, 13], ⟨areaIndex (0,5,6), true, (157213/1000000)⟩⟩, ⟨.polynomial 4, [66, 43, 64, 47, 20], ⟨areaIndex (2,3,1), true, (9167/62500)⟩⟩, ⟨.polynomial 5, [66, 41, 64, 46, 20], ⟨areaIndex (2,4,6), true, (75469/500000)⟩⟩, ⟨.polynomial 6, [66, 43, 64, 45, 22], ⟨areaIndex (2,1,8), true, (26799/125000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,1,8), true, (26799/125000)⟩, ⟨areaIndex (2,4,6), true, (75469/500000)⟩, ⟨areaIndex (2,3,1), true, (9167/62500)⟩, ⟨areaIndex (0,5,6), true, (157213/1000000)⟩, ⟨areaIndex (0,5,1), true, (109379/1000000)⟩, ⟨areaIndex (0,3,1), true, (9161/31250)⟩, ⟨areaIndex (0,2,5), true, (153241/500000)⟩, ⟨areaIndex (3,6,8), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [63, 39, 61, 42, 20], ⟨areaIndex (3,5,8), true, (117951/1000000)⟩⟩, ⟨.polynomial 8, [42, 33, 40, 35, 12], ⟨areaIndex (4,1,8), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [8, 38, 65, 47, 15], ⟨areaIndex (0,5,7), true, (123567/1000000)⟩⟩, ⟨.polynomial 10, [7, 40, 6, 41, 22], ⟨areaIndex (5,1,6), true, (55471/500000)⟩⟩, ⟨.polynomial 11, [50, 66, 0, 73, 47, 67, 22], ⟨areaIndex (2,5,6), true, (18603/125000)⟩⟩, ⟨.polynomial 12, [0, 66, 31, 74, 49, 67, 24], ⟨areaIndex (2,6,8), true, (106579/1000000)⟩⟩, ⟨.polynomial 13, [54, 9, 49, 66, 7, 10, 29], ⟨areaIndex (4,1,6), true, (19779/125000)⟩⟩, ⟨.polynomial 14, [48, 4, 38, 70, 47, 11, 22], ⟨areaIndex (3,1,7), true, (184287/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,1,7), true, (184287/1000000)⟩, ⟨areaIndex (4,1,6), true, (19779/125000)⟩, ⟨areaIndex (2,6,8), true, (106579/1000000)⟩, ⟨areaIndex (2,5,6), true, (18603/125000)⟩, ⟨areaIndex (5,1,6), true, (55471/500000)⟩, ⟨areaIndex (0,5,7), true, (123567/1000000)⟩, ⟨areaIndex (4,1,8), true, (22731/200000)⟩, ⟨areaIndex (3,5,8), true, (117951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [72, 51, 67, 10, 70, 56, 30], ⟨areaIndex (3,4,6), true, (182411/1000000)⟩⟩, ⟨.polynomial 16, [71, 9, 60, 11, 70, 52, 31], ⟨areaIndex (3,6,8), true, (2146/15625)⟩⟩, ⟨.polynomial 17, [73, 53, 48, 76, 14, 59, 28], ⟨areaIndex (2,5,6), true, (17301/100000)⟩⟩, ⟨.polynomial 18, [54, 74, 65, 61, 77, 49, 33], ⟨areaIndex (3,5,6), true, (18741/62500)⟩⟩, ⟨.polynomial 19, [62, 43, 48, 60, 57, 53, 20], ⟨areaIndex (2,3,7), true, (18223/100000)⟩⟩, ⟨.polynomial 20, [58, 11, 38, 61, 57, 44, 21], ⟨areaIndex (2,7,8), true, (132019/1000000)⟩⟩, ⟨.polynomial 21, [2, 45, 41, 55, 50, 7, 22], ⟨areaIndex (3,6,7), true, (142591/1000000)⟩⟩, ⟨.polynomial 22, [78, 46, 19, 55, 20, 48, 25], ⟨areaIndex (0,4,7), true, (58173/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,7), true, (58173/500000)⟩, ⟨areaIndex (3,6,7), true, (142591/1000000)⟩, ⟨areaIndex (2,7,8), true, (132019/1000000)⟩, ⟨areaIndex (2,3,7), true, (18223/100000)⟩, ⟨areaIndex (3,5,6), true, (18741/62500)⟩, ⟨areaIndex (2,5,6), true, (17301/100000)⟩, ⟨areaIndex (3,6,8), true, (2146/15625)⟩, ⟨areaIndex (3,4,6), true, (182411/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [79, 46, 15, 0, 77, 49, 30], ⟨areaIndex (3,4,7), true, (7431/62500)⟩⟩, ⟨.polynomial 24, [79, 45, 7, 21, 68, 55, 34], ⟨areaIndex (5,1,6), true, (27951/200000)⟩⟩, ⟨.polynomial 25, [87, 0, 68, 72, 81, 61, 41], ⟨areaIndex (3,1,6), true, (7499/50000)⟩⟩, ⟨.polynomial 26, [65, 70, 23, 13, 86, 45, 42], ⟨areaIndex (1,6,8), true, (163567/1000000)⟩⟩, ⟨.polynomial 27, [83, 44, 24, 55, 25, 45, 30], ⟨areaIndex (0,7,8), true, (58173/500000)⟩⟩, ⟨.polynomial 28, [87, 80, 22], ⟨areaIndex (0,2,4), true, (168469/500000)⟩⟩, ⟨.polynomial 29, [88, 73, 16], ⟨areaIndex (0,2,8), true, (292579/1000000)⟩⟩, ⟨.polynomial 30, [85, 82, 14], ⟨areaIndex (0,3,4), true, (368411/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4), true, (368411/1000000)⟩, ⟨areaIndex (0,2,8), true, (292579/1000000)⟩, ⟨areaIndex (0,2,4), true, (168469/500000)⟩, ⟨areaIndex (0,7,8), true, (58173/500000)⟩, ⟨areaIndex (1,6,8), true, (163567/1000000)⟩, ⟨areaIndex (3,1,6), true, (7499/50000)⟩, ⟨areaIndex (5,1,6), true, (27951/200000)⟩, ⟨areaIndex (3,4,7), true, (7431/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [86, 78, 5], ⟨areaIndex (0,3,1), true, (16799/50000)⟩⟩, ⟨.polynomial 32, [87, 77, 10], ⟨areaIndex (0,3,7), true, (328591/1000000)⟩⟩, ⟨.polynomial 33, [88, 77, 16], ⟨areaIndex (0,3,8), true, (20209/62500)⟩⟩, ⟨.polynomial 34, [11, 24, 60], ⟨areaIndex (0,4,5), true, (332913/1000000)⟩⟩, ⟨.polynomial 35, [25, 7, 53], ⟨areaIndex (0,5,8), true, (332913/1000000)⟩⟩, ⟨.polynomial 36, [16, 74, 65], ⟨areaIndex (2,3,5), true, (36823/100000)⟩⟩, ⟨.polynomial 37, [75, 16, 55], ⟨areaIndex (2,5,8), true, (318019/1000000)⟩⟩, ⟨.polynomial 38, [1, 43], ⟨areaIndex (2,3,4), true, (119863/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,4), true, (119863/1000000)⟩, ⟨areaIndex (2,5,8), true, (318019/1000000)⟩, ⟨areaIndex (2,3,5), true, (36823/100000)⟩, ⟨areaIndex (0,5,8), true, (332913/1000000)⟩, ⟨areaIndex (0,4,5), true, (332913/1000000)⟩, ⟨areaIndex (0,3,8), true, (20209/62500)⟩, ⟨areaIndex (0,3,7), true, (328591/1000000)⟩, ⟨areaIndex (0,3,1), true, (16799/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [99], ⟨areaIndex (0,5,1), true, (279/1000)⟩⟩, ⟨.polynomial 40, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 41, [], ⟨areaIndex (2,3,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [58, 24, 38, 101, 102, 2], ⟨areaIndex (0,1,6), true, (101173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [59, 25, 39, 102, 13, 5], ⟨areaIndex (2,6,8), true, (1816/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [59, 80, 1, 103, 15, 85], ⟨areaIndex (2,4,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [60, 81, 2, 104, 14, 6, 79], ⟨areaIndex (3,4,6), true, (238547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [61, 82, 3, 105, 102, 9, 77], ⟨areaIndex (3,5,6), true, (45019/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,6), true, (45019/100000)⟩, ⟨areaIndex (3,4,6), true, (238547/1000000)⟩, ⟨areaIndex (2,4,6), true, (163371/1000000)⟩, ⟨areaIndex (2,6,8), true, (1816/15625)⟩, ⟨areaIndex (0,1,6), true, (101173/1000000)⟩, ⟨areaIndex (2,3,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [62, 83, 4, 106, 14, 27, 32], ⟨areaIndex (3,6,7), true, (214077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [63, 84, 5, 107, 99, 88, 39], ⟨areaIndex (4,6,8), true, (12179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [64, 85, 6, 108, 39, 87, 71], ⟨areaIndex (5,6,7), true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [65, 86, 7, 109, 14, 12, 71], ⟨areaIndex (5,6,8), true, (299677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [65, 7, 95, 110, 10, 9], ⟨areaIndex (2,3,6), false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [64, 5, 48, 107, 65, 17], ⟨areaIndex (0,4,6), false, (35481/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [65, 6, 49, 108, 65], ⟨areaIndex (0,5,6), false, (66661/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [66, 7, 50, 109, 20, 46], ⟨areaIndex (3,6,8), true, (5581/31250)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,6,8), true, (5581/31250)⟩, ⟨areaIndex (0,5,6), false, (66661/200000)⟩, ⟨areaIndex (0,4,6), false, (35481/125000)⟩, ⟨areaIndex (2,3,6), false, (3262/15625)⟩, ⟨areaIndex (5,6,8), true, (299677/1000000)⟩, ⟨areaIndex (5,6,7), true, (99559/1000000)⟩, ⟨areaIndex (4,6,8), true, (12179/125000)⟩, ⟨areaIndex (3,6,7), true, (214077/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [67, 8, 51, 110, 63, 59], ⟨areaIndex (4,5,6), false, (298133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [66, 1, 100, 111, 112, 20], ⟨areaIndex (0,5,6), true, (41481/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [67, 2, 101, 112, 73, 20, 19], ⟨areaIndex (2,5,6), false, (71229/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 3, 102, 113, 70, 50], ⟨areaIndex (3,5,6), false, (143549/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 4, 103, 114, 19, 90, 80], ⟨areaIndex (5,1,6), true, (9453/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [68, 86, 50, 37, 30, 100, 22], ⟨areaIndex (2,7,8), true, (157841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [69, 87, 51, 38, 27, 93, 53], ⟨areaIndex (3,7,8), true, (128253/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [68, 91, 100, 42, 122, 30, 22], ⟨areaIndex (0,1,7), true, (286037/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,7), true, (286037/1000000)⟩, ⟨areaIndex (3,7,8), true, (128253/1000000)⟩, ⟨areaIndex (2,7,8), true, (157841/1000000)⟩, ⟨areaIndex (5,1,6), true, (9453/31250)⟩, ⟨areaIndex (3,5,6), false, (143549/250000)⟩, ⟨areaIndex (2,5,6), false, (71229/200000)⟩, ⟨areaIndex (0,5,6), true, (41481/250000)⟩, ⟨areaIndex (4,5,6), false, (298133/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 85, 48, 92, 95, 88, 54], ⟨areaIndex (4,7,8), true, (95191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 14, 16, 93, 120, 7], ⟨areaIndex (0,5,7), true, (29441/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 15, 17, 94, 31, 72, 109], ⟨areaIndex (0,7,8), false, (63929/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [7, 16, 18, 95, 69, 40], ⟨areaIndex (3,1,7), false, (558267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 17, 19, 96, 98, 7], ⟨areaIndex (5,1,7), true, (122583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 0, 92, 94, 120, 11, 25], ⟨areaIndex (0,6,7), true, (106103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [70, 1, 93, 95, 24, 51, 105], ⟨areaIndex (2,6,7), true, (60457/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [71, 2, 94, 96, 24, 23, 44], ⟨areaIndex (3,6,7), true, (54337/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,6,7), true, (54337/250000)⟩, ⟨areaIndex (2,6,7), true, (60457/500000)⟩, ⟨areaIndex (0,6,7), true, (106103/1000000)⟩, ⟨areaIndex (5,1,7), true, (122583/1000000)⟩, ⟨areaIndex (3,1,7), false, (558267/1000000)⟩, ⟨areaIndex (0,7,8), false, (63929/125000)⟩, ⟨areaIndex (0,5,7), true, (29441/200000)⟩, ⟨areaIndex (4,7,8), true, (95191/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [72, 3, 95, 97, 22, 20, 44], ⟨areaIndex (6,7,8), true, (28159/200000)⟩⟩, ⟨.polynomial 42, [128, 82], ⟨areaIndex (0,5,8), true, (24029/62500)⟩⟩, ⟨.polynomial 43, [14, 21], ⟨areaIndex (2,3,5), false, (330647/500000)⟩⟩, ⟨.polynomial 44, [5, 24], ⟨areaIndex (0,3,5), true, (11133/15625)⟩⟩, ⟨.polynomial 45, [134, 127, 30], ⟨areaIndex (0,2,4), true, (349371/1000000)⟩⟩, ⟨.polynomial 46, [135, 19, 58], ⟨areaIndex (0,2,5), true, (215967/500000)⟩⟩, ⟨.polynomial 47, [136, 8, 7], ⟨areaIndex (0,2,7), true, (320017/1000000)⟩⟩, ⟨.polynomial 48, [133, 130, 32], ⟨areaIndex (0,3,4), true, (424547/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,4), true, (424547/1000000)⟩, ⟨areaIndex (0,2,7), true, (320017/1000000)⟩, ⟨areaIndex (0,2,5), true, (215967/500000)⟩, ⟨areaIndex (0,2,4), true, (349371/1000000)⟩, ⟨areaIndex (0,3,5), true, (11133/15625)⟩, ⟨areaIndex (2,3,5), false, (330647/500000)⟩, ⟨areaIndex (0,5,8), true, (24029/62500)⟩, ⟨areaIndex (6,7,8), true, (28159/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [134, 10, 8], ⟨areaIndex (0,3,7), true, (416451/1000000)⟩⟩, ⟨.polynomial 0, [135, 124, 25], ⟨areaIndex (0,3,8), true, (22787/62500)⟩⟩, ⟨.polynomial 50, [58, 16, 107], ⟨areaIndex (0,4,5), true, (356551/1000000)⟩⟩, ⟨.polynomial 51, [120, 21, 100], ⟨areaIndex (2,5,8), true, (343841/1000000)⟩⟩, ⟨.polynomial 52, [109, 107, 15], ⟨areaIndex (4,5,1), true, (308583/1000000)⟩⟩, ⟨.polynomial 53, [16, 102, 101], ⟨areaIndex (5,1,8), true, (308583/1000000)⟩⟩, ⟨.polynomial 54, [35, 103, 13], ⟨areaIndex (5,6,8), true, (166677/500000)⟩⟩, ⟨.polynomial 3, [11, 130, 141, 13, 96], ⟨areaIndex (0,5,6), true, (44311/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,6), true, (44311/250000)⟩, ⟨areaIndex (5,6,8), true, (166677/500000)⟩, ⟨areaIndex (5,1,8), true, (308583/1000000)⟩, ⟨areaIndex (4,5,1), true, (308583/1000000)⟩, ⟨areaIndex (2,5,8), true, (343841/1000000)⟩, ⟨areaIndex (0,4,5), true, (356551/1000000)⟩, ⟨areaIndex (0,3,8), true, (22787/62500)⟩, ⟨areaIndex (0,3,7), true, (416451/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [11, 123, 146, 128, 102], ⟨areaIndex (2,4,6), true, (166039/1000000)⟩⟩, ⟨.polynomial 7, [13, 120, 7, 123, 101], ⟨areaIndex (3,5,8), true, (132597/1000000)⟩⟩, ⟨.polynomial 55, [10, 114, 7, 121, 93], ⟨areaIndex (0,4,8), true, (63103/500000)⟩⟩, ⟨.polynomial 8, [124, 115, 122, 6, 94], ⟨areaIndex (4,1,8), true, (23687/200000)⟩⟩, ⟨.polynomial 56, [14, 122, 51, 54, 103], ⟨areaIndex (2,5,1), true, (81591/250000)⟩⟩, ⟨.polynomial 9, [15, 121, 17, 130, 18], ⟨areaIndex (0,5,7), true, (160947/1000000)⟩⟩, ⟨.polynomial 57, [18, 118, 11, 4, 100], ⟨areaIndex (3,4,5), true, (6477/50000)⟩⟩, ⟨.polynomial 58, [153, 34, 7, 130, 36], ⟨areaIndex (0,1,6), true, (62637/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,1,6), true, (62637/500000)⟩, ⟨areaIndex (3,4,5), true, (6477/50000)⟩, ⟨areaIndex (0,5,7), true, (160947/1000000)⟩, ⟨areaIndex (2,5,1), true, (81591/250000)⟩, ⟨areaIndex (4,1,8), true, (23687/200000)⟩, ⟨areaIndex (0,4,8), true, (63103/500000)⟩, ⟨areaIndex (3,5,8), true, (132597/1000000)⟩, ⟨areaIndex (2,4,6), true, (166039/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [150, 9, 139, 48, 95], ⟨areaIndex (0,5,6), true, (37409/200000)⟩⟩, ⟨.polynomial 59, [151, 10, 140, 49, 42], ⟨areaIndex (3,6,8), true, (218627/1000000)⟩⟩, ⟨.polynomial 60, [17, 121, 34, 73, 30], ⟨areaIndex (0,4,7), true, (130293/1000000)⟩⟩, ⟨.polynomial 11, [6, 153, 38, 160, 134, 23, 109], ⟨areaIndex (2,5,6), true, (94507/500000)⟩⟩, ⟨.polynomial 12, [0, 18, 13, 161, 16, 154, 111], ⟨areaIndex (2,6,8), true, (37619/250000)⟩⟩, ⟨.polynomial 14, [134, 7, 124, 25, 76, 60, 108], ⟨areaIndex (3,1,7), true, (243107/1000000)⟩⟩, ⟨.polynomial 61, [7, 145, 126, 156, 133, 5, 48], ⟨areaIndex (3,5,8), true, (33549/250000)⟩⟩, ⟨.polynomial 62, [127, 22, 0, 4, 134, 9, 36], ⟨areaIndex (3,4,5), true, (139183/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,5), true, (139183/1000000)⟩, ⟨areaIndex (3,5,8), true, (33549/250000)⟩, ⟨areaIndex (3,1,7), true, (243107/1000000)⟩, ⟨areaIndex (2,6,8), true, (37619/250000)⟩, ⟨areaIndex (2,5,6), true, (94507/500000)⟩, ⟨areaIndex (0,4,7), true, (130293/1000000)⟩, ⟨areaIndex (3,6,8), true, (218627/1000000)⟩, ⟨areaIndex (0,5,6), true, (37409/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [28, 139, 134, 162, 63, 145, 45], ⟨areaIndex (0,3,1), true, (369741/1000000)⟩⟩, ⟨.polynomial 17, [29, 140, 135, 163, 64, 146, 115], ⟨areaIndex (2,5,6), true, (1247/6250)⟩⟩, ⟨.polynomial 63, [23, 141, 21, 164, 65, 17, 47], ⟨areaIndex (0,4,1), true, (303759/1000000)⟩⟩, ⟨.polynomial 64, [66, 6, 21, 165, 33, 142, 48], ⟨areaIndex (0,1,8), true, (37357/125000)⟩⟩, ⟨.polynomial 65, [31, 136, 9, 70, 29, 4, 119], ⟨areaIndex (2,4,7), true, (1141/8000)⟩⟩, ⟨.polynomial 66, [2, 137, 132, 33, 45, 5, 111], ⟨areaIndex (0,4,7), true, (38313/250000)⟩⟩, ⟨.polynomial 19, [72, 133, 138, 150, 147, 143, 110], ⟨areaIndex (2,3,7), true, (24581/125000)⟩⟩, ⟨.polynomial 23, [35, 46, 8, 1, 29, 136, 117], ⟨areaIndex (3,4,7), true, (13953/100000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,7), true, (13953/100000)⟩, ⟨areaIndex (2,3,7), true, (24581/125000)⟩, ⟨areaIndex (0,4,7), true, (38313/250000)⟩, ⟨areaIndex (2,4,7), true, (1141/8000)⟩, ⟨areaIndex (0,1,8), true, (37357/125000)⟩, ⟨areaIndex (0,4,1), true, (303759/1000000)⟩, ⟨areaIndex (2,5,6), true, (1247/6250)⟩, ⟨areaIndex (0,3,1), true, (369741/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [135, 25, 47, 51, 20, 61, 55], ⟨areaIndex (1,7,8), true, (6003/50000)⟩⟩, ⟨.polynomial 25, [174, 52, 75, 17, 37, 148, 128], ⟨areaIndex (3,1,6), true, (203659/1000000)⟩⟩, ⟨.polynomial 68, [144, 157, 73, 16, 9, 27, 125], ⟨areaIndex (1,6,8), true, (127623/500000)⟩⟩, ⟨.polynomial 27, [39, 2, 74, 52, 10, 132, 117], ⟨areaIndex (0,7,8), true, (88827/500000)⟩⟩, ⟨.polynomial 28, [174, 167, 27], ⟨areaIndex (0,2,4), true, (352039/1000000)⟩⟩, ⟨.polynomial 69, [175, 20, 11], ⟨areaIndex (0,2,5), true, (95913/200000)⟩⟩, ⟨.polynomial 70, [176, 22, 153], ⟨areaIndex (0,2,1), true, (155637/500000)⟩⟩, ⟨.polynomial 29, [177, 162, 18], ⟨areaIndex (0,2,8), true, (84119/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,8), true, (84119/250000)⟩, ⟨areaIndex (0,2,1), true, (155637/500000)⟩, ⟨areaIndex (0,2,5), true, (95913/200000)⟩, ⟨areaIndex (0,2,4), true, (352039/1000000)⟩, ⟨areaIndex (0,7,8), true, (88827/500000)⟩, ⟨areaIndex (1,6,8), true, (127623/500000)⟩, ⟨areaIndex (3,1,6), true, (203659/1000000)⟩, ⟨areaIndex (1,7,8), true, (6003/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [174, 23, 72], ⟨areaIndex (0,3,5), true, (146047/200000)⟩⟩, ⟨.polynomial 72, [132, 27, 149], ⟨areaIndex (0,3,7), false, (155637/250000)⟩⟩, ⟨.polynomial 31, [176, 26, 8], ⟨areaIndex (0,3,1), true, (421933/1000000)⟩⟩, ⟨.polynomial 33, [177, 166, 25], ⟨areaIndex (0,3,8), true, (404627/1000000)⟩⟩, ⟨.polynomial 34, [14, 30, 149], ⟨areaIndex (0,4,5), true, (407199/1000000)⟩⟩, ⟨.polynomial 35, [31, 9, 142], ⟨areaIndex (0,5,8), true, (431601/1000000)⟩⟩, ⟨.polynomial 73, [73, 20, 66], ⟨areaIndex (2,3,5), false, (145861/250000)⟩⟩, ⟨.polynomial 36, [16, 164, 155], ⟨areaIndex (2,3,5), true, (47831/125000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,5), true, (47831/125000)⟩, ⟨areaIndex (2,3,5), false, (145861/250000)⟩, ⟨areaIndex (0,5,8), true, (431601/1000000)⟩, ⟨areaIndex (0,4,5), true, (407199/1000000)⟩, ⟨areaIndex (0,3,8), true, (404627/1000000)⟩, ⟨areaIndex (0,3,1), true, (421933/1000000)⟩, ⟨areaIndex (0,3,7), false, (155637/250000)⟩, ⟨areaIndex (0,3,5), true, (146047/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [19, 165, 153], ⟨areaIndex (2,4,5), true, (2629/8000)⟩⟩, ⟨.polynomial 75, [157, 27, 60], ⟨areaIndex (3,5,1), true, (45869/100000)⟩⟩, ⟨.polynomial 76, [61, 147, 17], ⟨areaIndex (5,1,8), true, (335643/1000000)⟩⟩, ⟨.polynomial 77, [7, 9], ⟨areaIndex (3,7,8), true, (15839/100000)⟩⟩, ⟨.polynomial 38, [4, 136], ⟨areaIndex (2,3,4), true, (31139/250000)⟩⟩, ⟨.polynomial 78, [4, 6], ⟨areaIndex (3,4,5), true, (141201/1000000)⟩⟩, ⟨.polynomial 39, [15], ⟨areaIndex (0,5,1), true, (155637/500000)⟩⟩, ⟨.polynomial 79, [50], ⟨areaIndex (3,4,1), false, (691417/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,1), false, (691417/1000000)⟩, ⟨areaIndex (0,5,1), true, (155637/500000)⟩, ⟨areaIndex (3,4,5), true, (141201/1000000)⟩, ⟨areaIndex (2,3,4), true, (31139/250000)⟩, ⟨areaIndex (3,7,8), true, (15839/100000)⟩, ⟨areaIndex (5,1,8), true, (335643/1000000)⟩, ⟨areaIndex (3,5,1), true, (45869/100000)⟩, ⟨areaIndex (2,4,5), true, (2629/8000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 80, [2], ⟨areaIndex (3,5,1), false, (858799/1000000)⟩⟩, ⟨.polynomial 80, [7], ⟨areaIndex (3,4,5), false, (54131/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [153, 32, 41, 196, 19, 3], ⟨areaIndex (0,1,6), true, (63167/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [153, 174, 0, 197, 22, 179], ⟨areaIndex (2,4,6), true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [154, 175, 1, 198, 60, 7, 173], ⟨areaIndex (3,4,6), true, (31659/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [155, 176, 2, 199, 20, 13, 11], ⟨areaIndex (3,5,6), true, (9471/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [156, 177, 3, 200, 61, 31, 40], ⟨areaIndex (3,6,7), true, (126891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [157, 178, 4, 201, 49, 180, 74], ⟨areaIndex (5,6,7), true, (113927/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,6,7), true, (113927/1000000)⟩, ⟨areaIndex (3,6,7), true, (126891/500000)⟩, ⟨areaIndex (3,5,6), true, (9471/20000)⟩, ⟨areaIndex (3,4,6), true, (31659/125000)⟩, ⟨areaIndex (2,4,6), true, (166611/1000000)⟩, ⟨areaIndex (0,1,6), true, (63167/500000)⟩, ⟨areaIndex (3,4,5), false, (54131/100000)⟩, ⟨areaIndex (3,5,1), false, (858799/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [158, 179, 5, 202, 18, 60, 13], ⟨areaIndex (5,6,8), true, (358623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [156, 3, 48, 199, 157, 20], ⟨areaIndex (0,4,6), false, (253597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [157, 4, 49, 200, 157], ⟨areaIndex (0,5,6), false, (61989/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [158, 5, 50, 201, 23, 44], ⟨areaIndex (3,6,8), true, (232849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [159, 6, 51, 202, 57, 179, 172], ⟨areaIndex (4,6,8), true, (5547/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [160, 177, 55, 68, 58, 180, 173], ⟨areaIndex (4,7,8), true, (96523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [159, 2, 193, 204, 29, 24], ⟨areaIndex (0,5,6), true, (46931/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [160, 3, 194, 205, 166, 23, 67], ⟨areaIndex (2,5,6), false, (349643/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,5,6), false, (349643/1000000)⟩, ⟨areaIndex (0,5,6), true, (46931/250000)⟩, ⟨areaIndex (4,7,8), true, (96523/1000000)⟩, ⟨areaIndex (4,6,8), true, (5547/50000)⟩, ⟨areaIndex (3,6,8), true, (232849/1000000)⟩, ⟨areaIndex (0,5,6), false, (61989/200000)⟩, ⟨areaIndex (0,4,6), false, (253597/1000000)⟩, ⟨areaIndex (5,6,8), true, (358623/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [161, 4, 195, 206, 163, 49], ⟨areaIndex (3,5,6), false, (142893/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [162, 5, 196, 207, 18, 23, 22], ⟨areaIndex (5,1,6), true, (33903/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [161, 179, 60, 44, 34, 193, 70], ⟨areaIndex (2,7,8), true, (181529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [28, 183, 192, 44, 216, 166], ⟨areaIndex (0,3,7), false, (582247/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [29, 184, 193, 45, 38, 35], ⟨areaIndex (0,5,7), true, (4821/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [30, 185, 194, 46, 38, 34, 22], ⟨areaIndex (0,1,7), true, (20557/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [5, 14, 15, 186, 78, 165, 209], ⟨areaIndex (0,4,7), false, (68089/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [6, 15, 16, 187, 213, 12], ⟨areaIndex (0,6,7), false, (179199/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,6,7), false, (179199/1000000)⟩, ⟨areaIndex (0,4,7), false, (68089/200000)⟩, ⟨areaIndex (0,1,7), true, (20557/62500)⟩, ⟨areaIndex (0,5,7), true, (4821/25000)⟩, ⟨areaIndex (0,3,7), false, (582247/1000000)⟩, ⟨areaIndex (2,7,8), true, (181529/1000000)⟩, ⟨areaIndex (5,1,6), true, (33903/100000)⟩, ⟨areaIndex (3,5,6), false, (142893/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [7, 16, 17, 188, 36, 166, 203], ⟨areaIndex (0,7,8), false, (463393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [8, 17, 18, 189, 24, 47], ⟨areaIndex (3,1,7), false, (2059/4000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [9, 18, 19, 190, 9], ⟨areaIndex (3,6,7), false, (72929/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [10, 19, 20, 191, 33, 9], ⟨areaIndex (5,1,7), true, (14659/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [164, 0, 187, 189, 47, 46, 45], ⟨areaIndex (0,2,7), true, (348847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [165, 1, 188, 190, 85, 44, 42], ⟨areaIndex (0,3,7), true, (118103/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [166, 2, 189, 191, 75, 40, 58], ⟨areaIndex (0,7,8), true, (101723/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [167, 3, 190, 192, 18, 22, 52], ⟨areaIndex (6,7,8), true, (6971/40000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,7,8), true, (6971/40000)⟩, ⟨areaIndex (0,7,8), true, (101723/500000)⟩, ⟨areaIndex (0,3,7), true, (118103/250000)⟩, ⟨areaIndex (0,2,7), true, (348847/1000000)⟩, ⟨areaIndex (5,1,7), true, (14659/100000)⟩, ⟨areaIndex (3,6,7), false, (72929/200000)⟩, ⟨areaIndex (3,1,7), false, (2059/4000)⟩, ⟨areaIndex (0,7,8), false, (463393/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 45, [226, 219, 28], ⟨areaIndex (0,2,4), true, (352611/1000000)⟩⟩, ⟨.polynomial 46, [227, 18, 63], ⟨areaIndex (0,2,5), true, (120061/250000)⟩⟩, ⟨.polynomial 48, [224, 221, 29], ⟨areaIndex (0,3,4), true, (54909/125000)⟩⟩, ⟨.polynomial 81, [5, 14, 199], ⟨areaIndex (0,3,5), true, (189563/250000)⟩⟩, ⟨.polynomial 81, [183, 6, 200], ⟨areaIndex (0,5,7), false, (311083/1000000)⟩⟩, ⟨.polynomial 82, [227, 34, 59], ⟨areaIndex (0,3,1), true, (422993/1000000)⟩⟩, ⟨.polynomial 0, [228, 217, 26], ⟨areaIndex (0,3,8), true, (418849/1000000)⟩⟩, ⟨.polynomial 50, [65, 18, 200], ⟨areaIndex (0,4,5), true, (109773/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,5), true, (109773/250000)⟩, ⟨areaIndex (0,3,8), true, (418849/1000000)⟩, ⟨areaIndex (0,3,1), true, (422993/1000000)⟩, ⟨areaIndex (0,5,7), false, (311083/1000000)⟩, ⟨areaIndex (0,3,5), true, (189563/250000)⟩, ⟨areaIndex (0,3,4), true, (54909/125000)⟩, ⟨areaIndex (0,2,5), true, (120061/250000)⟩, ⟨areaIndex (0,2,4), true, (352611/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 83, [19, 9, 193], ⟨areaIndex (0,5,8), true, (244643/500000)⟩⟩, ⟨.polynomial 51, [214, 22, 194], ⟨areaIndex (2,5,8), true, (367529/1000000)⟩⟩, ⟨.polynomial 84, [206, 76, 14], ⟨areaIndex (3,5,1), true, (482697/1000000)⟩⟩, ⟨.polynomial 54, [35, 196, 11], ⟨areaIndex (5,6,8), true, (190601/500000)⟩⟩, ⟨.polynomial 85, [9, 45, 6, 4, 191], ⟨areaIndex (0,4,1), true, (73581/200000)⟩⟩, ⟨.polynomial 3, [9, 224, 235, 4, 190], ⟨areaIndex (0,5,6), true, (201571/1000000)⟩⟩, ⟨.polynomial 7, [10, 213, 7, 48, 194], ⟨areaIndex (3,5,8), true, (154479/1000000)⟩⟩, ⟨.polynomial 55, [12, 207, 7, 214, 45], ⟨areaIndex (0,4,8), true, (150907/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,8), true, (150907/1000000)⟩, ⟨areaIndex (3,5,8), true, (154479/1000000)⟩, ⟨areaIndex (0,5,6), true, (201571/1000000)⟩, ⟨areaIndex (0,4,1), true, (73581/200000)⟩, ⟨areaIndex (5,6,8), true, (190601/500000)⟩, ⟨areaIndex (3,5,1), true, (482697/1000000)⟩, ⟨areaIndex (2,5,8), true, (367529/1000000)⟩, ⟨areaIndex (0,5,8), true, (244643/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 86, [3, 34, 0, 207, 25], ⟨areaIndex (4,1,8), true, (36383/250000)⟩⟩, ⟨.polynomial 56, [15, 6, 50, 57, 196], ⟨areaIndex (2,5,1), true, (25023/62500)⟩⟩, ⟨.polynomial 9, [16, 214, 14, 223, 59], ⟨areaIndex (0,5,7), true, (98707/500000)⟩⟩, ⟨.polynomial 57, [15, 211, 11, 4, 193], ⟨areaIndex (3,4,5), true, (78921/500000)⟩⟩, ⟨.polynomial 87, [9, 44, 216, 34, 35], ⟨areaIndex (5,1,7), true, (1211/8000)⟩⟩, ⟨.polynomial 58, [247, 35, 7, 224, 37], ⟨areaIndex (0,1,6), true, (8987/62500)⟩⟩, ⟨.polynomial 59, [244, 10, 233, 48, 189], ⟨areaIndex (0,5,6), true, (51011/250000)⟩⟩, ⟨.polynomial 59, [245, 11, 234, 49, 44], ⟨areaIndex (3,6,8), true, (256471/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,6,8), true, (256471/1000000)⟩, ⟨areaIndex (0,5,6), true, (51011/250000)⟩, ⟨areaIndex (0,1,6), true, (8987/62500)⟩, ⟨areaIndex (5,1,7), true, (1211/8000)⟩, ⟨areaIndex (3,4,5), true, (78921/500000)⟩, ⟨areaIndex (0,5,7), true, (98707/500000)⟩, ⟨areaIndex (2,5,1), true, (25023/62500)⟩, ⟨areaIndex (4,1,8), true, (36383/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 88, [233, 38, 227, 50, 40], ⟨areaIndex (3,1,6), true, (108067/500000)⟩⟩, ⟨.polynomial 89, [28, 221, 27, 230, 20], ⟨areaIndex (2,3,7), true, (245519/1000000)⟩⟩, ⟨.polynomial 60, [28, 217, 36, 82, 32], ⟨areaIndex (0,4,7), true, (87253/500000)⟩⟩, ⟨.polynomial 60, [36, 33, 29, 218, 37], ⟨areaIndex (3,4,7), false, (15969/40000)⟩⟩, ⟨.polynomial 90, [30, 46, 1, 64, 35], ⟨areaIndex (3,4,7), true, (4939/31250)⟩⟩, ⟨.polynomial 91, [31, 84, 39, 65, 35], ⟨areaIndex (0,7,8), true, (3303/15625)⟩⟩, ⟨.polynomial 92, [40, 48, 0, 221, 39], ⟨areaIndex (1,7,8), true, (150999/1000000)⟩⟩, ⟨.polynomial 93, [227, 31, 67, 55, 36], ⟨areaIndex (5,7,8), true, (93933/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,7,8), true, (93933/1000000)⟩, ⟨areaIndex (1,7,8), true, (150999/1000000)⟩, ⟨areaIndex (0,7,8), true, (3303/15625)⟩, ⟨areaIndex (3,4,7), true, (4939/31250)⟩, ⟨areaIndex (3,4,7), false, (15969/40000)⟩, ⟨areaIndex (0,4,7), true, (87253/500000)⟩, ⟨areaIndex (2,3,7), true, (245519/1000000)⟩, ⟨areaIndex (3,1,6), true, (108067/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 11, [14, 254, 46, 261, 235, 28, 210], ⟨areaIndex (2,5,6), true, (42207/200000)⟩⟩, ⟨.polynomial 12, [0, 26, 21, 262, 23, 255, 212], ⟨areaIndex (2,6,8), true, (18029/100000)⟩⟩, ⟨.polynomial 94, [13, 27, 3, 30, 2, 28, 46], ⟨areaIndex (5,1,8), true, (186889/500000)⟩⟩, ⟨.polynomial 14, [236, 16, 226, 31, 6, 68, 210], ⟨areaIndex (3,1,7), true, (294927/1000000)⟩⟩, ⟨.polynomial 95, [227, 27, 54, 69, 19, 17, 211], ⟨areaIndex (1,7,8), true, (18891/125000)⟩⟩, ⟨.polynomial 61, [17, 248, 229, 259, 236, 14, 59], ⟨areaIndex (3,5,8), true, (166817/1000000)⟩⟩, ⟨.polynomial 96, [239, 249, 21, 260, 237, 16, 207], ⟨areaIndex (0,4,6), true, (481/5000)⟩⟩, ⟨.polynomial 97, [3, 250, 2, 261, 75, 17, 47], ⟨areaIndex (3,1,8), true, (179293/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,1,8), true, (179293/500000)⟩, ⟨areaIndex (0,4,6), true, (481/5000)⟩, ⟨areaIndex (3,5,8), true, (166817/1000000)⟩, ⟨areaIndex (1,7,8), true, (18891/125000)⟩, ⟨areaIndex (3,1,7), true, (294927/1000000)⟩, ⟨areaIndex (5,1,8), true, (186889/500000)⟩, ⟨areaIndex (2,6,8), true, (18029/100000)⟩, ⟨areaIndex (2,5,6), true, (42207/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [232, 42, 2, 13, 239, 21, 47], ⟨areaIndex (3,4,5), true, (789/4000)⟩⟩, ⟨.polynomial 98, [24, 43, 1, 14, 240, 51, 73], ⟨areaIndex (0,7,8), true, (117089/500000)⟩⟩, ⟨.polynomial 17, [38, 245, 31, 268, 75, 251, 220], ⟨areaIndex (2,5,6), true, (8749/40000)⟩⟩, ⟨.polynomial 64, [76, 9, 8, 269, 34, 246, 59], ⟨areaIndex (0,1,8), true, (390067/1000000)⟩⟩, ⟨.polynomial 65, [43, 240, 17, 84, 47, 3, 223], ⟨areaIndex (2,4,7), true, (192103/1000000)⟩⟩, ⟨.polynomial 99, [48, 7, 3, 85, 93, 241, 224], ⟨areaIndex (2,7,8), true, (204329/1000000)⟩⟩, ⟨.polynomial 66, [33, 242, 237, 42, 56, 5, 77], ⟨areaIndex (0,4,7), true, (197497/1000000)⟩⟩, ⟨.polynomial 66, [34, 243, 238, 43, 57, 6, 56], ⟨areaIndex (3,5,1), true, (249101/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,5,1), true, (249101/500000)⟩, ⟨areaIndex (0,4,7), true, (197497/1000000)⟩, ⟨areaIndex (2,7,8), true, (204329/1000000)⟩, ⟨areaIndex (2,4,7), true, (192103/1000000)⟩, ⟨areaIndex (0,1,8), true, (390067/1000000)⟩, ⟨areaIndex (2,5,6), true, (8749/40000)⟩, ⟨areaIndex (0,7,8), true, (117089/500000)⟩, ⟨areaIndex (3,4,5), true, (789/4000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 100, [58, 10, 11, 44, 4, 244, 79], ⟨areaIndex (0,7,8), true, (59891/250000)⟩⟩, ⟨.polynomial 101, [240, 271, 59, 76, 2, 24, 54], ⟨areaIndex (0,4,1), true, (369233/1000000)⟩⟩, ⟨.polynomial 102, [60, 26, 13, 272, 1, 25, 55], ⟨areaIndex (0,1,8), true, (411877/1000000)⟩⟩, ⟨.polynomial 103, [53, 34, 87, 1, 44, 242, 83], ⟨areaIndex (0,7,8), true, (60089/250000)⟩⟩, ⟨.polynomial 25, [281, 66, 92, 30, 48, 255, 235], ⟨areaIndex (3,1,6), true, (56909/250000)⟩⟩, ⟨.polynomial 68, [5, 264, 86, 29, 47, 41, 232], ⟨areaIndex (1,6,8), true, (32791/100000)⟩⟩, ⟨.polynomial 69, [280, 31, 11], ⟨areaIndex (0,2,5), true, (515769/1000000)⟩⟩, ⟨.polynomial 70, [281, 33, 258], ⟨areaIndex (0,2,1), true, (5153/15625)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,2,1), true, (5153/15625)⟩, ⟨areaIndex (0,2,5), true, (515769/1000000)⟩, ⟨areaIndex (1,6,8), true, (32791/100000)⟩, ⟨areaIndex (3,1,6), true, (56909/250000)⟩, ⟨areaIndex (0,7,8), true, (60089/250000)⟩, ⟨areaIndex (0,1,8), true, (411877/1000000)⟩, ⟨areaIndex (0,4,1), true, (369233/1000000)⟩, ⟨areaIndex (0,7,8), true, (59891/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [278, 17, 83], ⟨areaIndex (0,3,4), true, (55309/125000)⟩⟩, ⟨.polynomial 104, [69, 10, 29], ⟨areaIndex (0,3,4), false, (31359/40000)⟩⟩, ⟨.polynomial 71, [280, 35, 84], ⟨areaIndex (0,3,5), true, (385297/500000)⟩⟩, ⟨.polynomial 31, [281, 37, 6], ⟨areaIndex (0,3,1), true, (116107/250000)⟩⟩, ⟨.polynomial 33, [282, 271, 36], ⟨areaIndex (0,3,8), true, (442471/1000000)⟩⟩, ⟨.polynomial 34, [14, 42, 254], ⟨areaIndex (0,4,5), true, (487911/1000000)⟩⟩, ⟨.polynomial 35, [43, 10, 30], ⟨areaIndex (0,5,8), true, (531703/1000000)⟩⟩, ⟨.polynomial 73, [178, 20, 78], ⟨areaIndex (2,3,5), false, (112323/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,5), false, (112323/200000)⟩, ⟨areaIndex (0,5,8), true, (531703/1000000)⟩, ⟨areaIndex (0,4,5), true, (487911/1000000)⟩, ⟨areaIndex (0,3,8), true, (442471/1000000)⟩, ⟨areaIndex (0,3,1), true, (116107/250000)⟩, ⟨areaIndex (0,3,5), true, (385297/500000)⟩, ⟨areaIndex (0,3,4), false, (31359/40000)⟩, ⟨areaIndex (0,3,4), true, (55309/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [38, 269, 260], ⟨areaIndex (2,3,5), true, (431519/1000000)⟩⟩, ⟨.polynomial 74, [20, 270, 258], ⟨areaIndex (2,4,5), true, (378103/1000000)⟩⟩, ⟨.polynomial 37, [271, 20, 34], ⟨areaIndex (2,5,8), true, (195631/500000)⟩⟩, ⟨.polynomial 75, [263, 31, 46], ⟨areaIndex (3,5,1), true, (269651/500000)⟩⟩, ⟨.polynomial 105, [261, 259, 47], ⟨areaIndex (4,5,1), true, (2699/8000)⟩⟩, ⟨.polynomial 76, [48, 37, 32], ⟨areaIndex (5,1,8), true, (99109/250000)⟩⟩, ⟨.polynomial 106, [23, 78], ⟨areaIndex (4,6,7), true, (162901/1000000)⟩⟩, ⟨.polynomial 39, [15], ⟨areaIndex (0,5,1), true, (5153/15625)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,1), true, (5153/15625)⟩, ⟨areaIndex (4,6,7), true, (162901/1000000)⟩, ⟨areaIndex (5,1,8), true, (99109/250000)⟩, ⟨areaIndex (4,5,1), true, (2699/8000)⟩, ⟨areaIndex (3,5,1), true, (269651/500000)⟩, ⟨areaIndex (2,5,8), true, (195631/500000)⟩, ⟨areaIndex (2,4,5), true, (378103/1000000)⟩, ⟨areaIndex (2,3,5), true, (431519/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 79, [3], ⟨areaIndex (3,4,1), false, (5301/8000)⟩⟩, ⟨.polynomial 80, [32], ⟨areaIndex (3,5,1), false, (3211/4000)⟩⟩, ⟨.polynomial 80, [6], ⟨areaIndex (3,4,5), false, (230349/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [257, 278, 53, 301, 16, 10, 7], ⟨areaIndex (3,5,6), true, (105481/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [258, 279, 54, 302, 78, 50, 40], ⟨areaIndex (3,6,7), true, (304807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [259, 280, 55, 303, 15, 11, 8], ⟨areaIndex (4,5,6), true, (383189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [260, 281, 56, 304, 59, 283, 57], ⟨areaIndex (5,6,7), true, (127931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [261, 282, 57, 305, 16, 12, 9], ⟨areaIndex (5,6,8), true, (422507/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,6,8), true, (422507/1000000)⟩, ⟨areaIndex (5,6,7), true, (127931/1000000)⟩, ⟨areaIndex (4,5,6), true, (383189/1000000)⟩, ⟨areaIndex (3,6,7), true, (304807/1000000)⟩, ⟨areaIndex (3,5,6), true, (105481/200000)⟩, ⟨areaIndex (3,4,5), false, (230349/500000)⟩, ⟨areaIndex (3,5,1), false, (3211/4000)⟩, ⟨areaIndex (3,4,1), false, (5301/8000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [259, 4, 57, 302, 259], ⟨areaIndex (0,3,6), false, (72523/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [260, 5, 58, 303, 260], ⟨areaIndex (0,5,6), false, (25609/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [261, 6, 59, 304, 25, 41], ⟨areaIndex (3,4,6), true, (287173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [262, 7, 60, 305, 22, 45], ⟨areaIndex (3,6,8), true, (35493/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [263, 8, 61, 306, 259, 9], ⟨areaIndex (4,5,6), false, (35213/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [264, 9, 62, 307, 69, 284, 277], ⟨areaIndex (4,6,8), true, (127843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [265, 282, 67, 88, 70, 285, 278], ⟨areaIndex (4,7,8), true, (12393/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [264, 3, 298, 309, 28, 24], ⟨areaIndex (0,5,6), true, (210419/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,6), true, (210419/1000000)⟩, ⟨areaIndex (4,7,8), true, (12393/125000)⟩, ⟨areaIndex (4,6,8), true, (127843/1000000)⟩, ⟨areaIndex (4,5,6), false, (35213/62500)⟩, ⟨areaIndex (3,6,8), true, (35493/125000)⟩, ⟨areaIndex (3,4,6), true, (287173/1000000)⟩, ⟨areaIndex (0,5,6), false, (25609/100000)⟩, ⟨areaIndex (0,3,6), false, (72523/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [265, 4, 299, 310, 271, 23, 21], ⟨areaIndex (2,5,6), false, (66817/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [266, 5, 300, 311, 31, 288], ⟨areaIndex (3,4,6), false, (257803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [267, 6, 301, 312, 269, 52], ⟨areaIndex (3,5,6), false, (566301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [268, 7, 302, 313, 19, 23, 21], ⟨areaIndex (5,1,6), true, (374411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [269, 8, 303, 314, 102, 56, 55], ⟨areaIndex (1,6,7), true, (131033/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [29, 289, 298, 67, 38, 34], ⟨areaIndex (0,5,7), true, (213013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [30, 290, 299, 68, 38, 34, 22], ⟨areaIndex (0,1,7), true, (176043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 16, 18, 291, 274, 14], ⟨areaIndex (0,3,7), false, (17449/31250)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,3,7), false, (17449/31250)⟩, ⟨areaIndex (0,1,7), true, (176043/500000)⟩, ⟨areaIndex (0,5,7), true, (213013/1000000)⟩, ⟨areaIndex (1,6,7), true, (131033/500000)⟩, ⟨areaIndex (5,1,6), true, (374411/1000000)⟩, ⟨areaIndex (3,5,6), false, (566301/1000000)⟩, ⟨areaIndex (3,4,6), false, (257803/500000)⟩, ⟨areaIndex (2,5,6), false, (66817/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [5, 17, 19, 292, 39, 271, 57], ⟨areaIndex (0,4,7), false, (61011/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [6, 18, 20, 293, 319, 15], ⟨areaIndex (0,6,7), false, (135173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [7, 19, 21, 294, 23, 8], ⟨areaIndex (3,4,7), false, (184787/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [8, 20, 22, 295, 25, 46], ⟨areaIndex (3,1,7), false, (45219/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [9, 21, 23, 296, 59, 22], ⟨areaIndex (4,5,7), true, (3359/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,6, false⟩, [10, 22, 24, 297, 18, 16], ⟨areaIndex (4,6,7), false, (69683/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 23, 25, 298, 34, 10], ⟨areaIndex (5,1,7), true, (91659/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [12, 24, 26, 299, 65, 23], ⟨areaIndex (5,7,8), true, (10707/100000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (5,7,8), true, (10707/100000)⟩, ⟨areaIndex (5,1,7), true, (91659/500000)⟩, ⟨areaIndex (4,6,7), false, (69683/250000)⟩, ⟨areaIndex (4,5,7), true, (3359/31250)⟩, ⟨areaIndex (3,1,7), false, (45219/100000)⟩, ⟨areaIndex (3,4,7), false, (184787/500000)⟩, ⟨areaIndex (0,6,7), false, (135173/1000000)⟩, ⟨areaIndex (0,4,7), false, (61011/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [272, 1, 295, 3, 65, 16, 82], ⟨areaIndex (0,6,7), true, (61771/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [273, 2, 296, 4, 89, 42, 54], ⟨areaIndex (0,7,8), true, (261169/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [274, 3, 297, 5, 20, 26, 52], ⟨areaIndex (6,7,8), true, (42563/200000)⟩⟩, ⟨.polynomial 107, [11, 8], ⟨areaIndex (0,3,4), false, (391223/500000)⟩⟩, ⟨.polynomial 108, [330, 20, 32], ⟨areaIndex (0,3,5), true, (103853/125000)⟩⟩, ⟨.polynomial 49, [331, 4, 32], ⟨areaIndex (0,3,7), true, (521349/1000000)⟩⟩, ⟨.polynomial 50, [63, 16, 9], ⟨areaIndex (0,4,5), true, (258999/500000)⟩⟩, ⟨.polynomial 83, [17, 5, 7], ⟨areaIndex (0,5,8), true, (145313/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,5,8), true, (145313/250000)⟩, ⟨areaIndex (0,4,5), true, (258999/500000)⟩, ⟨areaIndex (0,3,7), true, (521349/1000000)⟩, ⟨areaIndex (0,3,5), true, (103853/125000)⟩, ⟨areaIndex (0,3,4), false, (391223/500000)⟩, ⟨areaIndex (6,7,8), true, (42563/200000)⟩, ⟨areaIndex (0,7,8), true, (261169/1000000)⟩, ⟨areaIndex (0,6,7), true, (61771/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 84, [308, 76, 9], ⟨areaIndex (3,5,1), true, (114249/200000)⟩⟩, ⟨.polynomial 52, [12, 304, 10], ⟨areaIndex (4,5,1), true, (191903/500000)⟩⟩, ⟨.polynomial 109, [13, 43, 35], ⟨areaIndex (4,5,6), true, (4979/12500)⟩⟩, ⟨.polynomial 54, [36, 11, 8], ⟨areaIndex (5,6,8), true, (55977/125000)⟩⟩, ⟨.polynomial 110, [338, 69, 6, 77, 18], ⟨areaIndex (0,3,4), true, (506913/1000000)⟩⟩, ⟨.polynomial 110, [9, 19, 339, 70, 7], ⟨areaIndex (0,4,6), false, (167639/1000000)⟩⟩, ⟨.polynomial 3, [9, 329, 340, 6, 295], ⟨areaIndex (0,5,6), true, (228157/1000000)⟩⟩, ⟨.polynomial 3, [296, 37, 10, 330, 341], ⟨areaIndex (0,5,8), false, (754131/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,5,8), false, (754131/1000000)⟩, ⟨areaIndex (0,5,6), true, (228157/1000000)⟩, ⟨areaIndex (0,4,6), false, (167639/1000000)⟩, ⟨areaIndex (0,3,4), true, (506913/1000000)⟩, ⟨areaIndex (5,6,8), true, (55977/125000)⟩, ⟨areaIndex (4,5,6), true, (4979/12500)⟩, ⟨areaIndex (4,5,1), true, (191903/500000)⟩, ⟨areaIndex (3,5,1), true, (114249/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 111, [60, 15, 342, 25, 24], ⟨areaIndex (0,1,6), true, (161399/1000000)⟩⟩, ⟨.polynomial 112, [343, 15, 11, 332, 23], ⟨areaIndex (0,3,8), true, (269189/500000)⟩⟩, ⟨.polynomial 112, [344, 16, 12, 333, 299], ⟨areaIndex (0,6,7), true, (25287/200000)⟩⟩, ⟨.polynomial 112, [300, 25, 13, 334, 345], ⟨areaIndex (0,7,8), false, (78811/250000)⟩⟩, ⟨.polynomial 113, [13, 335, 108, 5, 4], ⟨areaIndex (0,4,6), true, (21907/200000)⟩⟩, ⟨.polynomial 114, [0, 30, 78, 4, 27], ⟨areaIndex (0,4,1), true, (521121/1000000)⟩⟩, ⟨.polynomial 115, [79, 337, 110, 3, 2], ⟨areaIndex (0,4,6), true, (118787/1000000)⟩⟩, ⟨.polynomial 115, [9, 3, 80, 338, 4], ⟨areaIndex (0,4,8), false, (27271/100000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,8), false, (27271/100000)⟩, ⟨areaIndex (0,4,6), true, (118787/1000000)⟩, ⟨areaIndex (0,4,1), true, (521121/1000000)⟩, ⟨areaIndex (0,4,6), true, (21907/200000)⟩, ⟨areaIndex (0,7,8), false, (78811/250000)⟩, ⟨areaIndex (0,6,7), true, (25287/200000)⟩, ⟨areaIndex (0,3,8), true, (269189/500000)⟩, ⟨areaIndex (0,1,6), true, (161399/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 116, [11, 52, 350, 87, 307], ⟨areaIndex (3,4,6), true, (325949/1000000)⟩⟩, ⟨.polynomial 117, [12, 325, 19, 88, 308], ⟨areaIndex (3,4,7), true, (21389/125000)⟩⟩, ⟨.polynomial 7, [21, 329, 8, 89, 22], ⟨areaIndex (3,5,8), true, (29309/125000)⟩⟩, ⟨.polynomial 118, [71, 0, 9, 18, 310], ⟨areaIndex (3,1,8), true, (475121/1000000)⟩⟩, ⟨.polynomial 55, [15, 324, 21, 331, 4], ⟨areaIndex (3,4,5), true, (87379/250000)⟩⟩, ⟨.polynomial 119, [16, 324, 7, 3, 60], ⟨areaIndex (0,4,7), true, (51429/250000)⟩⟩, ⟨.polynomial 119, [37, 61, 17, 325, 8], ⟨areaIndex (3,4,7), false, (11897/40000)⟩⟩, ⟨.polynomial 120, [7, 62, 9, 334, 18], ⟨areaIndex (4,1,8), false, (130437/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,1,8), false, (130437/500000)⟩, ⟨areaIndex (3,4,7), false, (11897/40000)⟩, ⟨areaIndex (0,4,7), true, (51429/250000)⟩, ⟨areaIndex (3,4,5), true, (87379/250000)⟩, ⟨areaIndex (3,1,8), true, (475121/1000000)⟩, ⟨areaIndex (3,5,8), true, (29309/125000)⟩, ⟨areaIndex (3,4,7), true, (21389/125000)⟩, ⟨areaIndex (3,4,6), true, (325949/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 121, [19, 49, 2, 335, 1], ⟨areaIndex (0,4,8), true, (233299/1000000)⟩⟩, ⟨.polynomial 122, [11, 22, 10, 23, 312], ⟨areaIndex (4,1,6), true, (45863/125000)⟩⟩, ⟨.polynomial 86, [12, 51, 1, 329, 2], ⟨areaIndex (0,4,7), true, (281219/1000000)⟩⟩, ⟨.polynomial 86, [13, 52, 2, 330, 42], ⟨areaIndex (4,1,8), true, (24049/100000)⟩⟩, ⟨.polynomial 86, [43, 4, 3, 331, 53], ⟨areaIndex (0,4,1), false, (583839/1000000)⟩⟩, ⟨.polynomial 123, [13, 39, 14, 54, 2], ⟨areaIndex (4,6,8), false, (11421/50000)⟩⟩, ⟨.polynomial 124, [13, 2, 341, 4, 69], ⟨areaIndex (4,6,8), true, (169793/1000000)⟩⟩, ⟨.polynomial 124, [70, 1, 342, 5, 3], ⟨areaIndex (3,4,6), false, (487483/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,6), false, (487483/1000000)⟩, ⟨areaIndex (4,6,8), true, (169793/1000000)⟩, ⟨areaIndex (4,6,8), false, (11421/50000)⟩, ⟨areaIndex (0,4,1), false, (583839/1000000)⟩, ⟨areaIndex (4,1,8), true, (24049/100000)⟩, ⟨areaIndex (0,4,7), true, (281219/1000000)⟩, ⟨areaIndex (4,1,6), true, (45863/125000)⟩, ⟨areaIndex (0,4,8), true, (233299/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 125, [6, 57, 335, 1, 8], ⟨areaIndex (4,6,7), true, (19997/100000)⟩⟩, ⟨.polynomial 125, [9, 43, 336, 2, 58], ⟨areaIndex (4,1,6), false, (574147/1000000)⟩⟩, ⟨.polynomial 126, [37, 32, 74, 13, 321], ⟨areaIndex (3,5,1), true, (78649/125000)⟩⟩, ⟨.polynomial 127, [27, 73, 75, 16, 38], ⟨areaIndex (5,1,8), false, (79447/125000)⟩⟩, ⟨.polynomial 87, [1, 69, 344, 56, 57], ⟨areaIndex (5,1,7), true, (1629/8000)⟩⟩, ⟨.polynomial 128, [8, 49, 89, 340, 54], ⟨areaIndex (3,4,1), false, (627161/1000000)⟩⟩, ⟨.polynomial 129, [90, 10, 24, 18, 0], ⟨areaIndex (0,1,8), true, (143219/250000)⟩⟩, ⟨.polynomial 130, [56, 11, 0, 342, 10], ⟨areaIndex (1,7,8), true, (236281/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,7,8), true, (236281/1000000)⟩, ⟨areaIndex (0,1,8), true, (143219/250000)⟩, ⟨areaIndex (3,4,1), false, (627161/1000000)⟩, ⟨areaIndex (5,1,7), true, (1629/8000)⟩, ⟨areaIndex (5,1,8), false, (79447/125000)⟩, ⟨areaIndex (3,5,1), true, (78649/125000)⟩, ⟨areaIndex (4,1,6), false, (574147/1000000)⟩, ⟨areaIndex (4,6,7), true, (19997/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 131, [99, 0, 20, 59, 52], ⟨areaIndex (1,6,8), true, (394301/1000000)⟩⟩, ⟨.polynomial 132, [61, 1, 4, 0, 5], ⟨areaIndex (1,6,7), true, (66379/250000)⟩⟩, ⟨.polynomial 58, [380, 62, 35, 357, 65], ⟨areaIndex (0,1,6), true, (83869/500000)⟩⟩, ⟨.polynomial 133, [377, 10, 28, 78, 57], ⟨areaIndex (3,4,6), true, (202719/500000)⟩⟩, ⟨.polynomial 133, [58, 12, 378, 11, 79], ⟨areaIndex (0,4,6), false, (38793/250000)⟩⟩, ⟨.polynomial 134, [379, 14, 368, 1, 324], ⟨areaIndex (0,4,6), true, (137317/1000000)⟩⟩, ⟨.polynomial 135, [380, 79, 35, 82, 76], ⟨areaIndex (3,6,7), true, (61369/200000)⟩⟩, ⟨.polynomial 59, [381, 43, 370, 83, 326], ⟨areaIndex (0,5,6), true, (116401/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,5,6), true, (116401/500000)⟩, ⟨areaIndex (3,6,7), true, (61369/200000)⟩, ⟨areaIndex (0,4,6), true, (137317/1000000)⟩, ⟨areaIndex (0,4,6), false, (38793/250000)⟩, ⟨areaIndex (3,4,6), true, (202719/500000)⟩, ⟨areaIndex (0,1,6), true, (83869/500000)⟩, ⟨areaIndex (1,6,7), true, (66379/250000)⟩, ⟨areaIndex (1,6,8), true, (394301/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [78, 327, 371, 84, 382], ⟨areaIndex (5,6,8), false, (54537/100000)⟩⟩, ⟨.polynomial 136, [63, 328, 372, 2, 383], ⟨areaIndex (6,7,8), false, (129701/500000)⟩⟩, ⟨.polynomial 137, [4, 83, 2, 17, 64], ⟨areaIndex (4,5,6), true, (237179/500000)⟩⟩, ⟨.polynomial 138, [3, 20, 374, 0, 2], ⟨areaIndex (0,4,6), true, (15337/100000)⟩⟩, ⟨.polynomial 139, [0, 10, 9, 19, 18], ⟨areaIndex (0,6,7), true, (129347/1000000)⟩⟩, ⟨.polynomial 140, [0, 22, 376, 20, 3], ⟨areaIndex (0,4,6), true, (156357/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,6), true, (156357/1000000)⟩, ⟨areaIndex (0,6,7), true, (129347/1000000)⟩, ⟨areaIndex (0,4,6), true, (15337/100000)⟩, ⟨areaIndex (4,5,6), true, (237179/500000)⟩, ⟨areaIndex (6,7,8), false, (129701/500000)⟩, ⟨areaIndex (5,6,8), false, (54537/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 0) (u := 9) (low := (156357/1000000)) (high := (38793/250000))
    hstate41 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpppp
