module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/EF route rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmmm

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (5,6,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,3)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (5,6,3) true
    change 0 < sarea (W 5) (W 6) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (5,6,3) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (5,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (7,0,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb3 := (Bracket.fact (3,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb4 := (Bracket.fact (7,2,5) false) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,4,0)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb7 := (Bracket.fact (4,6,0) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb8 := (Bracket.fact (4,6,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,0) true) :: tb8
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
  have hf11 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,1) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb14 := (Bracket.fact (6,8,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb15 := (Bracket.fact (7,8,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (9,6,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (5,6,2) true
    change 0 < sarea (W 5) (W 6) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (5,6,2) true) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,3) true) :: tb18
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
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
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

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (1,4,3,6,0) false (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 3 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 4 6 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 1 6 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 1 6 2 3 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def terms : SignedPoly := earSupportTerms (1,2,3,7,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 4 3 6 0 false (651/1000) (38/125) (38/125) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,4,3) false (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,4,3) false (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 4 3 true
              [(-1,[5]), (-1,[2, 3]), (1,[2, 5])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,6) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C76.terms (by
      have h := p.upper_area.1
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have h := p.upper_area.2
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 1 2 3 7 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,7) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,7,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,7,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 58, 54], ⟨areaIndex (2,3,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [5, 39, 36], ⟨areaIndex (1,6,9), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [63, 55, 61, 58, 16], ⟨areaIndex (0,3,1), true, (9167/62500)⟩⟩, ⟨.polynomial 3, [64, 54, 60, 59, 17], ⟨areaIndex (0,3,9), true, (26799/125000)⟩⟩, ⟨.polynomial 4, [64, 58, 62, 59, 19], ⟨areaIndex (0,5,6), true, (75469/500000)⟩⟩, ⟨.polynomial 5, [66, 49, 64, 53, 15], ⟨areaIndex (0,2,4), true, (153241/500000)⟩⟩, ⟨.polynomial 5, [67, 50, 65, 54, 20], ⟨areaIndex (2,3,1), true, (9161/31250)⟩⟩, ⟨.polynomial 6, [0, 50, 53, 51, 12], ⟨areaIndex (2,3,4), true, (109379/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,4), true, (109379/1000000)⟩, ⟨areaIndex (2,3,1), true, (9161/31250)⟩, ⟨areaIndex (0,2,4), true, (153241/500000)⟩, ⟨areaIndex (0,5,6), true, (75469/500000)⟩, ⟨areaIndex (0,3,9), true, (26799/125000)⟩, ⟨areaIndex (0,3,1), true, (9167/62500)⟩, ⟨areaIndex (1,6,9), false, (194791/500000)⟩, ⟨areaIndex (2,3,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [52, 43, 50, 46, 12], ⟨areaIndex (2,4,6), true, (157213/1000000)⟩⟩, ⟨.polynomial 8, [3, 32, 61, 53, 20], ⟨areaIndex (2,4,7), true, (123567/1000000)⟩⟩, ⟨.polynomial 9, [44, 28, 40, 35, 10], ⟨areaIndex (3,5,9), true, (22731/200000)⟩⟩, ⟨.polynomial 10, [55, 29, 48, 38, 17], ⟨areaIndex (4,1,9), true, (117951/1000000)⟩⟩, ⟨.polynomial 11, [53, 66, 50, 67, 52, 9, 27], ⟨areaIndex (5,1,6), true, (182411/1000000)⟩⟩, ⟨.polynomial 12, [51, 9, 48, 10, 50, 67, 28], ⟨areaIndex (1,6,9), true, (2146/15625)⟩⟩, ⟨.polynomial 13, [6, 63, 47, 72, 58, 68, 24], ⟨areaIndex (0,4,6), true, (17301/100000)⟩⟩, ⟨.polynomial 14, [70, 6, 10, 7, 69, 60, 29], ⟨areaIndex (3,5,6), true, (19779/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,6), true, (19779/125000)⟩, ⟨areaIndex (0,4,6), true, (17301/100000)⟩, ⟨areaIndex (1,6,9), true, (2146/15625)⟩, ⟨areaIndex (5,1,6), true, (182411/1000000)⟩, ⟨areaIndex (4,1,9), true, (117951/1000000)⟩, ⟨areaIndex (3,5,9), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (123567/1000000)⟩, ⟨areaIndex (2,4,6), true, (157213/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [46, 6, 35, 8, 45, 60, 25], ⟨areaIndex (3,1,7), true, (184287/1000000)⟩⟩, ⟨.polynomial 16, [2, 54, 38, 76, 68, 55, 25], ⟨areaIndex (0,6,9), true, (114277/1000000)⟩⟩, ⟨.polynomial 17, [56, 49, 4, 10, 53, 51, 22], ⟨areaIndex (3,4,6), true, (27951/200000)⟩⟩, ⟨.polynomial 18, [72, 48, 42, 74, 71, 49, 22], ⟨areaIndex (0,1,7), true, (18223/100000)⟩⟩, ⟨.polynomial 19, [72, 9, 40, 75, 71, 49, 23], ⟨areaIndex (0,7,9), true, (132019/1000000)⟩⟩, ⟨.polynomial 20, [45, 50, 43, 51, 44, 5, 24], ⟨areaIndex (1,6,7), true, (139221/1000000)⟩⟩, ⟨.polynomial 21, [66, 76, 75, 69, 81, 3, 36], ⟨areaIndex (3,1,6), true, (7499/50000)⟩⟩, ⟨.polynomial 22, [15, 42, 67, 52, 16, 49, 25], ⟨areaIndex (2,5,7), true, (58173/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,7), true, (58173/500000)⟩, ⟨areaIndex (3,1,6), true, (7499/50000)⟩, ⟨areaIndex (1,6,7), true, (139221/1000000)⟩, ⟨areaIndex (0,7,9), true, (132019/1000000)⟩, ⟨areaIndex (0,1,7), true, (18223/100000)⟩, ⟨areaIndex (3,4,6), true, (27951/200000)⟩, ⟨areaIndex (0,6,9), true, (114277/1000000)⟩, ⟨areaIndex (3,1,7), true, (184287/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [68, 41, 12, 0, 61, 50, 31], ⟨areaIndex (5,1,7), true, (7431/62500)⟩⟩, ⟨.polynomial 24, [86, 46, 17, 7, 81, 60, 39], ⟨areaIndex (3,6,9), true, (41197/250000)⟩⟩, ⟨.polynomial 25, [18, 42, 70, 54, 19, 46, 28], ⟨areaIndex (2,7,9), true, (58173/500000)⟩⟩, ⟨.polynomial 26, [85, 12, 18], ⟨areaIndex (0,2,4), true, (423223/1000000)⟩⟩, ⟨.polynomial 27, [86, 23, 68], ⟨areaIndex (0,2,5), true, (168469/500000)⟩⟩, ⟨.polynomial 28, [87, 11, 64], ⟨areaIndex (0,2,9), true, (300277/1000000)⟩⟩, ⟨.polynomial 29, [82, 10, 53], ⟨areaIndex (0,4,1), true, (36823/100000)⟩⟩, ⟨.polynomial 30, [83, 10, 51], ⟨areaIndex (0,4,9), true, (318019/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,9), true, (318019/1000000)⟩, ⟨areaIndex (0,4,1), true, (36823/100000)⟩, ⟨areaIndex (0,2,9), true, (300277/1000000)⟩, ⟨areaIndex (0,2,5), true, (168469/500000)⟩, ⟨areaIndex (0,2,4), true, (423223/1000000)⟩, ⟨areaIndex (2,7,9), true, (58173/500000)⟩, ⟨areaIndex (3,6,9), true, (41197/250000)⟩, ⟨areaIndex (5,1,7), true, (7431/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [79, 70, 9], ⟨areaIndex (2,3,1), true, (16799/50000)⟩⟩, ⟨.polynomial 32, [23, 6, 53], ⟨areaIndex (2,4,9), true, (332913/1000000)⟩⟩, ⟨.polynomial 33, [74, 72, 21], ⟨areaIndex (2,5,1), true, (368411/1000000)⟩⟩, ⟨.polynomial 34, [73, 71, 13], ⟨areaIndex (2,1,7), true, (325221/1000000)⟩⟩, ⟨.polynomial 35, [74, 71, 22], ⟨areaIndex (2,1,9), true, (20209/62500)⟩⟩, ⟨.polynomial 36, [6, 49], ⟨areaIndex (0,5,1), true, (119863/1000000)⟩⟩, ⟨.polynomial 37, [99], ⟨areaIndex (2,3,4), true, (279/1000)⟩⟩, ⟨.polynomial 38, [], ⟨areaIndex (0,1,9), false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,1,9), false, (249/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,5,1), true, (119863/1000000)⟩, ⟨areaIndex (2,1,9), true, (20209/62500)⟩, ⟨areaIndex (2,1,7), true, (325221/1000000)⟩, ⟨areaIndex (2,5,1), true, (368411/1000000)⟩, ⟨areaIndex (2,4,9), true, (332913/1000000)⟩, ⟨areaIndex (2,3,1), true, (16799/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [56, 88, 95, 99, 12, 96], ⟨areaIndex (0,5,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [57, 89, 96, 100, 11, 86, 75], ⟨areaIndex (4,1,6), true, (45019/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [58, 90, 97, 101, 95, 33, 75], ⟨areaIndex (4,6,7), true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [59, 91, 98, 102, 12, 10, 75], ⟨areaIndex (4,6,9), true, (298941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [60, 92, 99, 103, 7, 10, 75], ⟨areaIndex (5,1,6), true, (238547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,9, false⟩, [61, 93, 100, 104, 96, 85, 35], ⟨areaIndex (5,6,9), true, (12179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [62, 94, 101, 105, 27, 11, 30], ⟨areaIndex (1,6,7), true, (106677/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,7), true, (106677/500000)⟩, ⟨areaIndex (5,6,9), true, (12179/125000)⟩, ⟨areaIndex (5,1,6), true, (238547/1000000)⟩, ⟨areaIndex (4,6,9), true, (298941/1000000)⟩, ⟨areaIndex (4,6,7), true, (99559/1000000)⟩, ⟨areaIndex (4,1,6), true, (45019/100000)⟩, ⟨areaIndex (0,5,6), true, (163371/1000000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [62, 39, 33, 106, 18, 16], ⟨areaIndex (0,6,9), true, (59077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [63, 40, 34, 107, 110, 10], ⟨areaIndex (2,3,6), true, (101173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [63, 85, 1, 108, 9, 10], ⟨areaIndex (0,1,6), false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [62, 74, 31, 103, 112, 12, 18], ⟨areaIndex (2,3,7), true, (286037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [63, 75, 32, 104, 24, 96], ⟨areaIndex (2,4,7), true, (27597/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [62, 79, 29, 0, 23, 21, 103], ⟨areaIndex (0,7,9), true, (158879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [63, 80, 30, 1, 17, 42, 72], ⟨areaIndex (1,7,9), true, (128253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [63, 12, 93, 46, 63], ⟨areaIndex (2,4,6), false, (66661/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,6), false, (66661/200000)⟩, ⟨areaIndex (1,7,9), true, (128253/1000000)⟩, ⟨areaIndex (0,7,9), true, (158879/1000000)⟩, ⟨areaIndex (2,4,7), true, (27597/200000)⟩, ⟨areaIndex (2,3,7), true, (286037/1000000)⟩, ⟨areaIndex (0,1,6), false, (3262/15625)⟩, ⟨areaIndex (2,3,6), true, (101173/1000000)⟩, ⟨areaIndex (0,6,9), true, (59077/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,5, true⟩, [64, 13, 94, 47, 65, 56], ⟨areaIndex (4,5,6), false, (298133/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [65, 14, 95, 48, 20, 45], ⟨areaIndex (1,6,9), true, (5581/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [66, 81, 22, 5, 19, 91], ⟨areaIndex (3,4,7), true, (48209/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [63, 1, 94, 97, 73, 28, 27], ⟨areaIndex (0,4,6), false, (71229/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 2, 95, 98, 104, 26], ⟨areaIndex (2,4,6), true, (41481/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [65, 3, 96, 99, 22, 94, 92], ⟨areaIndex (3,4,6), true, (9453/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [66, 4, 97, 100, 70, 50], ⟨areaIndex (4,1,6), false, (143549/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [66, 89, 92, 4, 117, 48, 21], ⟨areaIndex (0,6,7), true, (23543/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,6,7), true, (23543/200000)⟩, ⟨areaIndex (4,1,6), false, (143549/250000)⟩, ⟨areaIndex (3,4,6), true, (9453/31250)⟩, ⟨areaIndex (2,4,6), true, (41481/250000)⟩, ⟨areaIndex (0,4,6), false, (71229/200000)⟩, ⟨areaIndex (3,4,7), true, (48209/500000)⟩, ⟨areaIndex (1,6,9), true, (5581/31250)⟩, ⟨areaIndex (4,5,6), false, (298133/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [67, 90, 93, 5, 14, 3, 104], ⟨areaIndex (2,6,7), true, (106103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [68, 91, 94, 6, 39, 20, 18], ⟨areaIndex (6,7,9), true, (70437/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 89, 49, 7, 55, 91, 84], ⟨areaIndex (5,7,9), true, (95191/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 19, 23, 90, 111, 6], ⟨areaIndex (2,4,7), true, (29441/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [5, 20, 24, 91, 75, 31, 103], ⟨areaIndex (2,7,9), false, (63929/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 21, 25, 92, 102, 7], ⟨areaIndex (3,4,7), true, (122583/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [7, 22, 26, 93, 72, 47], ⟨areaIndex (3,1,7), false, (558267/1000000)⟩⟩, ⟨.polynomial 40, [8, 20], ⟨areaIndex (0,4,1), false, (330647/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,1), false, (330647/500000)⟩, ⟨areaIndex (3,1,7), false, (558267/1000000)⟩, ⟨areaIndex (3,4,7), true, (122583/1000000)⟩, ⟨areaIndex (2,7,9), false, (63929/125000)⟩, ⟨areaIndex (2,4,7), true, (29441/200000)⟩, ⟨areaIndex (5,7,9), true, (95191/1000000)⟩, ⟨areaIndex (6,7,9), true, (70437/500000)⟩, ⟨areaIndex (2,6,7), true, (106103/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [116, 76], ⟨areaIndex (2,4,9), true, (24029/62500)⟩⟩, ⟨.polynomial 42, [8, 29], ⟨areaIndex (2,4,1), true, (11133/15625)⟩⟩, ⟨.polynomial 43, [132, 59, 13], ⟨areaIndex (0,2,4), true, (215967/500000)⟩⟩, ⟨.polynomial 44, [133, 33, 115], ⟨areaIndex (0,2,5), true, (349371/1000000)⟩⟩, ⟨.polynomial 45, [134, 12, 11], ⟨areaIndex (0,2,7), true, (158409/500000)⟩⟩, ⟨.polynomial 46, [129, 23, 97], ⟨areaIndex (0,4,9), true, (344879/1000000)⟩⟩, ⟨.polynomial 47, [10, 54, 104], ⟨areaIndex (2,4,5), true, (356551/1000000)⟩⟩, ⟨.polynomial 48, [119, 117, 33], ⟨areaIndex (2,5,1), true, (424547/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,1), true, (424547/1000000)⟩, ⟨areaIndex (2,4,5), true, (356551/1000000)⟩, ⟨areaIndex (0,4,9), true, (344879/1000000)⟩, ⟨areaIndex (0,2,7), true, (158409/500000)⟩, ⟨areaIndex (0,2,5), true, (349371/1000000)⟩, ⟨areaIndex (0,2,4), true, (215967/500000)⟩, ⟨areaIndex (2,4,1), true, (11133/15625)⟩, ⟨areaIndex (2,4,9), true, (24029/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [118, 15, 32], ⟨areaIndex (2,1,7), true, (412457/1000000)⟩⟩, ⟨.polynomial 1, [119, 116, 23], ⟨areaIndex (2,1,9), true, (22787/62500)⟩⟩, ⟨.polynomial 50, [12, 111, 108], ⟨areaIndex (3,4,5), true, (308583/1000000)⟩⟩, ⟨.polynomial 51, [13, 111, 103], ⟨areaIndex (3,4,9), true, (308583/1000000)⟩⟩, ⟨.polynomial 52, [40, 104, 18], ⟨areaIndex (4,6,9), true, (333433/1000000)⟩⟩, ⟨.polynomial 4, [9, 139, 143, 140, 100], ⟨areaIndex (0,5,6), true, (166039/1000000)⟩⟩, ⟨.polynomial 7, [12, 121, 13, 124, 90], ⟨areaIndex (2,4,6), true, (44311/250000)⟩⟩, ⟨.polynomial 8, [12, 110, 139, 13, 15], ⟨areaIndex (2,4,7), true, (160947/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,7), true, (160947/1000000)⟩, ⟨areaIndex (2,4,6), true, (44311/250000)⟩, ⟨areaIndex (0,5,6), true, (166039/1000000)⟩, ⟨areaIndex (4,6,9), true, (333433/1000000)⟩, ⟨areaIndex (3,4,9), true, (308583/1000000)⟩, ⟨areaIndex (3,4,5), true, (308583/1000000)⟩, ⟨areaIndex (2,1,9), true, (22787/62500)⟩, ⟨areaIndex (2,1,7), true, (412457/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [9, 76, 14, 113, 95], ⟨areaIndex (4,5,1), true, (61791/500000)⟩⟩, ⟨.polynomial 54, [10, 107, 9, 114, 89], ⟨areaIndex (2,5,9), true, (63103/500000)⟩⟩, ⟨.polynomial 9, [7, 108, 120, 115, 90], ⟨areaIndex (3,5,9), true, (23687/200000)⟩⟩, ⟨.polynomial 10, [17, 109, 9, 2, 97], ⟨areaIndex (4,1,9), true, (13263/100000)⟩⟩, ⟨.polynomial 55, [150, 30, 146, 5, 91], ⟨areaIndex (0,4,6), true, (180333/1000000)⟩⟩, ⟨.polynomial 55, [151, 31, 147, 6, 33], ⟨areaIndex (2,3,6), true, (62637/500000)⟩⟩, ⟨.polynomial 56, [152, 9, 1, 129, 38], ⟨areaIndex (0,6,9), true, (17919/125000)⟩⟩, ⟨.polynomial 57, [133, 10, 130, 52, 93], ⟨areaIndex (2,4,6), true, (23383/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,6), true, (23383/125000)⟩, ⟨areaIndex (0,6,9), true, (17919/125000)⟩, ⟨areaIndex (2,3,6), true, (62637/500000)⟩, ⟨areaIndex (0,4,6), true, (180333/1000000)⟩, ⟨areaIndex (4,1,9), true, (13263/100000)⟩, ⟨areaIndex (3,5,9), true, (23687/200000)⟩, ⟨areaIndex (2,5,9), true, (63103/500000)⟩, ⟨areaIndex (4,5,1), true, (61791/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [134, 11, 131, 53, 40], ⟨areaIndex (1,6,9), true, (218649/1000000)⟩⟩, ⟨.polynomial 58, [45, 72, 16, 126, 26], ⟨areaIndex (2,5,7), true, (32407/250000)⟩⟩, ⟨.polynomial 59, [59, 12, 15, 156, 19, 152, 38], ⟨areaIndex (2,3,5), true, (303759/1000000)⟩⟩, ⟨.polynomial 13, [60, 148, 132, 157, 25, 153, 39], ⟨areaIndex (2,3,1), true, (369741/1000000)⟩⟩, ⟨.polynomial 13, [61, 149, 133, 158, 26, 154, 110], ⟨areaIndex (0,4,6), true, (1247/6250)⟩⟩, ⟨.polynomial 60, [62, 6, 17, 159, 28, 155, 41], ⟨areaIndex (2,3,9), true, (11731/40000)⟩⟩, ⟨.polynomial 15, [132, 14, 77, 63, 131, 28, 111], ⟨areaIndex (3,1,7), true, (243107/1000000)⟩⟩, ⟨.polynomial 16, [2, 21, 18, 162, 25, 141, 111], ⟨areaIndex (0,6,9), true, (30993/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,6,9), true, (30993/200000)⟩, ⟨areaIndex (3,1,7), true, (243107/1000000)⟩, ⟨areaIndex (2,3,9), true, (11731/40000)⟩, ⟨areaIndex (0,4,6), true, (1247/6250)⟩, ⟨areaIndex (2,3,1), true, (369741/1000000)⟩, ⟨areaIndex (2,3,5), true, (303759/1000000)⟩, ⟨areaIndex (2,5,7), true, (32407/250000)⟩, ⟨areaIndex (1,6,9), true, (218649/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [122, 16, 12, 6, 129, 23, 35], ⟨areaIndex (4,5,1), true, (27577/200000)⟩⟩, ⟨.polynomial 18, [74, 134, 128, 160, 157, 135, 108], ⟨areaIndex (0,1,7), true, (24581/125000)⟩⟩, ⟨.polynomial 21, [32, 160, 75, 12, 165, 44, 120], ⟨areaIndex (3,1,6), true, (203659/1000000)⟩⟩, ⟨.polynomial 62, [31, 130, 9, 76, 30, 2, 115], ⟨areaIndex (0,5,7), true, (17671/125000)⟩⟩, ⟨.polynomial 63, [9, 131, 137, 34, 56, 3, 110], ⟨areaIndex (2,5,7), true, (38207/250000)⟩⟩, ⟨.polynomial 64, [138, 24, 42, 47, 18, 65, 52], ⟨areaIndex (3,7,9), true, (15009/125000)⟩⟩, ⟨.polynomial 23, [36, 43, 18, 1, 28, 136, 117], ⟨areaIndex (5,1,7), true, (17399/125000)⟩⟩, ⟨.polynomial 65, [72, 14, 144, 146, 11, 26, 119], ⟨areaIndex (3,6,9), true, (255287/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,6,9), true, (255287/1000000)⟩, ⟨areaIndex (5,1,7), true, (17399/125000)⟩, ⟨areaIndex (3,7,9), true, (15009/125000)⟩, ⟨areaIndex (2,5,7), true, (38207/250000)⟩, ⟨areaIndex (0,5,7), true, (17671/125000)⟩, ⟨areaIndex (3,1,6), true, (203659/1000000)⟩, ⟨areaIndex (0,1,7), true, (24581/125000)⟩, ⟨areaIndex (4,5,1), true, (27577/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [73, 57, 38, 2, 12, 132, 114], ⟨areaIndex (2,7,9), true, (177663/1000000)⟩⟩, ⟨.polynomial 66, [171, 167, 19], ⟨areaIndex (0,2,3), true, (155637/500000)⟩⟩, ⟨.polynomial 26, [172, 13, 18], ⟨areaIndex (0,2,4), true, (14987/31250)⟩⟩, ⟨.polynomial 27, [173, 29, 155], ⟨areaIndex (0,2,5), true, (352039/1000000)⟩⟩, ⟨.polynomial 28, [174, 12, 151], ⟨areaIndex (0,2,9), true, (68193/200000)⟩⟩, ⟨.polynomial 67, [169, 9, 143], ⟨areaIndex (0,4,5), true, (40921/125000)⟩⟩, ⟨.polynomial 68, [17, 67, 55], ⟨areaIndex (0,4,1), false, (145861/250000)⟩⟩, ⟨.polynomial 29, [171, 13, 142], ⟨areaIndex (0,4,1), true, (47831/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,1), true, (47831/125000)⟩, ⟨areaIndex (0,4,1), false, (145861/250000)⟩, ⟨areaIndex (0,4,5), true, (40921/125000)⟩, ⟨areaIndex (0,2,9), true, (68193/200000)⟩, ⟨areaIndex (0,2,5), true, (352039/1000000)⟩, ⟨areaIndex (0,2,4), true, (14987/31250)⟩, ⟨areaIndex (0,2,3), true, (155637/500000)⟩, ⟨areaIndex (2,7,9), true, (177663/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [26, 158, 13], ⟨areaIndex (2,3,1), true, (421933/1000000)⟩⟩, ⟨.polynomial 69, [33, 12, 147], ⟨areaIndex (2,4,5), true, (16271/40000)⟩⟩, ⟨.polynomial 70, [26, 160, 79], ⟨areaIndex (2,4,1), true, (365127/500000)⟩⟩, ⟨.polynomial 71, [131, 35, 146], ⟨areaIndex (2,1,7), false, (155637/250000)⟩⟩, ⟨.polynomial 32, [36, 11, 144], ⟨areaIndex (2,4,9), true, (43161/100000)⟩⟩, ⟨.polynomial 35, [163, 160, 28], ⟨areaIndex (2,1,9), true, (404649/1000000)⟩⟩, ⟨.polynomial 72, [56, 23, 149], ⟨areaIndex (3,4,1), true, (45869/100000)⟩⟩, ⟨.polynomial 73, [57, 17, 147], ⟨areaIndex (3,4,9), true, (67131/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,9), true, (67131/200000)⟩, ⟨areaIndex (3,4,1), true, (45869/100000)⟩, ⟨areaIndex (2,1,9), true, (404649/1000000)⟩, ⟨areaIndex (2,4,9), true, (43161/100000)⟩, ⟨areaIndex (2,1,7), false, (155637/250000)⟩, ⟨areaIndex (2,4,1), true, (365127/500000)⟩, ⟨areaIndex (2,4,5), true, (16271/40000)⟩, ⟨areaIndex (2,3,1), true, (421933/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [10, 9], ⟨areaIndex (4,5,1), true, (140661/1000000)⟩⟩, ⟨.polynomial 36, [9, 141], ⟨areaIndex (0,5,1), true, (31139/250000)⟩⟩, ⟨.polynomial 75, [4, 6], ⟨areaIndex (1,7,9), true, (158399/1000000)⟩⟩, ⟨.polynomial 37, [17], ⟨areaIndex (2,3,4), true, (155637/500000)⟩⟩, ⟨.polynomial 76, [3], ⟨areaIndex (3,4,1), false, (859339/1000000)⟩⟩, ⟨.polynomial 76, [6], ⟨areaIndex (4,5,1), false, (54131/100000)⟩⟩, ⟨.polynomial 77, [51], ⟨areaIndex (3,5,1), false, (691417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [150, 41, 189, 193, 19, 190], ⟨areaIndex (0,5,6), true, (166611/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,6), true, (166611/1000000)⟩, ⟨areaIndex (3,5,1), false, (691417/1000000)⟩, ⟨areaIndex (4,5,1), false, (54131/100000)⟩, ⟨areaIndex (3,4,1), false, (859339/1000000)⟩, ⟨areaIndex (2,3,4), true, (155637/500000)⟩, ⟨areaIndex (1,7,9), true, (158399/1000000)⟩, ⟨areaIndex (0,5,1), true, (31139/250000)⟩, ⟨areaIndex (4,5,1), true, (140661/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [151, 42, 190, 194, 16, 13, 9], ⟨areaIndex (4,1,6), true, (236777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [152, 43, 191, 195, 189, 49, 67], ⟨areaIndex (4,6,7), true, (113927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [153, 44, 192, 196, 60, 13, 10], ⟨areaIndex (4,6,9), true, (358911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [154, 45, 193, 197, 9, 59, 169], ⟨areaIndex (5,1,6), true, (31659/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [155, 46, 194, 198, 34, 59, 37], ⟨areaIndex (1,6,7), true, (10117/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [22, 164, 35, 193, 27, 9, 20], ⟨areaIndex (2,3,7), true, (20557/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [23, 165, 36, 194, 27, 19], ⟨areaIndex (2,4,7), true, (96423/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [24, 166, 37, 195, 202, 151], ⟨areaIndex (2,1,7), false, (582247/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,1,7), false, (582247/1000000)⟩, ⟨areaIndex (2,4,7), true, (96423/500000)⟩, ⟨areaIndex (2,3,7), true, (20557/62500)⟩, ⟨areaIndex (1,6,7), true, (10117/40000)⟩, ⟨areaIndex (5,1,6), true, (31659/125000)⟩, ⟨areaIndex (4,6,9), true, (358911/1000000)⟩, ⟨areaIndex (4,6,7), true, (113927/1000000)⟩, ⟨areaIndex (4,1,6), true, (236777/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [152, 7, 182, 48, 152], ⟨areaIndex (2,4,6), false, (309941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [153, 8, 183, 49, 23, 151], ⟨areaIndex (2,5,6), false, (126819/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [154, 9, 184, 50, 56, 171, 164], ⟨areaIndex (5,6,9), true, (5547/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [155, 10, 185, 51, 21, 55], ⟨areaIndex (1,6,9), true, (232697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [156, 171, 67, 5, 16, 21], ⟨areaIndex (3,4,7), true, (33487/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [157, 172, 68, 6, 59, 174, 167], ⟨areaIndex (5,7,9), true, (96523/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [6, 9, 85, 188, 29, 8], ⟨areaIndex (2,3,6), true, (8089/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [155, 3, 186, 189, 165, 31, 73], ⟨areaIndex (0,4,6), false, (13979/40000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,6), false, (13979/40000)⟩, ⟨areaIndex (2,3,6), true, (8089/62500)⟩, ⟨areaIndex (5,7,9), true, (96523/1000000)⟩, ⟨areaIndex (3,4,7), true, (33487/250000)⟩, ⟨areaIndex (1,6,9), true, (232697/1000000)⟩, ⟨areaIndex (5,6,9), true, (5547/50000)⟩, ⟨areaIndex (2,5,6), false, (126819/500000)⟩, ⟨areaIndex (2,4,6), false, (309941/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [156, 4, 187, 190, 29, 27], ⟨areaIndex (2,4,6), true, (11733/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [157, 5, 188, 191, 21, 26, 25], ⟨areaIndex (3,4,6), true, (42379/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [158, 6, 189, 192, 162, 62], ⟨areaIndex (4,1,6), false, (22873/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [158, 181, 184, 6, 41, 40, 39], ⟨areaIndex (0,2,7), true, (69591/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [159, 182, 185, 7, 35, 33, 76], ⟨areaIndex (2,1,7), true, (236179/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [160, 183, 186, 8, 6, 4, 197], ⟨areaIndex (2,6,7), true, (11419/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [161, 184, 187, 9, 56, 33, 68], ⟨areaIndex (2,7,9), true, (101273/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [162, 185, 188, 10, 52, 22, 19], ⟨areaIndex (1,6,7), true, (258813/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (258813/1000000)⟩, ⟨areaIndex (2,7,9), true, (101273/500000)⟩, ⟨areaIndex (2,6,7), true, (11419/100000)⟩, ⟨areaIndex (2,1,7), true, (236179/500000)⟩, ⟨areaIndex (0,2,7), true, (69591/200000)⟩, ⟨areaIndex (4,1,6), false, (22873/40000)⟩, ⟨areaIndex (3,4,6), true, (42379/125000)⟩, ⟨areaIndex (2,4,6), true, (11733/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [163, 186, 189, 11, 48, 21, 13], ⟨areaIndex (6,7,9), true, (174329/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [6, 1, 23, 184, 170, 81, 201], ⟨areaIndex (2,5,7), false, (1703/5000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 2, 24, 185, 169, 36, 197], ⟨areaIndex (2,7,9), false, (463571/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 25, 186, 36, 9], ⟨areaIndex (3,4,7), true, (5861/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [9, 4, 26, 187, 31, 57], ⟨areaIndex (3,1,7), false, (515247/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 5, 27, 188, 10], ⟨areaIndex (1,6,7), false, (182449/500000)⟩⟩, ⟨.polynomial 43, [224, 65, 13], ⟨areaIndex (0,2,4), true, (60031/125000)⟩⟩, ⟨.polynomial 44, [225, 31, 207], ⟨areaIndex (0,2,5), true, (352611/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,2,5), true, (352611/1000000)⟩, ⟨areaIndex (0,2,4), true, (60031/125000)⟩, ⟨areaIndex (1,6,7), false, (182449/500000)⟩, ⟨areaIndex (3,1,7), false, (515247/1000000)⟩, ⟨areaIndex (3,4,7), true, (5861/40000)⟩, ⟨areaIndex (2,7,9), false, (463571/1000000)⟩, ⟨areaIndex (2,5,7), false, (1703/5000)⟩, ⟨areaIndex (6,7,9), true, (174329/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 78, [17, 206, 61], ⟨areaIndex (2,3,1), true, (426083/1000000)⟩⟩, ⟨.polynomial 47, [26, 60, 195], ⟨areaIndex (2,4,5), true, (219337/500000)⟩⟩, ⟨.polynomial 79, [27, 13, 193], ⟨areaIndex (2,4,1), true, (189551/250000)⟩⟩, ⟨.polynomial 79, [179, 14, 194], ⟨areaIndex (2,4,7), false, (311137/1000000)⟩⟩, ⟨.polynomial 80, [29, 13, 192], ⟨areaIndex (2,4,9), true, (61049/125000)⟩⟩, ⟨.polynomial 48, [213, 211, 33], ⟨areaIndex (2,5,1), true, (54909/125000)⟩⟩, ⟨.polynomial 81, [10, 71, 197], ⟨areaIndex (3,4,1), true, (60329/125000)⟩⟩, ⟨.polynomial 52, [37, 195, 14], ⟨areaIndex (4,6,9), true, (47657/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,6,9), true, (47657/125000)⟩, ⟨areaIndex (3,4,1), true, (60329/125000)⟩, ⟨areaIndex (2,5,1), true, (54909/125000)⟩, ⟨areaIndex (2,4,9), true, (61049/125000)⟩, ⟨areaIndex (2,4,7), false, (311137/1000000)⟩, ⟨areaIndex (2,4,1), true, (189551/250000)⟩, ⟨areaIndex (2,4,5), true, (219337/500000)⟩, ⟨areaIndex (2,3,1), true, (426083/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 82, [44, 2, 7, 6, 184], ⟨areaIndex (2,3,5), true, (1477/4000)⟩⟩, ⟨.polynomial 7, [6, 212, 4, 215, 181], ⟨areaIndex (2,4,6), true, (201419/1000000)⟩⟩, ⟨.polynomial 8, [11, 201, 230, 7, 59], ⟨areaIndex (2,4,7), true, (197407/1000000)⟩⟩, ⟨.polynomial 53, [9, 87, 8, 204, 186], ⟨areaIndex (4,5,1), true, (36707/250000)⟩⟩, ⟨.polynomial 83, [5, 42, 26, 203, 25], ⟨areaIndex (3,4,7), true, (30259/200000)⟩⟩, ⟨.polynomial 84, [4, 31, 91, 210, 19], ⟨areaIndex (3,5,9), true, (69551/500000)⟩⟩, ⟨.polynomial 54, [12, 200, 8, 207, 48], ⟨areaIndex (2,5,9), true, (30167/200000)⟩⟩, ⟨.polynomial 55, [241, 29, 237, 5, 31], ⟨areaIndex (2,3,6), true, (143821/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,6), true, (143821/1000000)⟩, ⟨areaIndex (2,5,9), true, (30167/200000)⟩, ⟨areaIndex (3,5,9), true, (69551/500000)⟩, ⟨areaIndex (3,4,7), true, (30259/200000)⟩, ⟨areaIndex (4,5,1), true, (36707/250000)⟩, ⟨areaIndex (2,4,7), true, (197407/1000000)⟩, ⟨areaIndex (2,4,6), true, (201419/1000000)⟩, ⟨areaIndex (2,3,5), true, (1477/4000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [222, 8, 219, 47, 182], ⟨areaIndex (2,4,6), true, (102029/500000)⟩⟩, ⟨.polynomial 57, [223, 9, 220, 48, 40], ⟨areaIndex (1,6,9), true, (256491/1000000)⟩⟩, ⟨.polynomial 85, [30, 209, 238, 29, 14], ⟨areaIndex (0,1,7), true, (122597/500000)⟩⟩, ⟨.polynomial 58, [45, 76, 30, 216, 22], ⟨areaIndex (2,5,7), true, (174113/1000000)⟩⟩, ⟨.polynomial 58, [26, 23, 31, 217, 46], ⟨areaIndex (5,1,7), false, (199999/500000)⟩⟩, ⟨.polynomial 86, [47, 39, 30, 218, 27], ⟨areaIndex (3,7,9), true, (29703/200000)⟩⟩, ⟨.polynomial 87, [48, 59, 33, 0, 25], ⟨areaIndex (2,7,9), true, (237267/1000000)⟩⟩, ⟨.polynomial 88, [3, 60, 34, 41, 28], ⟨areaIndex (5,1,7), true, (31569/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,1,7), true, (31569/200000)⟩, ⟨areaIndex (2,7,9), true, (237267/1000000)⟩, ⟨areaIndex (3,7,9), true, (29703/200000)⟩, ⟨areaIndex (5,1,7), false, (199999/500000)⟩, ⟨areaIndex (2,5,7), true, (174113/1000000)⟩, ⟨areaIndex (0,1,7), true, (122597/500000)⟩, ⟨areaIndex (1,6,9), true, (256491/1000000)⟩, ⟨areaIndex (2,4,6), true, (102029/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 89, [215, 31, 54, 61, 26], ⟨areaIndex (4,7,9), true, (18777/200000)⟩⟩, ⟨.polynomial 13, [61, 242, 18, 251, 22, 247, 203], ⟨areaIndex (0,4,6), true, (218709/1000000)⟩⟩, ⟨.polynomial 15, [224, 15, 2, 62, 223, 23, 203], ⟨areaIndex (3,1,7), true, (36853/125000)⟩⟩, ⟨.polynomial 90, [224, 22, 45, 63, 13, 16, 204], ⟨areaIndex (3,7,9), true, (149167/1000000)⟩⟩, ⟨.polynomial 91, [226, 231, 214, 12, 14, 234, 197], ⟨areaIndex (2,5,6), true, (95337/1000000)⟩⟩, ⟨.polynomial 92, [17, 232, 215, 12, 222, 235, 51], ⟨areaIndex (4,1,9), true, (162757/1000000)⟩⟩, ⟨.polynomial 61, [216, 19, 0, 10, 223, 41, 35], ⟨areaIndex (4,5,1), true, (39099/200000)⟩⟩, ⟨.polynomial 21, [28, 253, 79, 15, 258, 45, 213], ⟨areaIndex (3,1,6), true, (113823/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,1,6), true, (113823/500000)⟩, ⟨areaIndex (4,5,1), true, (39099/200000)⟩, ⟨areaIndex (4,1,9), true, (162757/1000000)⟩, ⟨areaIndex (2,5,6), true, (95337/1000000)⟩, ⟨areaIndex (3,7,9), true, (149167/1000000)⟩, ⟨areaIndex (3,1,7), true, (36853/125000)⟩, ⟨areaIndex (0,4,6), true, (218709/1000000)⟩, ⟨areaIndex (4,7,9), true, (18777/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [32, 223, 12, 80, 44, 1, 208], ⟨areaIndex (0,5,7), true, (95517/500000)⟩⟩, ⟨.polynomial 93, [45, 3, 10, 81, 84, 224, 209], ⟨areaIndex (0,7,9), true, (51093/250000)⟩⟩, ⟨.polynomial 63, [25, 225, 231, 31, 60, 3, 69], ⟨areaIndex (2,5,7), true, (196841/1000000)⟩⟩, ⟨.polynomial 94, [232, 241, 0, 3, 61, 63, 37], ⟨areaIndex (2,3,5), true, (187399/500000)⟩⟩, ⟨.polynomial 95, [62, 18, 8, 242, 13, 4, 38], ⟨areaIndex (2,3,9), true, (83447/200000)⟩⟩, ⟨.polynomial 96, [1, 74, 31, 9, 36, 55, 70], ⟨areaIndex (2,7,9), true, (120057/500000)⟩⟩, ⟨.polynomial 66, [264, 260, 22], ⟨areaIndex (0,2,3), true, (329821/1000000)⟩⟩, ⟨.polynomial 26, [265, 13, 22], ⟨areaIndex (0,2,4), true, (515767/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,2,4), true, (515767/1000000)⟩, ⟨areaIndex (0,2,3), true, (329821/1000000)⟩, ⟨areaIndex (2,7,9), true, (120057/500000)⟩, ⟨areaIndex (2,3,9), true, (83447/200000)⟩, ⟨areaIndex (2,3,5), true, (187399/500000)⟩, ⟨areaIndex (2,5,7), true, (196841/1000000)⟩, ⟨areaIndex (0,7,9), true, (51093/250000)⟩, ⟨areaIndex (0,5,7), true, (95517/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 67, [260, 7, 234], ⟨areaIndex (0,4,5), true, (188517/500000)⟩⟩, ⟨.polynomial 68, [15, 158, 54], ⟨areaIndex (0,4,1), false, (140471/250000)⟩⟩, ⟨.polynomial 29, [262, 23, 233], ⟨areaIndex (0,4,1), true, (215597/500000)⟩⟩, ⟨.polynomial 30, [263, 9, 18], ⟨areaIndex (0,4,9), true, (391257/1000000)⟩⟩, ⟨.polynomial 31, [28, 250, 12], ⟨areaIndex (2,3,1), true, (464467/1000000)⟩⟩, ⟨.polynomial 69, [34, 10, 239], ⟨areaIndex (2,4,5), true, (30453/62500)⟩⟩, ⟨.polynomial 70, [29, 252, 77], ⟨areaIndex (2,4,1), true, (192653/250000)⟩⟩, ⟨.polynomial 32, [36, 9, 22], ⟨areaIndex (2,4,9), true, (265703/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,4,9), true, (265703/500000)⟩, ⟨areaIndex (2,4,1), true, (192653/250000)⟩, ⟨areaIndex (2,4,5), true, (30453/62500)⟩, ⟨areaIndex (2,3,1), true, (464467/1000000)⟩, ⟨areaIndex (0,4,9), true, (391257/1000000)⟩, ⟨areaIndex (0,4,1), true, (215597/500000)⟩, ⟨areaIndex (0,4,1), false, (140471/250000)⟩, ⟨areaIndex (0,4,5), true, (188517/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 33, [19, 254, 76], ⟨areaIndex (2,5,1), true, (441609/1000000)⟩⟩, ⟨.polynomial 97, [14, 73, 28], ⟨areaIndex (2,5,1), false, (196351/250000)⟩⟩, ⟨.polynomial 35, [256, 253, 32], ⟨areaIndex (2,1,9), true, (442491/1000000)⟩⟩, ⟨.polynomial 98, [38, 248, 245], ⟨areaIndex (3,4,5), true, (67459/200000)⟩⟩, ⟨.polynomial 72, [39, 25, 243], ⟨areaIndex (3,4,1), true, (539119/1000000)⟩⟩, ⟨.polynomial 73, [40, 25, 28], ⟨areaIndex (3,4,9), true, (394347/1000000)⟩⟩, ⟨.polynomial 37, [15], ⟨areaIndex (2,3,4), true, (329821/1000000)⟩⟩, ⟨.polynomial 76, [24], ⟨areaIndex (3,4,1), false, (160901/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,1), false, (160901/200000)⟩, ⟨areaIndex (2,3,4), true, (329821/1000000)⟩, ⟨areaIndex (3,4,9), true, (394347/1000000)⟩, ⟨areaIndex (3,4,1), true, (539119/1000000)⟩, ⟨areaIndex (3,4,5), true, (67459/200000)⟩, ⟨areaIndex (2,1,9), true, (442491/1000000)⟩, ⟨areaIndex (2,5,1), false, (196351/250000)⟩, ⟨areaIndex (2,5,1), true, (441609/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 76, [3], ⟨areaIndex (4,5,1), false, (460881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [240, 41, 279, 283, 16, 11, 5], ⟨areaIndex (4,5,6), true, (191329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [241, 42, 280, 284, 15, 11, 5], ⟨areaIndex (4,1,6), true, (32949/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [242, 43, 281, 285, 279, 48, 46], ⟨areaIndex (4,6,7), true, (15989/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [243, 44, 282, 286, 16, 12, 6], ⟨areaIndex (4,6,9), true, (421993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [244, 45, 283, 287, 42, 72, 34], ⟨areaIndex (1,6,7), true, (76147/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [20, 253, 43, 282, 23, 7, 17], ⟨areaIndex (2,3,7), true, (176053/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [21, 254, 44, 283, 23, 16], ⟨areaIndex (2,4,7), true, (106457/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,4,7), true, (106457/500000)⟩, ⟨areaIndex (2,3,7), true, (176053/500000)⟩, ⟨areaIndex (1,6,7), true, (76147/250000)⟩, ⟨areaIndex (4,6,9), true, (421993/1000000)⟩, ⟨areaIndex (4,6,7), true, (15989/125000)⟩, ⟨areaIndex (4,1,6), true, (32949/62500)⟩, ⟨areaIndex (4,5,6), true, (191329/500000)⟩, ⟨areaIndex (4,5,1), false, (460881/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [240, 5, 270, 47, 240], ⟨areaIndex (2,4,6), false, (256311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [241, 6, 271, 48, 241], ⟨areaIndex (2,1,6), false, (145253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [242, 7, 272, 49, 15, 36], ⟨areaIndex (1,6,9), true, (283413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [243, 258, 78, 3, 243], ⟨areaIndex (2,1,7), false, (570581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [244, 259, 79, 4, 13, 15], ⟨areaIndex (3,4,7), true, (33191/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [245, 260, 80, 5, 23, 38], ⟨areaIndex (4,5,7), true, (99187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [246, 261, 81, 6, 55, 263, 256], ⟨areaIndex (5,7,9), true, (1549/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [3, 9, 81, 277, 26, 8], ⟨areaIndex (2,3,6), true, (150343/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,6), true, (150343/1000000)⟩, ⟨areaIndex (5,7,9), true, (1549/15625)⟩, ⟨areaIndex (4,5,7), true, (99187/1000000)⟩, ⟨areaIndex (3,4,7), true, (33191/200000)⟩, ⟨areaIndex (2,1,7), false, (570581/1000000)⟩, ⟨areaIndex (1,6,9), true, (283413/1000000)⟩, ⟨areaIndex (2,1,6), false, (145253/1000000)⟩, ⟨areaIndex (2,4,6), false, (256311/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [244, 5, 275, 278, 25, 24], ⟨areaIndex (2,4,6), true, (105187/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [245, 6, 276, 279, 24, 58], ⟨areaIndex (2,5,6), true, (23931/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [246, 7, 277, 280, 250, 44], ⟨areaIndex (4,1,6), false, (566957/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [247, 8, 278, 281, 25, 261], ⟨areaIndex (5,1,6), false, (258287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [247, 6, 273, 7, 4, 3, 2], ⟨areaIndex (2,6,7), true, (6183/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [248, 7, 274, 8, 40, 29, 62], ⟨areaIndex (2,7,9), true, (258233/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [3, 16, 18, 269, 255, 29, 4], ⟨areaIndex (2,5,7), false, (305811/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [4, 17, 19, 270, 255, 13], ⟨areaIndex (2,1,7), false, (558799/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,1,7), false, (558799/1000000)⟩, ⟨areaIndex (2,5,7), false, (305811/1000000)⟩, ⟨areaIndex (2,7,9), true, (258233/1000000)⟩, ⟨areaIndex (2,6,7), true, (6183/50000)⟩, ⟨areaIndex (5,1,6), false, (258287/500000)⟩, ⟨areaIndex (4,1,6), false, (566957/1000000)⟩, ⟨areaIndex (2,5,6), true, (23931/250000)⟩, ⟨areaIndex (2,4,6), true, (105187/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [5, 18, 20, 271, 15, 286], ⟨areaIndex (2,6,7), false, (135459/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [6, 19, 21, 272, 25, 49], ⟨areaIndex (3,1,7), false, (113423/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [7, 20, 22, 273, 51, 24], ⟨areaIndex (4,5,7), true, (53437/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [8, 21, 23, 274, 53, 22], ⟨areaIndex (4,7,9), true, (5297/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, true⟩, [9, 22, 24, 275, 27, 8], ⟨areaIndex (5,1,7), false, (370109/1000000)⟩⟩, ⟨.polynomial 99, [5, 0], ⟨areaIndex (2,5,1), false, (391753/500000)⟩⟩, ⟨.polynomial 47, [22, 51, 3], ⟨areaIndex (2,4,5), true, (516629/1000000)⟩⟩, ⟨.polynomial 100, [14, 293, 28], ⟨areaIndex (2,4,1), true, (415279/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,1), true, (415279/500000)⟩, ⟨areaIndex (2,4,5), true, (516629/1000000)⟩, ⟨areaIndex (2,5,1), false, (391753/500000)⟩, ⟨areaIndex (5,1,7), false, (370109/1000000)⟩, ⟨areaIndex (4,7,9), true, (5297/50000)⟩, ⟨areaIndex (4,5,7), true, (53437/500000)⟩, ⟨areaIndex (3,1,7), false, (113423/250000)⟩, ⟨areaIndex (2,6,7), false, (135459/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 80, [24, 10, 4], ⟨areaIndex (2,4,9), true, (577087/1000000)⟩⟩, ⟨.polynomial 49, [295, 12, 27], ⟨areaIndex (2,1,7), true, (16289/31250)⟩⟩, ⟨.polynomial 7, [2, 293, 1, 296, 262], ⟨areaIndex (2,4,6), true, (227441/1000000)⟩⟩, ⟨.polynomial 7, [26, 263, 3, 294, 297], ⟨areaIndex (2,4,9), false, (151153/200000)⟩⟩, ⟨.polynomial 101, [0, 11, 28, 295, 1], ⟨areaIndex (2,7,9), false, (181529/500000)⟩⟩, ⟨.polynomial 102, [19, 3, 58, 299, 12], ⟨areaIndex (2,5,1), true, (503489/1000000)⟩⟩, ⟨.polynomial 102, [8, 13, 59, 300, 4], ⟨areaIndex (2,5,6), false, (84247/500000)⟩⟩, ⟨.polynomial 103, [0, 2, 60, 298, 18], ⟨areaIndex (2,5,9), false, (86663/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,9), false, (86663/250000)⟩, ⟨areaIndex (2,5,6), false, (84247/500000)⟩, ⟨areaIndex (2,5,1), true, (503489/1000000)⟩, ⟨areaIndex (2,7,9), false, (181529/500000)⟩, ⟨areaIndex (2,4,9), false, (151153/200000)⟩, ⟨areaIndex (2,4,6), true, (227441/1000000)⟩, ⟨areaIndex (2,1,7), true, (16289/31250)⟩, ⟨areaIndex (2,4,9), true, (577087/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 104, [302, 18, 6, 299, 15], ⟨areaIndex (2,1,9), true, (133789/250000)⟩⟩, ⟨.polynomial 104, [269, 16, 7, 300, 303], ⟨areaIndex (2,7,9), false, (63423/200000)⟩⟩, ⟨.polynomial 54, [11, 284, 4, 291, 2], ⟨areaIndex (4,5,1), true, (273677/1000000)⟩⟩, ⟨.polynomial 10, [11, 285, 2, 0, 13], ⟨areaIndex (4,1,9), true, (285513/1000000)⟩⟩, ⟨.polynomial 105, [10, 0, 3, 291, 276], ⟨areaIndex (1,7,9), true, (14161/62500)⟩⟩, ⟨.polynomial 86, [38, 30, 23, 298, 22], ⟨areaIndex (3,7,9), true, (96337/500000)⟩⟩, ⟨.polynomial 87, [39, 1, 12, 0, 20], ⟨areaIndex (2,7,9), true, (397207/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,7,9), true, (397207/1000000)⟩, ⟨areaIndex (3,7,9), true, (96337/500000)⟩, ⟨areaIndex (1,7,9), true, (14161/62500)⟩, ⟨areaIndex (4,1,9), true, (285513/1000000)⟩, ⟨areaIndex (4,5,1), true, (273677/1000000)⟩, ⟨areaIndex (2,7,9), false, (63423/200000)⟩, ⟨areaIndex (2,1,9), true, (133789/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  exact false_of_endpoints (index := areaIndex (2,7,9))
    (l := 0) (u := 5) (low := (397207/1000000)) (high := (63423/200000))
    hstate33 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmmm
