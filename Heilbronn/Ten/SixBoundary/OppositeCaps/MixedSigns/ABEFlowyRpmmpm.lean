module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/EF route rpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmpm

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

def seeds : List Endpoint := [⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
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
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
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
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 1 6 2 4 5 9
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
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.supportPent (3,7,5,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C109

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause]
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
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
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
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,5,6,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel false (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 57, 52], ⟨areaIndex (2,3,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [61, 51, 59, 55, 14], ⟨areaIndex (0,3,1), true, (9167/62500)⟩⟩, ⟨.polynomial 2, [62, 51, 58, 56, 15], ⟨areaIndex (0,3,7), true, (8699/62500)⟩⟩, ⟨.polynomial 3, [63, 44, 62, 48, 16], ⟨areaIndex (2,3,5), true, (150417/1000000)⟩⟩, ⟨.polynomial 4, [64, 44, 62, 49, 12], ⟨areaIndex (0,2,4), true, (153241/500000)⟩⟩, ⟨.polynomial 4, [65, 45, 63, 50, 18], ⟨areaIndex (2,3,1), true, (9161/31250)⟩⟩, ⟨.polynomial 5, [66, 45, 1, 48, 18], ⟨areaIndex (2,3,4), true, (94599/1000000)⟩⟩, ⟨.polynomial 6, [67, 45, 62, 0, 20], ⟨areaIndex (2,3,9), true, (293367/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,9), true, (293367/1000000)⟩, ⟨areaIndex (2,3,4), true, (94599/1000000)⟩, ⟨areaIndex (2,3,1), true, (9161/31250)⟩, ⟨areaIndex (0,2,4), true, (153241/500000)⟩, ⟨areaIndex (2,3,5), true, (150417/1000000)⟩, ⟨areaIndex (0,3,7), true, (8699/62500)⟩, ⟨areaIndex (0,3,1), true, (9167/62500)⟩, ⟨areaIndex (2,3,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [3, 40, 66, 46, 14], ⟨areaIndex (0,2,9), true, (21231/200000)⟩⟩, ⟨.polynomial 8, [3, 48, 51, 49, 11], ⟨areaIndex (2,3,4), true, (109379/1000000)⟩⟩, ⟨.polynomial 9, [51, 40, 48, 46, 13], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [6, 31, 60, 51, 21], ⟨areaIndex (2,4,7), true, (123567/1000000)⟩⟩, ⟨.polynomial 11, [65, 34, 63, 36, 13], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 12, [9, 34, 48, 41, 20], ⟨areaIndex (3,5,9), true, (66543/500000)⟩⟩, ⟨.polynomial 13, [72, 33, 60, 54, 24], ⟨areaIndex (2,1,9), true, (243/2500)⟩⟩, ⟨.polynomial 14, [53, 31, 0, 36, 18], ⟨areaIndex (4,1,9), true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,9), true, (97719/1000000)⟩, ⟨areaIndex (2,1,9), true, (243/2500)⟩, ⟨areaIndex (3,5,9), true, (66543/500000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (123567/1000000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (109379/1000000)⟩, ⟨areaIndex (0,2,9), true, (21231/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [0, 76, 1, 70, 54, 14, 22], ⟨areaIndex (0,3,9), true, (87549/500000)⟩⟩, ⟨.polynomial 16, [54, 69, 51, 70, 53, 15, 31], ⟨areaIndex (5,1,6), true, (182411/1000000)⟩⟩, ⟨.polynomial 17, [54, 1, 48, 71, 53, 70, 32], ⟨areaIndex (5,6,9), true, (188511/1000000)⟩⟩, ⟨.polynomial 18, [50, 2, 48, 71, 49, 16, 33], ⟨areaIndex (6,7,9), true, (63653/500000)⟩⟩, ⟨.polynomial 19, [10, 67, 47, 77, 60, 72, 28], ⟨areaIndex (0,4,6), true, (17301/100000)⟩⟩, ⟨.polynomial 20, [46, 9, 38, 11, 45, 61, 28], ⟨areaIndex (3,1,7), true, (184287/1000000)⟩⟩, ⟨.polynomial 21, [4, 12, 56, 50, 58, 49, 26], ⟨areaIndex (3,4,6), true, (101711/1000000)⟩⟩, ⟨.polynomial 22, [73, 47, 43, 76, 72, 48, 24], ⟨areaIndex (0,1,7), true, (18223/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,1,7), true, (18223/100000)⟩, ⟨areaIndex (3,4,6), true, (101711/1000000)⟩, ⟨areaIndex (3,1,7), true, (184287/1000000)⟩, ⟨areaIndex (0,4,6), true, (17301/100000)⟩, ⟨areaIndex (6,7,9), true, (63653/500000)⟩, ⟨areaIndex (5,6,9), true, (188511/1000000)⟩, ⟨areaIndex (5,1,6), true, (182411/1000000)⟩, ⟨areaIndex (0,3,9), true, (87549/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 10, 42, 77, 72, 48, 25], ⟨areaIndex (0,7,9), true, (67579/500000)⟩⟩, ⟨.polynomial 24, [65, 77, 75, 69, 83, 2, 38], ⟨areaIndex (3,1,6), true, (36213/250000)⟩⟩, ⟨.polynomial 25, [64, 78, 74, 70, 17, 3, 39], ⟨areaIndex (3,6,9), true, (146791/1000000)⟩⟩, ⟨.polynomial 26, [48, 70, 62, 53, 65, 51, 34], ⟨areaIndex (3,7,9), true, (71839/500000)⟩⟩, ⟨.polynomial 27, [18, 43, 66, 52, 20, 50, 28], ⟨areaIndex (2,5,7), true, (60761/500000)⟩⟩, ⟨.polynomial 28, [73, 5, 81, 62, 86, 7, 43], ⟨areaIndex (1,6,7), true, (69257/500000)⟩⟩, ⟨.polynomial 29, [87, 9, 19], ⟨areaIndex (0,2,4), true, (386183/1000000)⟩⟩, ⟨.polynomial 30, [80, 18, 53], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,2,4), true, (386183/1000000)⟩, ⟨areaIndex (1,6,7), true, (69257/500000)⟩, ⟨areaIndex (2,5,7), true, (60761/500000)⟩, ⟨areaIndex (3,7,9), true, (71839/500000)⟩, ⟨areaIndex (3,6,9), true, (146791/1000000)⟩, ⟨areaIndex (3,1,6), true, (36213/250000)⟩, ⟨areaIndex (0,7,9), true, (67579/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [81, 8, 52], ⟨areaIndex (0,4,1), true, (36823/100000)⟩⟩, ⟨.polynomial 32, [82, 8, 51], ⟨areaIndex (0,4,9), true, (160579/500000)⟩⟩, ⟨.polynomial 33, [78, 68, 8], ⟨areaIndex (2,3,1), true, (82713/250000)⟩⟩, ⟨.polynomial 34, [79, 65, 8], ⟨areaIndex (2,3,9), true, (332791/1000000)⟩⟩, ⟨.polynomial 35, [24, 7, 58], ⟨areaIndex (2,4,5), true, (338089/1000000)⟩⟩, ⟨.polynomial 36, [73, 71, 19], ⟨areaIndex (2,5,1), true, (368411/1000000)⟩⟩, ⟨.polynomial 37, [74, 68, 19], ⟨areaIndex (2,5,9), true, (374511/1000000)⟩⟩, ⟨.polynomial 38, [73, 70, 9], ⟨areaIndex (2,1,7), true, (162257/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,7), true, (162257/500000)⟩, ⟨areaIndex (2,5,9), true, (374511/1000000)⟩, ⟨areaIndex (2,5,1), true, (368411/1000000)⟩, ⟨areaIndex (2,4,5), true, (338089/1000000)⟩, ⟨areaIndex (2,3,9), true, (332791/1000000)⟩, ⟨areaIndex (2,3,1), true, (82713/250000)⟩, ⟨areaIndex (0,4,9), true, (160579/500000)⟩, ⟨areaIndex (0,4,1), true, (36823/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [71, 70, 20], ⟨areaIndex (2,7,9), true, (156653/500000)⟩⟩, ⟨.polynomial 40, [67, 13, 59], ⟨areaIndex (3,4,9), true, (164839/500000)⟩⟩, ⟨.polynomial 41, [9, 53], ⟨areaIndex (0,5,1), true, (119863/1000000)⟩⟩, ⟨.polynomial 42, [103], ⟨areaIndex (2,3,4), true, (279/1000)⟩⟩, ⟨.polynomial 43, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.polynomial 44, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [60, 90, 98, 103, 14, 9, 74], ⟨areaIndex (4,5,6), true, (296111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [61, 91, 99, 104, 14, 87, 74], ⟨areaIndex (4,1,6), true, (45019/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,1,6), true, (45019/100000)⟩, ⟨areaIndex (4,5,6), true, (296111/1000000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,5,1), true, (119863/1000000)⟩, ⟨areaIndex (3,4,9), true, (164839/500000)⟩, ⟨areaIndex (2,7,9), true, (156653/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [62, 92, 100, 105, 97, 36, 74], ⟨areaIndex (4,6,7), true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [63, 93, 101, 106, 15, 87, 7], ⟨areaIndex (4,6,9), true, (40299/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [64, 94, 102, 107, 7, 12, 75], ⟨areaIndex (5,1,6), true, (238547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [65, 95, 103, 108, 27, 11, 29], ⟨areaIndex (1,6,7), true, (106601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [65, 41, 31, 109, 98, 37, 36], ⟨areaIndex (1,6,9), true, (94689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [63, 73, 29, 102, 113, 9, 18], ⟨areaIndex (2,3,7), true, (71351/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [64, 74, 30, 103, 23, 94], ⟨areaIndex (2,4,7), true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [62, 77, 26, 0, 40, 39, 71], ⟨areaIndex (1,7,9), true, (94397/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,7,9), true, (94397/1000000)⟩, ⟨areaIndex (2,4,7), true, (133411/1000000)⟩, ⟨areaIndex (2,3,7), true, (71351/250000)⟩, ⟨areaIndex (1,6,9), true, (94689/1000000)⟩, ⟨areaIndex (1,6,7), true, (106601/500000)⟩, ⟨areaIndex (5,1,6), true, (238547/1000000)⟩, ⟨areaIndex (4,6,9), true, (40299/100000)⟩, ⟨areaIndex (4,6,7), true, (99559/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 8, 90, 45, 17, 77, 72], ⟨areaIndex (5,6,9), true, (237591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [63, 77, 17, 2, 70, 11], ⟨areaIndex (0,2,7), false, (17177/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [64, 78, 18, 3, 14, 85], ⟨areaIndex (3,4,7), true, (94203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 79, 19, 4, 20, 80, 75], ⟨areaIndex (5,7,9), true, (122869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 10, 90, 49, 118, 27, 106], ⟨areaIndex (0,1,6), true, (122203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 79, 20, 6, 119, 28, 107], ⟨areaIndex (0,1,7), true, (191381/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [66, 11, 96, 98, 18, 90, 89], ⟨areaIndex (3,4,6), true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [66, 6, 93, 99, 26, 101], ⟨areaIndex (2,4,6), true, (127471/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,6), true, (127471/1000000)⟩, ⟨areaIndex (3,4,6), true, (36889/125000)⟩, ⟨areaIndex (0,1,7), true, (191381/1000000)⟩, ⟨areaIndex (0,1,6), true, (122203/1000000)⟩, ⟨areaIndex (5,7,9), true, (122869/1000000)⟩, ⟨areaIndex (3,4,7), true, (94203/1000000)⟩, ⟨areaIndex (0,2,7), false, (17177/31250)⟩, ⟨areaIndex (5,6,9), true, (237591/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [67, 7, 94, 100, 70, 87, 48], ⟨areaIndex (4,1,6), false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [66, 87, 89, 6, 118, 33], ⟨areaIndex (0,5,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [67, 88, 90, 7, 110, 2, 102], ⟨areaIndex (2,6,7), true, (98569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [68, 89, 91, 8, 31, 105, 28], ⟨areaIndex (2,7,9), true, (397981/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 16, 19, 88, 95, 5], ⟨areaIndex (3,4,7), true, (110169/1000000)⟩⟩, ⟨.polynomial 45, [2, 20], ⟨areaIndex (2,4,1), true, (352489/500000)⟩⟩, ⟨.polynomial 46, [3, 21], ⟨areaIndex (2,4,9), true, (352489/500000)⟩⟩, ⟨.polynomial 47, [128, 50, 7], ⟨areaIndex (0,2,4), true, (393481/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,4), true, (393481/1000000)⟩, ⟨areaIndex (2,4,9), true, (352489/500000)⟩, ⟨areaIndex (2,4,1), true, (352489/500000)⟩, ⟨areaIndex (3,4,7), true, (110169/1000000)⟩, ⟨areaIndex (2,7,9), true, (397981/1000000)⟩, ⟨areaIndex (2,6,7), true, (98569/1000000)⟩, ⟨areaIndex (0,5,7), true, (1828/15625)⟩, ⟨areaIndex (4,1,6), false, (79083/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [121, 6, 94], ⟨areaIndex (0,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 49, [122, 11, 93], ⟨areaIndex (0,4,1), true, (377381/1000000)⟩⟩, ⟨.polynomial 50, [19, 45, 96], ⟨areaIndex (2,4,5), true, (347933/1000000)⟩⟩, ⟨.polynomial 51, [111, 109, 24], ⟨areaIndex (2,5,1), true, (424547/1000000)⟩⟩, ⟨.polynomial 52, [112, 106, 19], ⟨areaIndex (2,5,9), true, (423591/1000000)⟩⟩, ⟨.polynomial 53, [111, 10, 25], ⟨areaIndex (2,1,7), true, (404771/1000000)⟩⟩, ⟨.polynomial 54, [9, 102, 100], ⟨areaIndex (3,4,5), true, (296169/1000000)⟩⟩, ⟨.polynomial 55, [139, 12, 136, 25, 21], ⟨areaIndex (2,3,6), true, (1229/12500)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,6), true, (1229/12500)⟩, ⟨areaIndex (3,4,5), true, (296169/1000000)⟩, ⟨areaIndex (2,1,7), true, (404771/1000000)⟩, ⟨areaIndex (2,5,9), true, (423591/1000000)⟩, ⟨areaIndex (2,5,1), true, (424547/1000000)⟩, ⟨areaIndex (2,4,5), true, (347933/1000000)⟩, ⟨areaIndex (0,4,1), true, (377381/1000000)⟩, ⟨areaIndex (0,4,5), true, (18937/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [8, 65, 138, 9, 86], ⟨areaIndex (0,2,9), true, (29609/250000)⟩⟩, ⟨.polynomial 9, [6, 111, 10, 117, 84], ⟨areaIndex (2,4,6), true, (65021/500000)⟩⟩, ⟨.polynomial 56, [47, 106, 28, 107, 91], ⟨areaIndex (3,1,7), true, (201729/1000000)⟩⟩, ⟨.polynomial 10, [11, 103, 132, 13, 93], ⟨areaIndex (2,4,7), true, (33917/250000)⟩⟩, ⟨.polynomial 13, [142, 68, 130, 14, 94], ⟨areaIndex (2,1,9), true, (99139/1000000)⟩⟩, ⟨.polynomial 57, [9, 105, 7, 108, 91], ⟨areaIndex (5,1,7), true, (51041/500000)⟩⟩, ⟨.polynomial 14, [15, 102, 1, 107, 89], ⟨areaIndex (4,1,9), true, (49657/500000)⟩⟩, ⟨.polynomial 58, [12, 133, 10, 13, 42, 41, 92], ⟨areaIndex (0,5,1), true, (1857/12500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,1), true, (1857/12500)⟩, ⟨areaIndex (4,1,9), true, (49657/500000)⟩, ⟨areaIndex (5,1,7), true, (51041/500000)⟩, ⟨areaIndex (2,1,9), true, (99139/1000000)⟩, ⟨areaIndex (2,4,7), true, (33917/250000)⟩, ⟨areaIndex (3,1,7), true, (201729/1000000)⟩, ⟨areaIndex (2,4,6), true, (65021/500000)⟩, ⟨areaIndex (0,2,9), true, (29609/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [44, 27, 115, 145, 18, 140, 96], ⟨areaIndex (0,4,6), true, (52701/250000)⟩⟩, ⟨.polynomial 59, [6, 146, 11, 141, 35, 28, 97], ⟨areaIndex (0,6,7), true, (138307/1000000)⟩⟩, ⟨.polynomial 20, [115, 6, 4, 46, 114, 20, 97], ⟨areaIndex (3,1,7), true, (6867/31250)⟩⟩, ⟨.polynomial 60, [18, 121, 44, 10, 2, 14, 96], ⟨areaIndex (0,5,6), true, (174037/1000000)⟩⟩, ⟨.polynomial 22, [18, 116, 112, 145, 141, 117, 93], ⟨areaIndex (0,1,7), true, (99063/500000)⟩⟩, ⟨.polynomial 24, [23, 145, 19, 13, 151, 30, 106], ⟨areaIndex (3,1,6), true, (23571/125000)⟩⟩, ⟨.polynomial 61, [7, 14, 9, 31, 23, 0, 100], ⟨areaIndex (3,6,9), true, (49047/250000)⟩⟩, ⟨.polynomial 26, [116, 41, 18, 26, 24, 119, 102], ⟨areaIndex (3,7,9), true, (201119/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,7,9), true, (201119/1000000)⟩, ⟨areaIndex (3,6,9), true, (49047/250000)⟩, ⟨areaIndex (3,1,6), true, (23571/125000)⟩, ⟨areaIndex (0,1,7), true, (99063/500000)⟩, ⟨areaIndex (0,5,6), true, (174037/1000000)⟩, ⟨areaIndex (3,1,7), true, (6867/31250)⟩, ⟨areaIndex (0,6,7), true, (138307/1000000)⟩, ⟨areaIndex (0,4,6), true, (52701/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [52, 36, 25, 120, 60, 118, 96], ⟨areaIndex (2,5,7), true, (15583/100000)⟩⟩, ⟨.polynomial 62, [27, 37, 10, 0, 12, 119, 102], ⟨areaIndex (5,1,7), true, (127001/1000000)⟩⟩, ⟨.polynomial 63, [50, 21, 132, 119, 16, 114, 104], ⟨areaIndex (5,6,9), true, (241233/1000000)⟩⟩, ⟨.polynomial 64, [24, 46, 120, 133, 22, 51, 104], ⟨areaIndex (5,1,6), true, (132511/500000)⟩⟩, ⟨.polynomial 65, [28, 44, 26, 32, 158, 118, 106], ⟨areaIndex (0,7,9), true, (111799/500000)⟩⟩, ⟨.polynomial 66, [158, 153, 21], ⟨areaIndex (0,2,3), true, (1777/6250)⟩⟩, ⟨.polynomial 67, [30, 56, 108], ⟨areaIndex (0,4,1), false, (366007/500000)⟩⟩, ⟨.polynomial 29, [160, 14, 21], ⟨areaIndex (0,2,4), true, (216923/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,4), true, (216923/500000)⟩, ⟨areaIndex (0,4,1), false, (366007/500000)⟩, ⟨areaIndex (0,2,3), true, (1777/6250)⟩, ⟨areaIndex (0,7,9), true, (111799/500000)⟩, ⟨areaIndex (5,1,6), true, (132511/500000)⟩, ⟨areaIndex (5,6,9), true, (241233/1000000)⟩, ⟨areaIndex (5,1,7), true, (127001/1000000)⟩, ⟨areaIndex (2,5,7), true, (15583/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [161, 12, 140], ⟨areaIndex (0,2,5), true, (360037/1000000)⟩⟩, ⟨.polynomial 31, [154, 12, 125], ⟨areaIndex (0,4,1), true, (192063/500000)⟩⟩, ⟨.polynomial 32, [155, 5, 124], ⟨areaIndex (0,4,9), true, (204799/500000)⟩⟩, ⟨.polynomial 33, [27, 141, 13], ⟨areaIndex (2,3,1), true, (23743/62500)⟩⟩, ⟨.polynomial 34, [28, 138, 13], ⟨areaIndex (2,3,9), true, (96877/250000)⟩⟩, ⟨.polynomial 35, [25, 12, 131], ⟨areaIndex (2,4,5), true, (192249/500000)⟩⟩, ⟨.polynomial 69, [0, 115, 65], ⟨areaIndex (2,5,9), false, (740997/1000000)⟩⟩, ⟨.polynomial 36, [147, 145, 11], ⟨areaIndex (2,5,1), true, (225511/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,5,1), true, (225511/500000)⟩, ⟨areaIndex (2,5,9), false, (740997/1000000)⟩, ⟨areaIndex (2,4,5), true, (192249/500000)⟩, ⟨areaIndex (2,3,9), true, (96877/250000)⟩, ⟨areaIndex (2,3,1), true, (23743/62500)⟩, ⟨areaIndex (0,4,9), true, (204799/500000)⟩, ⟨areaIndex (0,4,1), true, (192063/500000)⟩, ⟨areaIndex (0,2,5), true, (360037/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [148, 142, 13], ⟨areaIndex (2,5,9), true, (427233/1000000)⟩⟩, ⟨.polynomial 40, [44, 17, 131], ⟨areaIndex (3,4,9), true, (6317/15625)⟩⟩, ⟨.polynomial 42, [12], ⟨areaIndex (2,3,4), true, (1777/6250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [129, 35, 167, 172, 9, 45, 142], ⟨areaIndex (4,1,6), true, (23081/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [130, 36, 168, 173, 165, 32, 47], ⟨areaIndex (4,6,7), true, (105839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [131, 37, 169, 174, 10, 46, 3], ⟨areaIndex (4,6,9), true, (235007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [132, 38, 170, 175, 30, 6, 143], ⟨areaIndex (5,1,6), true, (54531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [133, 39, 171, 176, 18, 51, 23], ⟨areaIndex (6,7,9), true, (12423/50000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (6,7,9), true, (12423/50000)⟩, ⟨areaIndex (5,1,6), true, (54531/200000)⟩, ⟨areaIndex (4,6,9), true, (235007/500000)⟩, ⟨areaIndex (4,6,7), true, (105839/1000000)⟩, ⟨areaIndex (4,1,6), true, (23081/50000)⟩, ⟨areaIndex (2,3,4), true, (1777/6250)⟩, ⟨areaIndex (3,4,9), true, (6317/15625)⟩, ⟨areaIndex (2,5,9), true, (427233/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [133, 38, 31, 177, 166, 35, 33], ⟨areaIndex (1,6,9), true, (47863/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [18, 141, 28, 170, 19, 6, 13], ⟨areaIndex (2,3,7), true, (296461/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [19, 142, 29, 171, 18, 52], ⟨areaIndex (2,4,7), true, (144683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [130, 145, 26, 0, 38, 36, 139], ⟨areaIndex (1,7,9), true, (95253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [130, 8, 158, 42, 11, 145, 140], ⟨areaIndex (5,6,9), true, (269029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [131, 145, 47, 2, 130, 40], ⟨areaIndex (2,7,9), false, (622447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [132, 146, 48, 3, 13, 147, 142], ⟨areaIndex (5,7,9), true, (128463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [132, 9, 157, 45, 185, 21, 173], ⟨areaIndex (0,1,6), true, (123889/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,1,6), true, (123889/1000000)⟩, ⟨areaIndex (5,7,9), true, (128463/1000000)⟩, ⟨areaIndex (2,7,9), false, (622447/1000000)⟩, ⟨areaIndex (5,6,9), true, (269029/1000000)⟩, ⟨areaIndex (1,7,9), true, (95253/1000000)⟩, ⟨areaIndex (2,4,7), true, (144683/1000000)⟩, ⟨areaIndex (2,3,7), true, (296461/1000000)⟩, ⟨areaIndex (1,6,9), true, (47863/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [133, 146, 60, 5, 186, 22, 174], ⟨areaIndex (0,1,7), true, (56297/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [133, 10, 163, 165, 14, 50, 156], ⟨areaIndex (3,4,6), true, (75289/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [19, 5, 160, 166, 20, 59], ⟨areaIndex (2,4,6), true, (4273/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [20, 6, 161, 167, 137, 154, 44], ⟨areaIndex (4,1,6), false, (314259/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [6, 12, 162, 65, 10, 23], ⟨areaIndex (2,3,6), true, (105659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [134, 155, 157, 64, 25, 63, 21], ⟨areaIndex (2,1,7), true, (446029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [135, 156, 158, 65, 1, 3, 170], ⟨areaIndex (2,6,7), true, (3191/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [136, 157, 159, 66, 41, 19, 16], ⟨areaIndex (1,6,7), true, (248781/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,6,7), true, (248781/1000000)⟩, ⟨areaIndex (2,6,7), true, (3191/31250)⟩, ⟨areaIndex (2,1,7), true, (446029/1000000)⟩, ⟨areaIndex (2,3,6), true, (105659/1000000)⟩, ⟨areaIndex (4,1,6), false, (314259/500000)⟩, ⟨areaIndex (2,4,6), true, (4273/31250)⟩, ⟨areaIndex (3,4,6), true, (75289/250000)⟩, ⟨areaIndex (0,1,7), true, (56297/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [137, 158, 160, 67, 41, 18, 11], ⟨areaIndex (6,7,9), true, (254373/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 1, 20, 157, 164, 7], ⟨areaIndex (3,4,7), true, (11603/100000)⟩⟩, ⟨.polynomial 45, [3, 21], ⟨areaIndex (2,4,1), true, (714801/1000000)⟩⟩, ⟨.polynomial 46, [4, 22], ⟨areaIndex (2,4,9), true, (714801/1000000)⟩⟩, ⟨.polynomial 47, [197, 51, 9], ⟨areaIndex (0,2,4), true, (22027/50000)⟩⟩, ⟨.polynomial 70, [198, 51, 6], ⟨areaIndex (0,2,7), true, (333419/1000000)⟩⟩, ⟨.polynomial 49, [191, 13, 162], ⟨areaIndex (0,4,1), true, (102797/250000)⟩⟩, ⟨.polynomial 71, [10, 173, 48], ⟨areaIndex (2,3,9), true, (394847/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,9), true, (394847/1000000)⟩, ⟨areaIndex (0,4,1), true, (102797/250000)⟩, ⟨areaIndex (0,2,7), true, (333419/1000000)⟩, ⟨areaIndex (0,2,4), true, (22027/50000)⟩, ⟨areaIndex (2,4,9), true, (714801/1000000)⟩, ⟨areaIndex (2,4,1), true, (714801/1000000)⟩, ⟨areaIndex (3,4,7), true, (11603/100000)⟩, ⟨areaIndex (6,7,9), true, (254373/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [21, 47, 166], ⟨areaIndex (2,4,5), true, (393513/1000000)⟩⟩, ⟨.polynomial 52, [181, 175, 20], ⟨areaIndex (2,5,9), true, (455029/1000000)⟩⟩, ⟨.polynomial 72, [11, 176, 9], ⟨areaIndex (2,7,9), true, (89897/200000)⟩⟩, ⟨.polynomial 73, [9, 56, 167], ⟨areaIndex (3,4,1), true, (214387/500000)⟩⟩, ⟨.polynomial 7, [7, 63, 206, 8, 154], ⟨areaIndex (0,2,9), true, (15709/125000)⟩⟩, ⟨.polynomial 74, [27, 179, 5, 14, 23], ⟨areaIndex (2,3,6), true, (27267/250000)⟩⟩, ⟨.polynomial 9, [5, 180, 10, 186, 39], ⟨areaIndex (2,4,6), true, (1391/10000)⟩⟩, ⟨.polynomial 10, [10, 171, 200, 12, 48], ⟨areaIndex (2,4,7), true, (73391/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,7), true, (73391/500000)⟩, ⟨areaIndex (2,4,6), true, (1391/10000)⟩, ⟨areaIndex (2,3,6), true, (27267/250000)⟩, ⟨areaIndex (0,2,9), true, (15709/125000)⟩, ⟨areaIndex (3,4,1), true, (214387/500000)⟩, ⟨areaIndex (2,7,9), true, (89897/200000)⟩, ⟨areaIndex (2,5,9), true, (455029/1000000)⟩, ⟨areaIndex (2,4,5), true, (393513/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 75, [4, 35, 22, 172, 20], ⟨areaIndex (3,4,7), true, (29191/250000)⟩⟩, ⟨.polynomial 13, [211, 66, 199, 14, 50], ⟨areaIndex (2,1,9), true, (10343/100000)⟩⟩, ⟨.polynomial 14, [14, 170, 0, 175, 43], ⟨areaIndex (4,1,9), true, (102693/1000000)⟩⟩, ⟨.polynomial 58, [10, 201, 9, 12, 110, 109, 160], ⟨areaIndex (0,5,1), true, (92241/500000)⟩⟩, ⟨.polynomial 76, [4, 202, 174, 214, 9, 13, 161], ⟨areaIndex (0,1,7), true, (59077/250000)⟩⟩, ⟨.polynomial 19, [42, 29, 9, 214, 18, 209, 165], ⟨areaIndex (0,4,6), true, (214513/1000000)⟩⟩, ⟨.polynomial 59, [67, 215, 24, 210, 36, 30, 166], ⟨areaIndex (0,6,7), true, (18683/125000)⟩⟩, ⟨.polynomial 20, [184, 7, 61, 44, 183, 20, 166], ⟨areaIndex (3,1,7), true, (238959/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,1,7), true, (238959/1000000)⟩, ⟨areaIndex (0,6,7), true, (18683/125000)⟩, ⟨areaIndex (0,4,6), true, (214513/1000000)⟩, ⟨areaIndex (0,1,7), true, (59077/250000)⟩, ⟨areaIndex (0,5,1), true, (92241/500000)⟩, ⟨areaIndex (4,1,9), true, (102693/1000000)⟩, ⟨areaIndex (2,1,9), true, (10343/100000)⟩, ⟨areaIndex (3,4,7), true, (29191/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [21, 212, 17, 10, 218, 30, 173], ⟨areaIndex (3,1,6), true, (201929/1000000)⟩⟩, ⟨.polynomial 25, [21, 213, 54, 11, 12, 31, 174], ⟨areaIndex (3,6,9), true, (107969/500000)⟩⟩, ⟨.polynomial 26, [183, 40, 16, 9, 22, 186, 169], ⟨areaIndex (3,7,9), true, (213301/1000000)⟩⟩, ⟨.polynomial 77, [58, 183, 66, 20, 21, 186, 169], ⟨areaIndex (0,5,7), true, (158287/1000000)⟩⟩, ⟨.polynomial 27, [49, 37, 24, 188, 20, 186, 164], ⟨areaIndex (2,5,7), true, (41617/250000)⟩⟩, ⟨.polynomial 64, [20, 44, 186, 199, 19, 49, 170], ⟨areaIndex (5,1,6), true, (292493/1000000)⟩⟩, ⟨.polynomial 78, [21, 42, 187, 32, 20, 186, 171], ⟨areaIndex (5,1,7), true, (138371/1000000)⟩⟩, ⟨.polynomial 79, [26, 46, 24, 197, 225, 49, 173], ⟨areaIndex (0,6,9), true, (35403/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,6,9), true, (35403/250000)⟩, ⟨areaIndex (5,1,7), true, (138371/1000000)⟩, ⟨areaIndex (5,1,6), true, (292493/1000000)⟩, ⟨areaIndex (2,5,7), true, (41617/250000)⟩, ⟨areaIndex (0,5,7), true, (158287/1000000)⟩, ⟨areaIndex (3,7,9), true, (213301/1000000)⟩, ⟨areaIndex (3,6,9), true, (107969/500000)⟩, ⟨areaIndex (3,1,6), true, (201929/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [27, 44, 25, 21, 226, 186, 174], ⟨areaIndex (0,7,9), true, (268609/1000000)⟩⟩, ⟨.polynomial 66, [226, 221, 19], ⟨areaIndex (0,2,3), true, (73767/250000)⟩⟩, ⟨.polynomial 67, [29, 124, 176], ⟨areaIndex (0,4,1), false, (136991/200000)⟩⟩, ⟨.polynomial 29, [228, 13, 20], ⟨areaIndex (0,2,4), true, (446613/1000000)⟩⟩, ⟨.polynomial 80, [229, 13, 37], ⟨areaIndex (0,2,7), true, (5384/15625)⟩⟩, ⟨.polynomial 30, [222, 9, 195], ⟨areaIndex (0,4,5), true, (344287/1000000)⟩⟩, ⟨.polynomial 31, [223, 17, 194], ⟨areaIndex (0,4,1), true, (105577/250000)⟩⟩, ⟨.polynomial 32, [224, 6, 193], ⟨areaIndex (0,4,9), true, (454609/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,9), true, (454609/1000000)⟩, ⟨areaIndex (0,4,1), true, (105577/250000)⟩, ⟨areaIndex (0,4,5), true, (344287/1000000)⟩, ⟨areaIndex (0,2,7), true, (5384/15625)⟩, ⟨areaIndex (0,2,4), true, (446613/1000000)⟩, ⟨areaIndex (0,4,1), false, (136991/200000)⟩, ⟨areaIndex (0,2,3), true, (73767/250000)⟩, ⟨areaIndex (0,7,9), true, (268609/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [26, 210, 15], ⟨areaIndex (2,3,1), true, (403997/1000000)⟩⟩, ⟨.polynomial 34, [27, 207, 15], ⟨areaIndex (2,3,9), true, (209003/500000)⟩⟩, ⟨.polynomial 35, [26, 13, 200], ⟨areaIndex (2,4,5), true, (13/32)⟩⟩, ⟨.polynomial 69, [184, 33, 134], ⟨areaIndex (2,4,5), false, (335233/500000)⟩⟩, ⟨.polynomial 69, [1, 185, 135], ⟨areaIndex (2,5,9), false, (143849/200000)⟩⟩, ⟨.polynomial 36, [217, 215, 15], ⟨areaIndex (2,5,1), true, (478493/1000000)⟩⟩, ⟨.polynomial 81, [29, 206, 204], ⟨areaIndex (3,4,5), true, (75691/250000)⟩⟩, ⟨.polynomial 82, [30, 23, 203], ⟨areaIndex (3,4,1), true, (448723/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,1), true, (448723/1000000)⟩, ⟨areaIndex (3,4,5), true, (75691/250000)⟩, ⟨areaIndex (2,5,1), true, (478493/1000000)⟩, ⟨areaIndex (2,5,9), false, (143849/200000)⟩, ⟨areaIndex (2,4,5), false, (335233/500000)⟩, ⟨areaIndex (2,4,5), true, (13/32)⟩, ⟨areaIndex (2,3,9), true, (209003/500000)⟩, ⟨areaIndex (2,3,1), true, (403997/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [31, 21, 202], ⟨areaIndex (3,4,9), true, (84613/200000)⟩⟩, ⟨.polynomial 83, [12, 59], ⟨areaIndex (0,2,9), true, (134917/1000000)⟩⟩, ⟨.polynomial 42, [16], ⟨areaIndex (2,3,4), true, (73767/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [201, 37, 239, 244, 13, 8, 4], ⟨areaIndex (4,5,6), true, (335419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [202, 38, 240, 245, 13, 49, 4], ⟨areaIndex (4,1,6), true, (490739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [203, 39, 241, 246, 238, 37, 36], ⟨areaIndex (4,6,7), true, (109639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [204, 40, 242, 247, 14, 50, 5], ⟨areaIndex (4,6,9), true, (493603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [205, 41, 243, 248, 35, 9, 216], ⟨areaIndex (5,1,6), true, (18691/62500)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,1,6), true, (18691/62500)⟩, ⟨areaIndex (4,6,9), true, (493603/1000000)⟩, ⟨areaIndex (4,6,7), true, (109639/1000000)⟩, ⟨areaIndex (4,1,6), true, (490739/1000000)⟩, ⟨areaIndex (4,5,6), true, (335419/1000000)⟩, ⟨areaIndex (2,3,4), true, (73767/250000)⟩, ⟨areaIndex (0,2,9), true, (134917/1000000)⟩, ⟨areaIndex (3,4,9), true, (84613/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [206, 42, 244, 249, 35, 58, 32], ⟨areaIndex (1,6,7), true, (140939/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [207, 43, 245, 250, 24, 46, 30], ⟨areaIndex (6,7,9), true, (277899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [207, 43, 36, 251, 240, 40, 39], ⟨areaIndex (1,6,9), true, (97549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [24, 215, 38, 244, 25, 8, 18], ⟨areaIndex (2,3,7), true, (309857/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [25, 216, 39, 245, 24, 57], ⟨areaIndex (2,4,7), true, (157691/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [26, 217, 40, 246, 11, 202, 43], ⟨areaIndex (2,7,9), false, (15153/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [18, 220, 33, 1, 44, 43, 214], ⟨areaIndex (1,7,9), true, (96853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [205, 10, 233, 48, 53, 220, 215], ⟨areaIndex (5,6,9), true, (59139/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,9), true, (59139/200000)⟩, ⟨areaIndex (1,7,9), true, (96853/1000000)⟩, ⟨areaIndex (2,7,9), false, (15153/25000)⟩, ⟨areaIndex (2,4,7), true, (157691/1000000)⟩, ⟨areaIndex (2,3,7), true, (309857/1000000)⟩, ⟨areaIndex (1,6,9), true, (97549/1000000)⟩, ⟨areaIndex (6,7,9), true, (277899/1000000)⟩, ⟨areaIndex (1,6,7), true, (140939/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [206, 220, 66, 3, 206], ⟨areaIndex (2,1,7), false, (156451/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [207, 221, 67, 4, 61, 46], ⟨areaIndex (4,7,9), true, (94319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [208, 222, 68, 5, 56, 223, 218], ⟨areaIndex (5,7,9), true, (32853/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [208, 12, 233, 52, 261, 28, 249], ⟨areaIndex (0,1,6), true, (127941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [209, 2, 57, 7, 262, 29, 250], ⟨areaIndex (0,1,7), true, (65469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [210, 3, 58, 8, 211, 50], ⟨areaIndex (4,1,7), false, (250843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [211, 4, 59, 9, 211], ⟨areaIndex (4,7,9), false, (269319/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [211, 15, 241, 243, 20, 24, 23], ⟨areaIndex (3,4,6), true, (156473/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,6), true, (156473/500000)⟩, ⟨areaIndex (4,7,9), false, (269319/1000000)⟩, ⟨areaIndex (4,1,7), false, (250843/1000000)⟩, ⟨areaIndex (0,1,7), true, (65469/250000)⟩, ⟨areaIndex (0,1,6), true, (127941/1000000)⟩, ⟨areaIndex (5,7,9), true, (32853/250000)⟩, ⟨areaIndex (4,7,9), true, (94319/1000000)⟩, ⟨areaIndex (2,1,7), false, (156451/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [27, 8, 238, 244, 29, 68], ⟨areaIndex (2,4,6), true, (72477/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [8, 16, 74, 243, 55, 11], ⟨areaIndex (2,6,9), false, (54333/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [12, 16, 240, 75, 223, 259, 34], ⟨areaIndex (0,4,6), false, (377031/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [13, 17, 241, 76, 15, 33], ⟨areaIndex (2,3,6), true, (117963/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [14, 18, 242, 77, 218, 6, 57], ⟨areaIndex (4,1,6), false, (38471/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [15, 19, 243, 78, 218, 6], ⟨areaIndex (4,6,9), false, (635671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [215, 236, 238, 61, 2, 5, 250], ⟨areaIndex (2,6,7), true, (105427/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [2, 22, 25, 235, 35, 33, 251], ⟨areaIndex (2,5,7), false, (5476/15625)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,7), false, (5476/15625)⟩, ⟨areaIndex (2,6,7), true, (105427/1000000)⟩, ⟨areaIndex (4,6,9), false, (635671/1000000)⟩, ⟨areaIndex (4,1,6), false, (38471/62500)⟩, ⟨areaIndex (2,3,6), true, (117963/1000000)⟩, ⟨areaIndex (0,4,6), false, (377031/1000000)⟩, ⟨areaIndex (2,6,9), false, (54333/250000)⟩, ⟨areaIndex (2,4,6), true, (72477/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [3, 23, 26, 236, 221, 62, 6], ⟨areaIndex (2,7,9), false, (15059/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [4, 24, 27, 237, 33, 9], ⟨areaIndex (3,4,7), true, (15901/125000)⟩⟩, ⟨.polynomial 47, [275, 60, 9], ⟨areaIndex (0,2,4), true, (452467/1000000)⟩⟩, ⟨.polynomial 49, [268, 14, 239], ⟨areaIndex (0,4,1), true, (111969/250000)⟩⟩, ⟨.polynomial 71, [8, 250, 58], ⟨areaIndex (2,3,9), true, (426901/1000000)⟩⟩, ⟨.polynomial 84, [12, 255, 32], ⟨areaIndex (2,4,1), true, (728693/1000000)⟩⟩, ⟨.polynomial 85, [13, 252, 31], ⟨areaIndex (2,4,9), true, (731557/1000000)⟩⟩, ⟨.polynomial 52, [259, 253, 23], ⟨areaIndex (2,5,9), true, (96339/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,5,9), true, (96339/200000)⟩, ⟨areaIndex (2,4,9), true, (731557/1000000)⟩, ⟨areaIndex (2,4,1), true, (728693/1000000)⟩, ⟨areaIndex (2,3,9), true, (426901/1000000)⟩, ⟨areaIndex (0,4,1), true, (111969/250000)⟩, ⟨areaIndex (0,2,4), true, (452467/1000000)⟩, ⟨areaIndex (3,4,7), true, (15901/125000)⟩, ⟨areaIndex (2,7,9), false, (15059/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [258, 9, 31], ⟨areaIndex (2,1,7), true, (96061/200000)⟩⟩, ⟨.polynomial 72, [10, 255, 31], ⟨areaIndex (2,7,9), true, (238163/500000)⟩⟩, ⟨.polynomial 72, [9, 11, 256], ⟨areaIndex (6,7,9), false, (403933/1000000)⟩⟩, ⟨.polynomial 73, [9, 67, 247], ⟨areaIndex (3,4,1), true, (459167/1000000)⟩⟩, ⟨.polynomial 74, [32, 258, 7, 13, 11], ⟨areaIndex (2,3,6), true, (122557/1000000)⟩⟩, ⟨.polynomial 86, [32, 259, 6, 14, 12], ⟨areaIndex (2,4,6), true, (30477/200000)⟩⟩, ⟨.polynomial 10, [11, 250, 279, 8, 59], ⟨areaIndex (2,4,7), true, (40093/250000)⟩⟩, ⟨.polynomial 87, [0, 76, 8, 251, 237], ⟨areaIndex (4,7,9), true, (96411/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,7,9), true, (96411/1000000)⟩, ⟨areaIndex (2,4,7), true, (40093/250000)⟩, ⟨areaIndex (2,4,6), true, (30477/200000)⟩, ⟨areaIndex (2,3,6), true, (122557/1000000)⟩, ⟨areaIndex (3,4,1), true, (459167/1000000)⟩, ⟨areaIndex (6,7,9), false, (403933/1000000)⟩, ⟨areaIndex (2,7,9), true, (238163/500000)⟩, ⟨areaIndex (2,1,7), true, (96061/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 75, [4, 42, 24, 252, 19], ⟨areaIndex (3,4,7), true, (32267/250000)⟩⟩, ⟨.polynomial 13, [291, 78, 279, 11, 62], ⟨areaIndex (2,1,9), true, (112881/1000000)⟩⟩, ⟨.polynomial 88, [286, 45, 30, 26, 23], ⟨areaIndex (3,1,6), true, (113621/500000)⟩⟩, ⟨.polynomial 89, [287, 44, 67, 27, 24], ⟨areaIndex (3,6,9), true, (47859/200000)⟩⟩, ⟨.polynomial 90, [6, 41, 266, 47, 22], ⟨areaIndex (2,1,6), true, (4759/50000)⟩⟩, ⟨.polynomial 91, [22, 46, 267, 47, 10], ⟨areaIndex (2,4,6), true, (154073/1000000)⟩⟩, ⟨.polynomial 92, [42, 71, 13, 262, 22], ⟨areaIndex (3,1,7), true, (249793/1000000)⟩⟩, ⟨.polynomial 93, [43, 36, 13, 263, 23], ⟨areaIndex (3,7,9), true, (30323/125000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,7,9), true, (30323/125000)⟩, ⟨areaIndex (3,1,7), true, (249793/1000000)⟩, ⟨areaIndex (2,4,6), true, (154073/1000000)⟩, ⟨areaIndex (2,1,6), true, (4759/50000)⟩, ⟨areaIndex (3,6,9), true, (47859/200000)⟩, ⟨areaIndex (3,1,6), true, (113621/500000)⟩, ⟨areaIndex (2,1,9), true, (112881/1000000)⟩, ⟨areaIndex (3,4,7), true, (32267/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 14, [17, 256, 6, 261, 59], ⟨areaIndex (4,1,9), true, (109187/1000000)⟩⟩, ⟨.polynomial 94, [5, 42, 1, 46, 14], ⟨areaIndex (3,1,9), true, (2899/25000)⟩⟩, ⟨.polynomial 76, [11, 288, 10, 300, 16, 22, 247], ⟨areaIndex (0,1,7), true, (270641/1000000)⟩⟩, ⟨.polynomial 19, [56, 39, 15, 300, 21, 295, 251], ⟨areaIndex (0,4,6), true, (112291/500000)⟩⟩, ⟨.polynomial 59, [5, 301, 19, 296, 48, 40, 252], ⟨areaIndex (0,6,7), true, (32589/200000)⟩⟩, ⟨.polynomial 20, [270, 14, 78, 58, 269, 23, 65], ⟨areaIndex (3,1,7), true, (263491/1000000)⟩⟩, ⟨.polynomial 95, [262, 15, 5, 81, 267, 21, 29], ⟨areaIndex (4,5,1), true, (12909/100000)⟩⟩, ⟨.polynomial 96, [0, 277, 58, 23, 59, 13, 252], ⟨areaIndex (5,1,6), true, (32659/100000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,1,6), true, (32659/100000)⟩, ⟨areaIndex (4,5,1), true, (12909/100000)⟩, ⟨areaIndex (3,1,7), true, (263491/1000000)⟩, ⟨areaIndex (0,6,7), true, (32589/200000)⟩, ⟨areaIndex (0,4,6), true, (112291/500000)⟩, ⟨areaIndex (0,1,7), true, (270641/1000000)⟩, ⟨areaIndex (3,1,9), true, (2899/25000)⟩, ⟨areaIndex (4,1,9), true, (109187/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [7, 19, 14, 40, 25, 13, 254], ⟨areaIndex (3,6,9), true, (49047/200000)⟩⟩, ⟨.polynomial 27, [62, 46, 26, 273, 28, 271, 249], ⟨areaIndex (2,5,7), true, (87279/500000)⟩⟩, ⟨.polynomial 63, [61, 26, 13, 271, 12, 266, 256], ⟨areaIndex (5,6,9), true, (148071/500000)⟩⟩, ⟨.polynomial 65, [32, 52, 31, 25, 309, 19, 257], ⟨areaIndex (0,7,9), true, (303623/1000000)⟩⟩, ⟨.polynomial 66, [309, 304, 23], ⟨areaIndex (0,2,3), true, (308557/1000000)⟩⟩, ⟨.polynomial 67, [207, 33, 259], ⟨areaIndex (0,2,4), false, (677619/1000000)⟩⟩, ⟨.polynomial 67, [35, 208, 260], ⟨areaIndex (0,4,1), false, (168257/250000)⟩⟩, ⟨.polynomial 29, [312, 11, 17], ⟨areaIndex (0,2,4), true, (94331/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,4), true, (94331/200000)⟩, ⟨areaIndex (0,4,1), false, (168257/250000)⟩, ⟨areaIndex (0,2,4), false, (677619/1000000)⟩, ⟨areaIndex (0,2,3), true, (308557/1000000)⟩, ⟨areaIndex (0,7,9), true, (303623/1000000)⟩, ⟨areaIndex (5,6,9), true, (148071/500000)⟩, ⟨areaIndex (2,5,7), true, (87279/500000)⟩, ⟨areaIndex (3,6,9), true, (49047/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [305, 13, 276], ⟨areaIndex (0,4,1), true, (456641/1000000)⟩⟩, ⟨.polynomial 32, [306, 5, 25], ⟨areaIndex (0,4,9), true, (246517/500000)⟩⟩, ⟨.polynomial 33, [29, 21, 23], ⟨areaIndex (2,3,1), true, (444979/1000000)⟩⟩, ⟨.polynomial 34, [30, 289, 10], ⟨areaIndex (2,3,9), true, (57599/125000)⟩⟩, ⟨.polynomial 35, [29, 10, 282], ⟨areaIndex (2,4,5), true, (42793/100000)⟩⟩, ⟨.polynomial 69, [266, 37, 216], ⟨areaIndex (2,4,5), false, (3219/5000)⟩⟩, ⟨.polynomial 69, [1, 267, 217], ⟨areaIndex (2,5,9), false, (139513/200000)⟩⟩, ⟨.polynomial 97, [25, 26, 74], ⟨areaIndex (2,4,1), true, (92499/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,1), true, (92499/125000)⟩, ⟨areaIndex (2,5,9), false, (139513/200000)⟩, ⟨areaIndex (2,4,5), false, (3219/5000)⟩, ⟨areaIndex (2,4,5), true, (42793/100000)⟩, ⟨areaIndex (2,3,9), true, (57599/125000)⟩, ⟨areaIndex (2,3,1), true, (444979/1000000)⟩, ⟨areaIndex (0,4,9), true, (246517/500000)⟩, ⟨areaIndex (0,4,1), true, (456641/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 98, [26, 294, 73], ⟨areaIndex (2,4,9), true, (185169/250000)⟩⟩, ⟨.polynomial 36, [301, 28, 17], ⟨areaIndex (2,5,1), true, (51477/100000)⟩⟩, ⟨.polynomial 37, [302, 296, 15], ⟨areaIndex (2,5,9), true, (241071/500000)⟩⟩, ⟨.polynomial 38, [30, 52, 74], ⟨areaIndex (2,1,7), true, (96497/200000)⟩⟩, ⟨.polynomial 81, [35, 292, 290], ⟨areaIndex (3,4,5), true, (78767/250000)⟩⟩, ⟨.polynomial 82, [36, 23, 289], ⟨areaIndex (3,4,1), true, (485559/1000000)⟩⟩, ⟨.polynomial 40, [37, 30, 38], ⟨areaIndex (3,4,9), true, (468063/1000000)⟩⟩, ⟨.polynomial 99, [75, 270], ⟨areaIndex (3,6,7), true, (234919/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,6,7), true, (234919/1000000)⟩, ⟨areaIndex (3,4,9), true, (468063/1000000)⟩, ⟨areaIndex (3,4,1), true, (485559/1000000)⟩, ⟨areaIndex (3,4,5), true, (78767/250000)⟩, ⟨areaIndex (2,1,7), true, (96497/200000)⟩, ⟨areaIndex (2,5,9), true, (241071/500000)⟩, ⟨areaIndex (2,5,1), true, (51477/100000)⟩, ⟨areaIndex (2,4,9), true, (185169/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [19], ⟨areaIndex (2,3,4), true, (308557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [287, 44, 325, 330, 16, 9, 3], ⟨areaIndex (4,1,6), true, (523647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [288, 45, 326, 331, 323, 43, 41], ⟨areaIndex (4,6,7), true, (28799/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [289, 46, 327, 332, 17, 10, 4], ⟨areaIndex (4,6,9), true, (533621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [290, 47, 328, 333, 33, 8, 30], ⟨areaIndex (1,6,7), true, (39063/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [291, 48, 329, 334, 323, 43, 35], ⟨areaIndex (1,6,9), true, (6387/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [292, 49, 330, 335, 26, 52, 38], ⟨areaIndex (6,7,9), true, (31/100)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [24, 299, 36, 328, 26, 6, 20], ⟨areaIndex (2,3,7), true, (327407/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,7), true, (327407/1000000)⟩, ⟨areaIndex (6,7,9), true, (31/100)⟩, ⟨areaIndex (1,6,9), true, (6387/62500)⟩, ⟨areaIndex (1,6,7), true, (39063/125000)⟩, ⟨areaIndex (4,6,9), true, (533621/1000000)⟩, ⟨areaIndex (4,6,7), true, (28799/250000)⟩, ⟨areaIndex (4,1,6), true, (523647/1000000)⟩, ⟨areaIndex (2,3,4), true, (308557/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [25, 300, 37, 329, 24, 16], ⟨areaIndex (2,4,7), true, (167427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [19, 303, 31, 0, 47, 40, 297], ⟨areaIndex (1,7,9), true, (5013/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [288, 8, 45, 44, 15, 303, 298], ⟨areaIndex (5,6,9), true, (162743/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [289, 303, 15, 2, 289], ⟨areaIndex (2,1,7), false, (154017/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [290, 304, 16, 3, 289, 50], ⟨areaIndex (2,7,9), false, (118901/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [291, 305, 17, 4, 20, 44], ⟨areaIndex (4,7,9), true, (19889/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [292, 306, 18, 5, 19, 307, 302], ⟨areaIndex (5,7,9), true, (134289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [292, 11, 317, 49, 345, 30, 333], ⟨areaIndex (0,1,6), true, (131583/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,1,6), true, (131583/1000000)⟩, ⟨areaIndex (5,7,9), true, (134289/1000000)⟩, ⟨areaIndex (4,7,9), true, (19889/200000)⟩, ⟨areaIndex (2,7,9), false, (118901/200000)⟩, ⟨areaIndex (2,1,7), false, (154017/250000)⟩, ⟨areaIndex (5,6,9), true, (162743/500000)⟩, ⟨areaIndex (1,7,9), true, (5013/50000)⟩, ⟨areaIndex (2,4,7), true, (167427/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [293, 12, 318, 50, 24, 54], ⟨areaIndex (2,1,6), true, (98359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [294, 3, 63, 8, 295, 48], ⟨areaIndex (4,1,7), false, (42377/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [295, 4, 64, 9, 295], ⟨areaIndex (4,7,9), false, (116371/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [28, 8, 321, 327, 18, 22, 20], ⟨areaIndex (3,4,6), true, (33069/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [8, 15, 77, 3, 8], ⟨areaIndex (2,1,6), false, (198137/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [9, 16, 78, 4, 59, 8], ⟨areaIndex (2,6,9), false, (34377/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [9, 15, 324, 79, 40, 343, 36], ⟨areaIndex (0,4,6), false, (349471/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [10, 16, 325, 80, 15, 35], ⟨areaIndex (2,3,6), true, (33233/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,6), true, (33233/250000)⟩, ⟨areaIndex (0,4,6), false, (349471/1000000)⟩, ⟨areaIndex (2,6,9), false, (34377/200000)⟩, ⟨areaIndex (2,1,6), false, (198137/1000000)⟩, ⟨areaIndex (3,4,6), true, (33069/100000)⟩, ⟨areaIndex (4,7,9), false, (116371/500000)⟩, ⟨areaIndex (4,1,7), false, (42377/200000)⟩, ⟨areaIndex (2,1,6), true, (98359/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [11, 17, 326, 81, 15, 31], ⟨areaIndex (2,4,6), true, (157539/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [12, 18, 327, 82, 303, 7, 56], ⟨areaIndex (4,1,6), false, (597731/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [13, 19, 328, 83, 303, 7], ⟨areaIndex (4,6,9), false, (620357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [300, 321, 323, 66, 3, 2, 335], ⟨areaIndex (2,6,7), true, (109879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [301, 322, 324, 67, 40, 35, 33], ⟨areaIndex (2,7,9), true, (510801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [3, 24, 26, 321, 39, 35, 337], ⟨areaIndex (2,5,7), false, (305881/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [4, 25, 27, 322, 308, 9], ⟨areaIndex (2,1,7), false, (60203/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [5, 26, 28, 323, 308, 69, 9], ⟨areaIndex (2,7,9), false, (576191/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,7,9), false, (576191/1000000)⟩, ⟨areaIndex (2,1,7), false, (60203/100000)⟩, ⟨areaIndex (2,5,7), false, (305881/1000000)⟩, ⟨areaIndex (2,7,9), true, (510801/1000000)⟩, ⟨areaIndex (2,6,7), true, (109879/1000000)⟩, ⟨areaIndex (4,6,9), false, (620357/1000000)⟩, ⟨areaIndex (4,1,6), false, (597731/1000000)⟩, ⟨areaIndex (2,4,6), true, (157539/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [6, 27, 29, 324, 63, 28], ⟨areaIndex (4,7,9), true, (104067/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [7, 28, 30, 325, 7], ⟨areaIndex (1,6,7), false, (77907/200000)⟩⟩, ⟨.polynomial 70, [363, 61, 6], ⟨areaIndex (0,2,7), true, (5716/15625)⟩⟩, ⟨.polynomial 71, [11, 337, 58], ⟨areaIndex (2,3,9), true, (471167/1000000)⟩⟩, ⟨.polynomial 84, [11, 19, 34], ⟨areaIndex (2,4,1), true, (155909/200000)⟩⟩, ⟨.polynomial 100, [314, 8, 4], ⟨areaIndex (2,4,7), false, (261627/1000000)⟩⟩, ⟨.polynomial 53, [21, 10, 33], ⟨areaIndex (2,1,7), true, (260371/500000)⟩⟩, ⟨.polynomial 72, [11, 341, 32], ⟨areaIndex (2,7,9), true, (512879/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,7,9), true, (512879/1000000)⟩, ⟨areaIndex (2,1,7), true, (260371/500000)⟩, ⟨areaIndex (2,4,7), false, (261627/1000000)⟩, ⟨areaIndex (2,4,1), true, (155909/200000)⟩, ⟨areaIndex (2,3,9), true, (471167/1000000)⟩, ⟨areaIndex (0,2,7), true, (5716/15625)⟩, ⟨areaIndex (1,6,7), false, (77907/200000)⟩, ⟨areaIndex (4,7,9), true, (104067/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 72, [8, 12, 342], ⟨areaIndex (6,7,9), false, (5833/15625)⟩⟩, ⟨.polynomial 74, [33, 343, 5, 13, 9], ⟨areaIndex (2,3,6), true, (17837/125000)⟩⟩, ⟨.polynomial 101, [3, 344, 80, 14, 10], ⟨areaIndex (2,1,6), true, (13197/125000)⟩⟩, ⟨.polynomial 88, [367, 41, 27, 23, 20], ⟨areaIndex (3,1,6), true, (131931/500000)⟩⟩, ⟨.polynomial 102, [1, 41, 16, 42, 10], ⟨areaIndex (2,4,6), true, (17893/100000)⟩⟩, ⟨.polynomial 90, [0, 39, 347, 43, 18], ⟨areaIndex (2,1,6), true, (107977/1000000)⟩⟩, ⟨.polynomial 91, [18, 42, 348, 43, 5], ⟨areaIndex (2,4,6), true, (185761/1000000)⟩⟩, ⟨.polynomial 103, [27, 41, 3, 43, 21], ⟨areaIndex (3,6,9), true, (146049/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,6,9), true, (146049/500000)⟩, ⟨areaIndex (2,4,6), true, (185761/1000000)⟩, ⟨areaIndex (2,1,6), true, (107977/1000000)⟩, ⟨areaIndex (2,4,6), true, (17893/100000)⟩, ⟨areaIndex (3,1,6), true, (131931/500000)⟩, ⟨areaIndex (2,1,6), true, (13197/125000)⟩, ⟨areaIndex (2,3,6), true, (17837/125000)⟩, ⟨areaIndex (6,7,9), false, (5833/15625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 104, [13, 340, 369, 9, 10], ⟨areaIndex (0,1,7), true, (63029/200000)⟩⟩, ⟨.polynomial 93, [41, 34, 9, 345, 19], ⟨areaIndex (3,7,9), true, (11987/40000)⟩⟩, ⟨.polynomial 105, [11, 47, 22, 342, 16], ⟨areaIndex (2,4,7), true, (18023/100000)⟩⟩, ⟨.polynomial 106, [0, 41, 11, 343, 20], ⟨areaIndex (4,7,9), true, (109243/1000000)⟩⟩, ⟨.polynomial 107, [24, 0, 12, 49, 11], ⟨areaIndex (2,4,7), true, (190417/1000000)⟩⟩, ⟨.polynomial 108, [53, 1, 3, 50, 12], ⟨areaIndex (3,4,7), true, (80609/500000)⟩⟩, ⟨.polynomial 94, [6, 44, 4, 48, 13], ⟨areaIndex (3,1,9), true, (80241/500000)⟩⟩, ⟨.polynomial 109, [45, 54, 5, 18, 0, 2, 332], ⟨areaIndex (3,1,7), true, (336687/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,1,7), true, (336687/1000000)⟩, ⟨areaIndex (3,1,9), true, (80241/500000)⟩, ⟨areaIndex (3,4,7), true, (80609/500000)⟩, ⟨areaIndex (2,4,7), true, (190417/1000000)⟩, ⟨areaIndex (4,7,9), true, (109243/1000000)⟩, ⟨areaIndex (2,4,7), true, (18023/100000)⟩, ⟨areaIndex (3,7,9), true, (11987/40000)⟩, ⟨areaIndex (0,1,7), true, (63029/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [377, 7, 348], ⟨areaIndex (0,4,1), true, (100229/200000)⟩⟩, ⟨.polynomial 97, [10, 11, 55], ⟨areaIndex (2,4,1), true, (163477/200000)⟩⟩, ⟨.polynomial 97, [336, 11, 12], ⟨areaIndex (4,1,6), false, (582757/1000000)⟩⟩, ⟨.polynomial 82, [5, 3, 351], ⟨areaIndex (3,4,1), true, (118181/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [346, 18, 384, 389, 3, 2, 0], ⟨areaIndex (4,1,6), true, (73533/125000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,1,6), true, (73533/125000)⟩, ⟨areaIndex (3,4,1), true, (118181/200000)⟩, ⟨areaIndex (4,1,6), false, (582757/1000000)⟩, ⟨areaIndex (2,4,1), true, (163477/200000)⟩, ⟨areaIndex (0,4,1), true, (100229/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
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
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 0) (u := 2) (low := (73533/125000)) (high := (582757/1000000))
    hstate41 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmpm
