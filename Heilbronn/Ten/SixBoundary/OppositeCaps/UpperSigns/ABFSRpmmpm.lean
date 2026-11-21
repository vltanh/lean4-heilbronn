module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/FS route rpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmpm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.AB_FS (base)

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (2,9,7) false, Bracket.fact (5,0,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,4) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,6,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hP 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,4)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (2,6,4) false
    exact h
  let tb1 := (Bracket.fact (2,6,4) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (6,0,3) true) :: tb1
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
  have hf4 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb5 := (Bracket.fact (3,6,5) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb6 := (Bracket.fact (3,6,9) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (3,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,7,5) false
    exact h
  let tb8 := (Bracket.fact (3,7,5) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb9 := (Bracket.fact (7,2,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,2,4) true) :: tb10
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
  have hf13 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,8,5) true) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb17 := (Bracket.fact (7,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb18 := (Bracket.fact (7,8,2) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb19 := (Bracket.fact (7,8,1) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 0) (W 2) := ⟨Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb20 := (Bracket.fact (5,0,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb21 := (Bracket.fact (2,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (9,3,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (279/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((514555822101/759275000000))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,7,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 5 1 0 3 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    signed_clause hs C20.terms (by simpa [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.1
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,6,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 44, 25], ⟨areaIndex (2,5,6), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [6, 44, 25], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 2, [66, 48, 65, 52, 17], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [0, 38, 52, 39, 4], ⟨areaIndex (2,3,5), true, (21567/200000)⟩⟩, ⟨.polynomial 4, [64, 28, 59, 40, 11], ⟨areaIndex (3,5,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 5, [2, 30, 51, 38, 8], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [0, 27, 46, 31, 5], ⟨areaIndex (1,6,9), true, (119641/1000000)⟩⟩, ⟨.polynomial 7, [68, 31, 62, 50, 5], ⟨areaIndex (0,1,7), true, (111043/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,7), true, (111043/1000000)⟩, ⟨areaIndex (1,6,9), true, (119641/1000000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (3,5,7), true, (157597/1000000)⟩, ⟨areaIndex (2,3,5), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩, ⟨areaIndex (2,5,6), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [31, 59, 40, 56, 42, 55, 11], ⟨areaIndex (2,4,9), true, (196109/1000000)⟩⟩, ⟨.polynomial 9, [65, 51, 30, 72, 63, 3, 14], ⟨areaIndex (0,6,9), true, (12191/125000)⟩⟩, ⟨.polynomial 10, [68, 50, 66, 1, 67, 55, 22], ⟨areaIndex (4,5,6), true, (24369/200000)⟩⟩, ⟨.polynomial 11, [32, 8, 51, 47, 56, 44, 11], ⟨areaIndex (2,5,6), true, (174033/1000000)⟩⟩, ⟨.polynomial 12, [8, 31, 48, 53, 9, 34, 17], ⟨areaIndex (3,6,7), true, (50299/500000)⟩⟩, ⟨.polynomial 13, [9, 6, 49, 53, 10, 34, 18], ⟨areaIndex (3,6,9), true, (127527/1000000)⟩⟩, ⟨.polynomial 14, [10, 32, 60, 45, 11, 34, 17], ⟨areaIndex (2,7,9), true, (96333/1000000)⟩⟩, ⟨.polynomial 15, [72, 71, 4], ⟨areaIndex (0,4,5), true, (61569/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,5), true, (61569/200000)⟩, ⟨areaIndex (2,7,9), true, (96333/1000000)⟩, ⟨areaIndex (3,6,9), true, (127527/1000000)⟩, ⟨areaIndex (3,6,7), true, (50299/500000)⟩, ⟨areaIndex (2,5,6), true, (174033/1000000)⟩, ⟨areaIndex (4,5,6), true, (24369/200000)⟩, ⟨areaIndex (0,6,9), true, (12191/125000)⟩, ⟨areaIndex (2,4,9), true, (196109/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 8, 40], ⟨areaIndex (0,5,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 17, [11, 57, 10], ⟨areaIndex (2,1,9), true, (160021/500000)⟩⟩, ⟨.polynomial 18, [13, 49, 38], ⟨areaIndex (3,5,9), true, (343597/1000000)⟩⟩, ⟨.polynomial 19, [52, 6, 38], ⟨areaIndex (3,1,7), true, (143299/500000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (0,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 21, [51], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [35, 63, 74, 84, 75, 4, 40], ⟨areaIndex (1,6,9), true, (124157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [35, 63, 13, 85, 37, 29], ⟨areaIndex (0,1,6), false, (363379/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,1,6), false, (363379/1000000)⟩, ⟨areaIndex (1,6,9), true, (124157/1000000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (297043/1000000)⟩, ⟨areaIndex (3,1,7), true, (143299/500000)⟩, ⟨areaIndex (3,5,9), true, (343597/1000000)⟩, ⟨areaIndex (2,1,9), true, (160021/500000)⟩, ⟨areaIndex (0,5,1), true, (297043/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [36, 64, 14, 86, 8, 72, 52], ⟨areaIndex (4,5,6), true, (139179/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [34, 0, 81, 82, 89, 76, 21], ⟨areaIndex (2,3,6), true, (94999/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [33, 50, 18, 81, 41, 40], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [34, 51, 19, 82, 91, 23, 24], ⟨areaIndex (2,3,7), true, (48669/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [35, 52, 20, 83, 7, 31], ⟨areaIndex (3,1,7), false, (293811/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [33, 6, 69, 23, 25, 65, 10], ⟨areaIndex (3,5,6), true, (246537/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [34, 7, 70, 24, 2, 10, 61], ⟨areaIndex (3,6,7), true, (3913/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [35, 8, 71, 25, 36, 54], ⟨areaIndex (5,1,6), false, (264873/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (5,1,6), false, (264873/500000)⟩, ⟨areaIndex (3,6,7), true, (3913/31250)⟩, ⟨areaIndex (3,5,6), true, (246537/1000000)⟩, ⟨areaIndex (3,1,7), false, (293811/500000)⟩, ⟨areaIndex (2,3,7), true, (48669/500000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (2,3,6), true, (94999/1000000)⟩, ⟨areaIndex (4,5,6), true, (139179/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [35, 57, 65, 2, 92, 11], ⟨areaIndex (0,3,6), true, (128583/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 53, 64, 28, 12, 16, 86], ⟨areaIndex (0,1,7), true, (143401/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [36, 54, 65, 29, 8, 22, 74], ⟨areaIndex (2,6,7), true, (20651/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [6, 54, 4, 68, 99, 98, 96], ⟨areaIndex (0,2,6), true, (122437/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 55, 58, 60, 32, 33, 10], ⟨areaIndex (2,3,7), true, (24799/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [5, 56, 59, 61, 83, 25], ⟨areaIndex (2,5,7), true, (38097/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [6, 57, 60, 62, 74, 8], ⟨areaIndex (3,5,7), true, (41279/250000)⟩⟩, ⟨.polynomial 22, [6, 95, 9], ⟨areaIndex (0,3,5), true, (11703/25000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,5), true, (11703/25000)⟩, ⟨areaIndex (3,5,7), true, (41279/250000)⟩, ⟨areaIndex (2,5,7), true, (38097/250000)⟩, ⟨areaIndex (2,3,7), true, (24799/250000)⟩, ⟨areaIndex (0,2,6), true, (122437/1000000)⟩, ⟨areaIndex (2,6,7), true, (20651/200000)⟩, ⟨areaIndex (0,1,7), true, (143401/1000000)⟩, ⟨areaIndex (0,3,6), true, (128583/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [97, 96, 15], ⟨areaIndex (0,4,5), true, (325179/1000000)⟩⟩, ⟨.polynomial 24, [96, 7, 65], ⟨areaIndex (0,5,1), true, (329401/1000000)⟩⟩, ⟨.polynomial 25, [4, 27, 62], ⟨areaIndex (2,5,9), true, (341721/1000000)⟩⟩, ⟨.polynomial 26, [37, 8, 62], ⟨areaIndex (2,1,7), true, (37957/125000)⟩⟩, ⟨.polynomial 27, [38, 84, 21], ⟨areaIndex (2,1,9), true, (162279/500000)⟩⟩, ⟨.polynomial 28, [6, 76, 65], ⟨areaIndex (3,5,9), true, (87779/250000)⟩⟩, ⟨.polynomial 29, [79, 15, 65], ⟨areaIndex (3,1,7), true, (19451/62500)⟩⟩, ⟨.polynomial 30, [80, 33, 24], ⟨areaIndex (3,1,9), true, (86171/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,1,9), true, (86171/250000)⟩, ⟨areaIndex (3,1,7), true, (19451/62500)⟩, ⟨areaIndex (3,5,9), true, (87779/250000)⟩, ⟨areaIndex (2,1,9), true, (162279/500000)⟩, ⟨areaIndex (2,1,7), true, (37957/125000)⟩, ⟨areaIndex (2,5,9), true, (341721/1000000)⟩, ⟨areaIndex (0,5,1), true, (329401/1000000)⟩, ⟨areaIndex (0,4,5), true, (325179/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [112, 84, 27, 44, 59], ⟨areaIndex (2,3,1), true, (110181/1000000)⟩⟩, ⟨.polynomial 32, [9, 82, 28, 19, 52], ⟨areaIndex (0,3,6), true, (6661/50000)⟩⟩, ⟨.polynomial 33, [29, 85, 109, 86, 61], ⟨areaIndex (3,1,8), true, (52577/500000)⟩⟩, ⟨.polynomial 34, [102, 87, 2, 90, 29], ⟨areaIndex (2,3,5), true, (108391/1000000)⟩⟩, ⟨.polynomial 35, [91, 1, 89, 88, 30], ⟨areaIndex (3,5,8), true, (10753/100000)⟩⟩, ⟨.polynomial 36, [32, 78, 11, 86, 56], ⟨areaIndex (0,1,6), true, (129503/1000000)⟩⟩, ⟨.polynomial 37, [33, 78, 12, 7, 57], ⟨areaIndex (0,1,7), true, (148477/1000000)⟩⟩, ⟨.polynomial 5, [6, 80, 101, 88, 58], ⟨areaIndex (2,1,6), true, (27177/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,1,6), true, (27177/250000)⟩, ⟨areaIndex (0,1,7), true, (148477/1000000)⟩, ⟨areaIndex (0,1,6), true, (129503/1000000)⟩, ⟨areaIndex (3,5,8), true, (10753/100000)⟩, ⟨areaIndex (2,3,5), true, (108391/1000000)⟩, ⟨areaIndex (3,1,8), true, (52577/500000)⟩, ⟨areaIndex (0,3,6), true, (6661/50000)⟩, ⟨areaIndex (2,3,1), true, (110181/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [0, 111, 21, 14, 12, 112, 71], ⟨areaIndex (1,6,7), true, (13109/125000)⟩⟩, ⟨.polynomial 39, [1, 111, 97, 15, 12, 113, 72], ⟨areaIndex (1,6,9), true, (66049/500000)⟩⟩, ⟨.polynomial 8, [81, 109, 10, 106, 12, 105, 61], ⟨areaIndex (2,4,9), true, (24307/100000)⟩⟩, ⟨.polynomial 10, [18, 99, 115, 0, 116, 16, 71], ⟨areaIndex (4,5,6), true, (36757/250000)⟩⟩, ⟨.polynomial 40, [116, 12, 81, 39, 114, 93, 63], ⟨areaIndex (0,6,9), true, (20091/125000)⟩⟩, ⟨.polynomial 11, [82, 12, 101, 97, 18, 94, 61], ⟨areaIndex (2,5,6), true, (46037/250000)⟩⟩, ⟨.polynomial 13, [10, 4, 98, 102, 13, 83, 67], ⟨areaIndex (3,6,9), true, (130581/1000000)⟩⟩, ⟨.polynomial 41, [23, 81, 21, 94, 42, 83, 66], ⟨areaIndex (0,7,9), true, (58069/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,7,9), true, (58069/500000)⟩, ⟨areaIndex (3,6,9), true, (130581/1000000)⟩, ⟨areaIndex (2,5,6), true, (46037/250000)⟩, ⟨areaIndex (0,6,9), true, (20091/125000)⟩, ⟨areaIndex (4,5,6), true, (36757/250000)⟩, ⟨areaIndex (2,4,9), true, (24307/100000)⟩, ⟨areaIndex (1,6,9), true, (66049/500000)⟩, ⟨areaIndex (1,6,7), true, (13109/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [12, 82, 110, 95, 15, 84, 67], ⟨areaIndex (2,7,9), true, (24207/250000)⟩⟩, ⟨.polynomial 42, [29, 4, 105], ⟨areaIndex (0,2,9), true, (75233/200000)⟩⟩, ⟨.polynomial 43, [16, 122, 36], ⟨areaIndex (0,3,5), true, (472757/1000000)⟩⟩, ⟨.polynomial 44, [17, 119, 36], ⟨areaIndex (0,3,7), true, (87859/250000)⟩⟩, ⟨.polynomial 15, [125, 124, 8], ⟨areaIndex (0,4,5), true, (83257/250000)⟩⟩, ⟨.polynomial 16, [124, 14, 93], ⟨areaIndex (0,5,1), true, (334477/1000000)⟩⟩, ⟨.polynomial 45, [125, 6, 90], ⟨areaIndex (0,5,9), true, (151069/500000)⟩⟩, ⟨.polynomial 17, [15, 111, 13], ⟨areaIndex (2,1,9), true, (166903/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,1,9), true, (166903/500000)⟩, ⟨areaIndex (0,5,9), true, (151069/500000)⟩, ⟨areaIndex (0,5,1), true, (334477/1000000)⟩, ⟨areaIndex (0,4,5), true, (83257/250000)⟩, ⟨areaIndex (0,3,7), true, (87859/250000)⟩, ⟨areaIndex (0,3,5), true, (472757/1000000)⟩, ⟨areaIndex (0,2,9), true, (75233/200000)⟩, ⟨areaIndex (2,7,9), true, (24207/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [105, 41, 15], ⟨areaIndex (3,1,7), true, (20193/62500)⟩⟩, ⟨.polynomial 46, [97, 95, 16], ⟨areaIndex (5,1,6), true, (36359/125000)⟩⟩, ⟨.polynomial 20, [4], ⟨areaIndex (0,3,1), true, (334477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [48, 40, 127, 39, 128, 3, 93], ⟨areaIndex (1,6,9), true, (66617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [88, 116, 15, 40, 8, 39, 107], ⟨areaIndex (3,6,7), true, (136487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [89, 117, 16, 41, 8, 125, 105], ⟨areaIndex (4,5,6), true, (150679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [86, 105, 24, 135, 142, 129, 29], ⟨areaIndex (2,3,6), true, (95121/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [83, 3, 119, 23, 27, 115, 33], ⟨areaIndex (3,5,6), true, (248853/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,5,6), true, (248853/1000000)⟩, ⟨areaIndex (2,3,6), true, (95121/1000000)⟩, ⟨areaIndex (4,5,6), true, (150679/1000000)⟩, ⟨areaIndex (3,6,7), true, (136487/1000000)⟩, ⟨areaIndex (1,6,9), true, (66617/500000)⟩, ⟨areaIndex (0,3,1), true, (334477/1000000)⟩, ⟨areaIndex (5,1,6), true, (36359/125000)⟩, ⟨areaIndex (3,1,7), true, (20193/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [84, 4, 120, 24, 85, 103], ⟨areaIndex (5,1,6), false, (527629/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [84, 7, 114, 1, 14, 6], ⟨areaIndex (0,3,6), true, (1161/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [85, 8, 115, 2, 33, 128], ⟨areaIndex (2,1,6), true, (110201/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [86, 9, 116, 3, 86], ⟨areaIndex (3,5,6), false, (492623/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [87, 108, 11, 45, 9, 14], ⟨areaIndex (0,1,7), true, (79391/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [87, 105, 116, 46, 6, 23, 125], ⟨areaIndex (2,6,7), true, (104519/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,2, false⟩, [86, 10, 23, 119, 150, 149, 20], ⟨areaIndex (0,2,6), true, (26233/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [6, 30, 109, 111, 35, 38, 8], ⟨areaIndex (2,3,7), true, (100413/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,7), true, (100413/1000000)⟩, ⟨areaIndex (0,2,6), true, (26233/200000)⟩, ⟨areaIndex (2,6,7), true, (104519/1000000)⟩, ⟨areaIndex (0,1,7), true, (79391/500000)⟩, ⟨areaIndex (3,5,6), false, (492623/1000000)⟩, ⟨areaIndex (2,1,6), true, (110201/1000000)⟩, ⟨areaIndex (0,3,6), true, (1161/8000)⟩, ⟨areaIndex (5,1,6), false, (527629/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [7, 31, 110, 112, 134, 26], ⟨areaIndex (2,5,7), true, (77391/500000)⟩⟩, ⟨.polynomial 22, [7, 145, 9], ⟨areaIndex (0,3,5), true, (243489/500000)⟩⟩, ⟨.polynomial 23, [147, 146, 12], ⟨areaIndex (0,4,5), true, (336679/1000000)⟩⟩, ⟨.polynomial 24, [146, 6, 115], ⟨areaIndex (0,5,1), true, (172391/500000)⟩⟩, ⟨.polynomial 25, [3, 27, 112], ⟨areaIndex (2,5,9), true, (34461/100000)⟩⟩, ⟨.polynomial 26, [10, 7, 36], ⟨areaIndex (2,1,7), true, (39949/125000)⟩⟩, ⟨.polynomial 27, [11, 134, 18], ⟨areaIndex (2,1,9), true, (67287/200000)⟩⟩, ⟨.polynomial 29, [128, 18, 38], ⟨areaIndex (3,1,7), true, (334359/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,1,7), true, (334359/1000000)⟩, ⟨areaIndex (2,1,9), true, (67287/200000)⟩, ⟨areaIndex (2,1,7), true, (39949/125000)⟩, ⟨areaIndex (2,5,9), true, (34461/100000)⟩, ⟨areaIndex (0,5,1), true, (172391/500000)⟩, ⟨areaIndex (0,4,5), true, (336679/1000000)⟩, ⟨areaIndex (0,3,5), true, (243489/500000)⟩, ⟨areaIndex (2,5,7), true, (77391/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [129, 33, 20], ⟨areaIndex (3,1,9), true, (71363/200000)⟩⟩, ⟨.polynomial 31, [161, 133, 22, 45, 108], ⟨areaIndex (2,3,1), true, (114999/1000000)⟩⟩, ⟨.polynomial 32, [8, 131, 23, 18, 101], ⟨areaIndex (0,3,6), true, (73317/500000)⟩⟩, ⟨.polynomial 33, [24, 46, 158, 135, 110], ⟨areaIndex (3,1,8), true, (11467/100000)⟩⟩, ⟨.polynomial 3, [2, 47, 149, 136, 101], ⟨areaIndex (2,3,5), true, (5573/50000)⟩⟩, ⟨.polynomial 35, [140, 1, 138, 137, 79], ⟨areaIndex (3,5,8), true, (2729/25000)⟩⟩, ⟨.polynomial 4, [12, 126, 157, 138, 109], ⟨areaIndex (3,5,7), true, (166413/1000000)⟩⟩, ⟨.polynomial 36, [28, 29, 11, 136, 106], ⟨areaIndex (0,1,6), true, (147581/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,1,6), true, (147581/1000000)⟩, ⟨areaIndex (3,5,7), true, (166413/1000000)⟩, ⟨areaIndex (3,5,8), true, (2729/25000)⟩, ⟨areaIndex (2,3,5), true, (5573/50000)⟩, ⟨areaIndex (3,1,8), true, (11467/100000)⟩, ⟨areaIndex (0,3,6), true, (73317/500000)⟩, ⟨areaIndex (2,3,1), true, (114999/1000000)⟩, ⟨areaIndex (3,1,9), true, (71363/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [29, 128, 12, 8, 107], ⟨areaIndex (0,1,7), true, (83507/500000)⟩⟩, ⟨.polynomial 5, [7, 31, 151, 138, 108], ⟨areaIndex (2,1,6), true, (111799/1000000)⟩⟩, ⟨.polynomial 38, [0, 161, 20, 14, 12, 162, 121], ⟨areaIndex (1,6,7), true, (11037/100000)⟩⟩, ⟨.polynomial 39, [1, 36, 147, 15, 12, 163, 122], ⟨areaIndex (1,6,9), true, (14077/100000)⟩⟩, ⟨.polynomial 47, [24, 112, 144, 148, 141, 15, 34], ⟨areaIndex (2,3,9), false, (642737/1000000)⟩⟩, ⟨.polynomial 40, [165, 12, 130, 34, 38, 142, 112], ⟨areaIndex (0,6,9), true, (88193/500000)⟩⟩, ⟨.polynomial 11, [131, 12, 150, 146, 17, 143, 110], ⟨areaIndex (2,5,6), true, (93243/500000)⟩⟩, ⟨.polynomial 13, [10, 3, 147, 151, 13, 132, 116], ⟨areaIndex (3,6,9), true, (133817/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,6,9), true, (133817/1000000)⟩, ⟨areaIndex (2,5,6), true, (93243/500000)⟩, ⟨areaIndex (0,6,9), true, (88193/500000)⟩, ⟨areaIndex (2,3,9), false, (642737/1000000)⟩, ⟨areaIndex (1,6,9), true, (14077/100000)⟩, ⟨areaIndex (1,6,7), true, (11037/100000)⟩, ⟨areaIndex (2,1,6), true, (111799/1000000)⟩, ⟨areaIndex (0,1,7), true, (83507/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [22, 130, 20, 143, 37, 132, 115], ⟨areaIndex (0,7,9), true, (123743/1000000)⟩⟩, ⟨.polynomial 14, [12, 131, 159, 144, 15, 133, 116], ⟨areaIndex (2,7,9), true, (1526/15625)⟩⟩, ⟨.polynomial 42, [27, 4, 154], ⟨areaIndex (0,2,9), true, (400551/1000000)⟩⟩, ⟨.polynomial 43, [16, 171, 35], ⟨areaIndex (0,3,5), true, (488487/1000000)⟩⟩, ⟨.polynomial 44, [17, 168, 39], ⟨areaIndex (0,3,7), true, (376121/1000000)⟩⟩, ⟨.polynomial 16, [172, 12, 141], ⟨areaIndex (0,5,1), true, (176507/500000)⟩⟩, ⟨.polynomial 45, [173, 5, 138], ⟨areaIndex (0,5,9), true, (309743/1000000)⟩⟩, ⟨.polynomial 18, [16, 150, 139], ⟨areaIndex (3,5,9), true, (352413/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,9), true, (352413/1000000)⟩, ⟨areaIndex (0,5,9), true, (309743/1000000)⟩, ⟨areaIndex (0,5,1), true, (176507/500000)⟩, ⟨areaIndex (0,3,7), true, (376121/1000000)⟩, ⟨areaIndex (0,3,5), true, (488487/1000000)⟩, ⟨areaIndex (0,2,9), true, (400551/1000000)⟩, ⟨areaIndex (2,7,9), true, (1526/15625)⟩, ⟨areaIndex (0,7,9), true, (123743/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [153, 43, 13], ⟨areaIndex (3,1,7), true, (339857/1000000)⟩⟩, ⟨.polynomial 48, [154, 9, 13], ⟨areaIndex (3,1,9), true, (367587/1000000)⟩⟩, ⟨.polynomial 46, [146, 144, 15], ⟨areaIndex (5,1,6), true, (29637/100000)⟩⟩, ⟨.polynomial 20, [5], ⟨areaIndex (0,3,1), true, (176507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,3, true⟩, [136, 164, 14, 37, 140, 15], ⟨areaIndex (2,3,6), false, (411949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [137, 165, 15, 38, 8, 37, 156], ⟨areaIndex (3,6,7), true, (141017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [138, 166, 16, 39, 35, 174, 154], ⟨areaIndex (4,5,6), true, (15311/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [135, 154, 23, 184, 191, 178, 29], ⟨areaIndex (2,3,6), true, (95717/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,6), true, (95717/1000000)⟩, ⟨areaIndex (4,5,6), true, (15311/100000)⟩, ⟨areaIndex (3,6,7), true, (141017/1000000)⟩, ⟨areaIndex (2,3,6), false, (411949/1000000)⟩, ⟨areaIndex (0,3,1), true, (176507/500000)⟩, ⟨areaIndex (5,1,6), true, (29637/100000)⟩, ⟨areaIndex (3,1,9), true, (367587/1000000)⟩, ⟨areaIndex (3,1,7), true, (339857/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [135, 152, 23, 183, 12, 164], ⟨areaIndex (3,5,7), true, (1333/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [136, 153, 24, 184, 5, 132], ⟨areaIndex (3,1,7), false, (115947/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [134, 22, 170, 24, 29, 166, 10], ⟨areaIndex (3,5,6), true, (126193/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [135, 23, 171, 25, 136, 154], ⟨areaIndex (5,1,6), false, (261311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [135, 9, 165, 1, 16, 8], ⟨areaIndex (0,3,6), true, (3837/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [136, 10, 166, 2, 35, 179], ⟨areaIndex (2,1,6), true, (112521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [137, 11, 167, 3, 137], ⟨areaIndex (3,5,6), false, (3897/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [138, 159, 14, 6, 11, 17], ⟨areaIndex (0,1,7), true, (2724/15625)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,7), true, (2724/15625)⟩, ⟨areaIndex (3,5,6), false, (3897/8000)⟩, ⟨areaIndex (2,1,6), true, (112521/1000000)⟩, ⟨areaIndex (0,3,6), true, (3837/25000)⟩, ⟨areaIndex (5,1,6), false, (261311/500000)⟩, ⟨areaIndex (3,5,6), true, (126193/500000)⟩, ⟨areaIndex (3,1,7), false, (115947/200000)⟩, ⟨areaIndex (3,5,7), true, (1333/8000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [138, 156, 167, 7, 8, 25, 176], ⟨areaIndex (2,6,7), true, (104881/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,2, false⟩, [137, 29, 25, 170, 201, 200, 22], ⟨areaIndex (0,2,6), true, (33613/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [6, 31, 160, 162, 37, 40, 10], ⟨areaIndex (2,3,7), true, (12809/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [7, 32, 161, 163, 185, 28], ⟨areaIndex (2,5,7), true, (156681/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [8, 33, 162, 164, 176, 9], ⟨areaIndex (3,5,7), true, (21051/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [9, 34, 163, 165, 6, 174], ⟨areaIndex (3,6,7), false, (29721/100000)⟩⟩, ⟨.polynomial 49, [4, 194, 5], ⟨areaIndex (0,2,7), true, (332333/1000000)⟩⟩, ⟨.polynomial 22, [10, 199, 12], ⟨areaIndex (0,3,5), true, (249433/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,5), true, (249433/500000)⟩, ⟨areaIndex (0,2,7), true, (332333/1000000)⟩, ⟨areaIndex (3,6,7), false, (29721/100000)⟩, ⟨areaIndex (3,5,7), true, (21051/125000)⟩, ⟨areaIndex (2,5,7), true, (156681/1000000)⟩, ⟨areaIndex (2,3,7), true, (12809/125000)⟩, ⟨areaIndex (0,2,6), true, (33613/250000)⟩, ⟨areaIndex (2,6,7), true, (104881/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 23, [201, 200, 17], ⟨areaIndex (0,4,5), true, (33911/100000)⟩⟩, ⟨.polynomial 24, [200, 9, 169], ⟨areaIndex (0,5,1), true, (22521/62500)⟩⟩, ⟨.polynomial 25, [6, 32, 166], ⟨areaIndex (2,5,9), true, (69469/200000)⟩⟩, ⟨.polynomial 26, [13, 10, 40], ⟨areaIndex (2,1,7), true, (81943/250000)⟩⟩, ⟨.polynomial 27, [14, 188, 40], ⟨areaIndex (2,1,9), true, (346291/1000000)⟩⟩, ⟨.polynomial 28, [8, 180, 169], ⟨areaIndex (3,5,9), true, (44301/125000)⟩⟩, ⟨.polynomial 29, [183, 24, 43], ⟨areaIndex (3,1,7), true, (344387/1000000)⟩⟩, ⟨.polynomial 31, [215, 187, 27, 50, 162], ⟨areaIndex (2,3,1), true, (118527/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,3,1), true, (118527/1000000)⟩, ⟨areaIndex (3,1,7), true, (344387/1000000)⟩, ⟨areaIndex (3,5,9), true, (44301/125000)⟩, ⟨areaIndex (2,1,9), true, (346291/1000000)⟩, ⟨areaIndex (2,1,7), true, (81943/250000)⟩, ⟨areaIndex (2,5,9), true, (69469/200000)⟩, ⟨areaIndex (0,5,1), true, (22521/62500)⟩, ⟨areaIndex (0,4,5), true, (33911/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [8, 185, 28, 21, 155], ⟨areaIndex (0,3,6), true, (77291/500000)⟩⟩, ⟨.polynomial 33, [29, 51, 212, 189, 164], ⟨areaIndex (3,1,8), true, (117601/1000000)⟩⟩, ⟨.polynomial 3, [2, 52, 203, 190, 155], ⟨areaIndex (2,3,5), true, (11229/100000)⟩⟩, ⟨.polynomial 35, [194, 1, 192, 191, 133], ⟨areaIndex (3,5,8), true, (54831/500000)⟩⟩, ⟨.polynomial 36, [32, 33, 10, 189, 159], ⟨areaIndex (0,1,6), true, (78799/500000)⟩⟩, ⟨.polynomial 37, [33, 181, 11, 6, 160], ⟨areaIndex (0,1,7), true, (179037/1000000)⟩⟩, ⟨.polynomial 5, [6, 35, 204, 191, 161], ⟨areaIndex (2,1,6), true, (56857/500000)⟩⟩, ⟨.polynomial 38, [0, 214, 22, 13, 11, 215, 174], ⟨areaIndex (1,6,7), true, (28569/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (28569/250000)⟩, ⟨areaIndex (2,1,6), true, (56857/500000)⟩, ⟨areaIndex (0,1,7), true, (179037/1000000)⟩, ⟨areaIndex (0,1,6), true, (78799/500000)⟩, ⟨areaIndex (3,5,8), true, (54831/500000)⟩, ⟨areaIndex (2,3,5), true, (11229/100000)⟩, ⟨areaIndex (3,1,8), true, (117601/1000000)⟩, ⟨areaIndex (0,3,6), true, (77291/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 39, [1, 41, 200, 14, 11, 216, 175], ⟨areaIndex (1,6,9), true, (146287/1000000)⟩⟩, ⟨.polynomial 47, [26, 165, 197, 201, 194, 14, 38], ⟨areaIndex (2,3,9), false, (309639/500000)⟩⟩, ⟨.polynomial 50, [25, 38, 214, 10, 19, 195, 32], ⟨areaIndex (0,2,6), true, (13619/100000)⟩⟩, ⟨.polynomial 40, [219, 41, 184, 39, 44, 196, 166], ⟨areaIndex (0,6,9), true, (46059/250000)⟩⟩, ⟨.polynomial 11, [185, 12, 204, 200, 17, 197, 164], ⟨areaIndex (2,5,6), true, (188281/1000000)⟩⟩, ⟨.polynomial 13, [10, 4, 201, 205, 13, 186, 170], ⟨areaIndex (3,6,9), true, (135867/1000000)⟩⟩, ⟨.polynomial 41, [22, 184, 20, 197, 42, 186, 169], ⟨areaIndex (0,7,9), true, (128621/1000000)⟩⟩, ⟨.polynomial 14, [12, 185, 213, 198, 15, 187, 170], ⟨areaIndex (2,7,9), true, (98127/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,7,9), true, (98127/1000000)⟩, ⟨areaIndex (0,7,9), true, (128621/1000000)⟩, ⟨areaIndex (3,6,9), true, (135867/1000000)⟩, ⟨areaIndex (2,5,6), true, (188281/1000000)⟩, ⟨areaIndex (0,6,9), true, (46059/250000)⟩, ⟨areaIndex (0,2,6), true, (13619/100000)⟩, ⟨areaIndex (2,3,9), false, (309639/500000)⟩, ⟨areaIndex (1,6,9), true, (146287/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 43, [15, 224, 37], ⟨areaIndex (0,3,5), true, (7812/15625)⟩⟩, ⟨.polynomial 44, [16, 221, 43], ⟨areaIndex (0,3,7), true, (388599/1000000)⟩⟩, ⟨.polynomial 16, [225, 12, 194], ⟨areaIndex (0,5,1), true, (365037/1000000)⟩⟩, ⟨.polynomial 45, [226, 4, 191], ⟨areaIndex (0,5,9), true, (314621/1000000)⟩⟩, ⟨.polynomial 19, [205, 46, 12], ⟨areaIndex (3,1,7), true, (348293/1000000)⟩⟩, ⟨.polynomial 48, [206, 7, 12], ⟨areaIndex (3,1,9), true, (187577/500000)⟩⟩, ⟨.polynomial 46, [198, 196, 14], ⟨areaIndex (5,1,6), true, (75069/250000)⟩⟩, ⟨.polynomial 51, [33, 50], ⟨areaIndex (2,3,7), false, (497579/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,7), false, (497579/1000000)⟩, ⟨areaIndex (5,1,6), true, (75069/250000)⟩, ⟨areaIndex (3,1,9), true, (187577/500000)⟩, ⟨areaIndex (3,1,7), true, (348293/1000000)⟩, ⟨areaIndex (0,5,9), true, (314621/1000000)⟩, ⟨areaIndex (0,5,1), true, (365037/1000000)⟩, ⟨areaIndex (0,3,7), true, (388599/1000000)⟩, ⟨areaIndex (0,3,5), true, (7812/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [5], ⟨areaIndex (0,3,1), true, (365037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,3, true⟩, [189, 217, 13, 14, 193, 15], ⟨areaIndex (2,3,6), false, (24439/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [190, 218, 14, 15, 8, 39, 209], ⟨areaIndex (3,6,7), true, (143793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [191, 219, 15, 16, 34, 227, 207], ⟨areaIndex (4,5,6), true, (6177/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [188, 207, 23, 237, 244, 231, 28], ⟨areaIndex (2,3,6), true, (12019/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [188, 205, 23, 236, 4, 184], ⟨areaIndex (3,1,7), false, (578041/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [187, 7, 23, 17, 231, 26, 28], ⟨areaIndex (3,6,8), true, (4031/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [187, 22, 223, 24, 28, 219, 33], ⟨areaIndex (3,5,6), true, (254113/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,6), true, (254113/1000000)⟩, ⟨areaIndex (3,6,8), true, (4031/40000)⟩, ⟨areaIndex (3,1,7), false, (578041/1000000)⟩, ⟨areaIndex (2,3,6), true, (12019/125000)⟩, ⟨areaIndex (4,5,6), true, (6177/40000)⟩, ⟨areaIndex (3,6,7), true, (143793/1000000)⟩, ⟨areaIndex (2,3,6), false, (24439/62500)⟩, ⟨areaIndex (0,3,1), true, (365037/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [188, 23, 224, 25, 189, 207], ⟨areaIndex (5,1,6), false, (3247/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [188, 10, 218, 1, 16, 8], ⟨areaIndex (0,3,6), true, (993/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [189, 11, 219, 2, 34, 232], ⟨areaIndex (2,1,6), true, (57121/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [190, 12, 220, 3, 190], ⟨areaIndex (3,5,6), false, (483219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [191, 212, 15, 47, 11, 17], ⟨areaIndex (0,1,7), true, (183787/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [191, 209, 220, 48, 8, 24, 229], ⟨areaIndex (2,6,7), true, (105157/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 30, 212, 214, 35, 38, 9], ⟨areaIndex (2,3,7), true, (103707/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [6, 31, 213, 215, 237, 26], ⟨areaIndex (2,5,7), true, (78969/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,7), true, (78969/500000)⟩, ⟨areaIndex (2,3,7), true, (103707/1000000)⟩, ⟨areaIndex (2,6,7), true, (105157/1000000)⟩, ⟨areaIndex (0,1,7), true, (183787/1000000)⟩, ⟨areaIndex (3,5,6), false, (483219/1000000)⟩, ⟨areaIndex (2,1,6), true, (57121/500000)⟩, ⟨areaIndex (0,3,6), true, (993/6250)⟩, ⟨areaIndex (5,1,6), false, (3247/6250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 32, 214, 216, 228, 8], ⟨areaIndex (3,5,7), true, (169723/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [8, 33, 215, 217, 5, 226], ⟨areaIndex (3,6,7), false, (4587/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [9, 34, 216, 218, 38, 40, 11], ⟨areaIndex (3,7,8), true, (105741/1000000)⟩⟩, ⟨.polynomial 49, [32, 247, 5], ⟨areaIndex (0,2,7), true, (334347/1000000)⟩⟩, ⟨.polynomial 22, [10, 252, 12], ⟨areaIndex (0,3,5), true, (505993/1000000)⟩⟩, ⟨.polynomial 52, [11, 249, 18], ⟨areaIndex (0,3,7), true, (395673/1000000)⟩⟩, ⟨.polynomial 53, [12, 34, 32], ⟨areaIndex (0,3,9), true, (478983/1000000)⟩⟩, ⟨.polynomial 23, [256, 255, 19], ⟨areaIndex (0,4,5), true, (13617/40000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,5), true, (13617/40000)⟩, ⟨areaIndex (0,3,9), true, (478983/1000000)⟩, ⟨areaIndex (0,3,7), true, (395673/1000000)⟩, ⟨areaIndex (0,3,5), true, (505993/1000000)⟩, ⟨areaIndex (0,2,7), true, (334347/1000000)⟩, ⟨areaIndex (3,7,8), true, (105741/1000000)⟩, ⟨areaIndex (3,6,7), false, (4587/15625)⟩, ⟨areaIndex (3,5,7), true, (169723/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [255, 11, 224], ⟨areaIndex (0,5,1), true, (369787/1000000)⟩⟩, ⟨.polynomial 25, [9, 33, 221], ⟨areaIndex (2,5,9), true, (69813/200000)⟩⟩, ⟨.polynomial 26, [15, 12, 42], ⟨areaIndex (2,1,7), true, (13347/40000)⟩⟩, ⟨.polynomial 27, [16, 243, 42], ⟨areaIndex (2,1,9), true, (353529/1000000)⟩⟩, ⟨.polynomial 28, [11, 235, 224], ⟨areaIndex (3,5,9), true, (355723/1000000)⟩⟩, ⟨.polynomial 29, [238, 26, 45], ⟨areaIndex (3,1,7), true, (351069/1000000)⟩⟩, ⟨.polynomial 31, [270, 242, 29, 51, 217], ⟨areaIndex (2,3,1), true, (60201/500000)⟩⟩, ⟨.polynomial 54, [271, 12, 9, 256, 31], ⟨areaIndex (0,3,8), true, (23429/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,8), true, (23429/250000)⟩, ⟨areaIndex (2,3,1), true, (60201/500000)⟩, ⟨areaIndex (3,1,7), true, (351069/1000000)⟩, ⟨areaIndex (3,5,9), true, (355723/1000000)⟩, ⟨areaIndex (2,1,9), true, (353529/1000000)⟩, ⟨areaIndex (2,1,7), true, (13347/40000)⟩, ⟨areaIndex (2,5,9), true, (69813/200000)⟩, ⟨areaIndex (0,5,1), true, (369787/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [11, 241, 31, 24, 211], ⟨areaIndex (0,3,6), true, (159519/1000000)⟩⟩, ⟨.polynomial 33, [32, 53, 1, 245, 220], ⟨areaIndex (3,1,8), true, (59937/500000)⟩⟩, ⟨.polynomial 3, [3, 54, 259, 246, 211], ⟨areaIndex (2,3,5), true, (56337/500000)⟩⟩, ⟨.polynomial 35, [250, 1, 248, 247, 189], ⟨areaIndex (3,5,8), true, (110051/1000000)⟩⟩, ⟨.polynomial 36, [35, 37, 11, 245, 215], ⟨areaIndex (0,1,6), true, (164293/1000000)⟩⟩, ⟨.polynomial 37, [36, 237, 12, 7, 216], ⟨areaIndex (0,1,7), true, (37369/200000)⟩⟩, ⟨.polynomial 5, [7, 39, 260, 247, 217], ⟨areaIndex (2,1,6), true, (28721/250000)⟩⟩, ⟨.polynomial 38, [0, 270, 25, 14, 12, 271, 230], ⟨areaIndex (1,6,7), true, (58407/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,6,7), true, (58407/500000)⟩, ⟨areaIndex (2,1,6), true, (28721/250000)⟩, ⟨areaIndex (0,1,7), true, (37369/200000)⟩, ⟨areaIndex (0,1,6), true, (164293/1000000)⟩, ⟨areaIndex (3,5,8), true, (110051/1000000)⟩, ⟨areaIndex (2,3,5), true, (56337/500000)⟩, ⟨areaIndex (3,1,8), true, (59937/500000)⟩, ⟨areaIndex (0,3,6), true, (159519/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 39, [1, 44, 256, 15, 12, 272, 231], ⟨areaIndex (1,6,9), true, (74937/500000)⟩⟩, ⟨.polynomial 47, [29, 221, 253, 257, 250, 15, 42], ⟨areaIndex (2,3,9), false, (301601/500000)⟩⟩, ⟨.polynomial 50, [28, 41, 270, 11, 22, 251, 36], ⟨areaIndex (0,2,6), true, (139571/1000000)⟩⟩, ⟨.polynomial 40, [275, 45, 240, 42, 47, 252, 222], ⟨areaIndex (0,6,9), true, (23673/125000)⟩⟩, ⟨.polynomial 11, [241, 13, 260, 256, 18, 253, 220], ⟨areaIndex (2,5,6), true, (189271/1000000)⟩⟩, ⟨.polynomial 55, [23, 244, 252, 20, 22, 245, 224], ⟨areaIndex (0,7,9), true, (132041/1000000)⟩⟩, ⟨.polynomial 13, [11, 5, 258, 262, 15, 243, 227], ⟨areaIndex (3,6,9), true, (137039/1000000)⟩⟩, ⟨.polynomial 14, [12, 241, 269, 254, 16, 243, 226], ⟨areaIndex (2,7,9), true, (49183/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,7,9), true, (49183/500000)⟩, ⟨areaIndex (3,6,9), true, (137039/1000000)⟩, ⟨areaIndex (0,7,9), true, (132041/1000000)⟩, ⟨areaIndex (2,5,6), true, (189271/1000000)⟩, ⟨areaIndex (0,6,9), true, (23673/125000)⟩, ⟨areaIndex (0,2,6), true, (139571/1000000)⟩, ⟨areaIndex (2,3,9), false, (301601/500000)⟩, ⟨areaIndex (1,6,9), true, (74937/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [15, 280, 40], ⟨areaIndex (0,3,5), true, (63329/125000)⟩⟩, ⟨.polynomial 44, [16, 277, 46], ⟨areaIndex (0,3,7), true, (49539/125000)⟩⟩, ⟨.polynomial 16, [281, 12, 250], ⟨areaIndex (0,5,1), true, (74569/200000)⟩⟩, ⟨.polynomial 45, [282, 5, 247], ⟨areaIndex (0,5,9), true, (318041/1000000)⟩⟩, ⟨.polynomial 19, [261, 49, 12], ⟨areaIndex (3,1,7), true, (353607/1000000)⟩⟩, ⟨.polynomial 48, [262, 6, 12], ⟨areaIndex (3,1,9), true, (379913/1000000)⟩⟩, ⟨.polynomial 46, [254, 252, 14], ⟨areaIndex (5,1,6), true, (151407/500000)⟩⟩, ⟨.polynomial 51, [37, 53], ⟨areaIndex (2,3,7), false, (475209/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,7), false, (475209/1000000)⟩, ⟨areaIndex (5,1,6), true, (151407/500000)⟩, ⟨areaIndex (3,1,9), true, (379913/1000000)⟩, ⟨areaIndex (3,1,7), true, (353607/1000000)⟩, ⟨areaIndex (0,5,9), true, (318041/1000000)⟩, ⟨areaIndex (0,5,1), true, (74569/200000)⟩, ⟨areaIndex (0,3,7), true, (49539/125000)⟩, ⟨areaIndex (0,3,5), true, (63329/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 20, [5], ⟨areaIndex (0,3,1), true, (74569/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,3, true⟩, [245, 273, 13, 14, 249, 15], ⟨areaIndex (2,3,6), false, (23581/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [246, 274, 14, 15, 8, 43, 265], ⟨areaIndex (3,6,7), true, (14553/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [247, 275, 15, 16, 35, 283, 263], ⟨areaIndex (4,5,6), true, (155243/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [244, 263, 23, 293, 300, 287, 29], ⟨areaIndex (2,3,6), true, (1506/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [244, 261, 23, 292, 4, 240], ⟨areaIndex (3,1,7), false, (576941/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [243, 7, 23, 17, 287, 26, 28], ⟨areaIndex (3,6,8), true, (50697/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [243, 22, 279, 24, 28, 275, 34], ⟨areaIndex (3,5,6), true, (255113/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,5,6), true, (255113/1000000)⟩, ⟨areaIndex (3,6,8), true, (50697/500000)⟩, ⟨areaIndex (3,1,7), false, (576941/1000000)⟩, ⟨areaIndex (2,3,6), true, (1506/15625)⟩, ⟨areaIndex (4,5,6), true, (155243/1000000)⟩, ⟨areaIndex (3,6,7), true, (14553/100000)⟩, ⟨areaIndex (2,3,6), false, (23581/62500)⟩, ⟨areaIndex (0,3,1), true, (74569/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [244, 23, 280, 25, 245, 263], ⟨areaIndex (5,1,6), false, (4141/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [244, 10, 274, 1, 16, 8], ⟨areaIndex (0,3,6), true, (40569/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [245, 11, 275, 2, 35, 288], ⟨areaIndex (2,1,6), true, (115233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [246, 12, 276, 3, 246], ⟨areaIndex (3,5,6), false, (480681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [247, 268, 15, 51, 11, 17], ⟨areaIndex (0,1,7), true, (94989/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [247, 265, 276, 52, 8, 24, 285], ⟨areaIndex (2,6,7), true, (26327/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 30, 268, 270, 35, 39, 9], ⟨areaIndex (2,3,7), true, (167/1600)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [6, 31, 269, 271, 293, 26], ⟨areaIndex (2,5,7), true, (79347/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,7), true, (79347/500000)⟩, ⟨areaIndex (2,3,7), true, (167/1600)⟩, ⟨areaIndex (2,6,7), true, (26327/250000)⟩, ⟨areaIndex (0,1,7), true, (94989/500000)⟩, ⟨areaIndex (3,5,6), false, (480681/1000000)⟩, ⟨areaIndex (2,1,6), true, (115233/1000000)⟩, ⟨areaIndex (0,3,6), true, (40569/250000)⟩, ⟨areaIndex (5,1,6), false, (4141/8000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 32, 270, 272, 284, 8], ⟨areaIndex (3,5,7), true, (42631/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [8, 33, 271, 273, 5, 282], ⟨areaIndex (3,6,7), false, (18203/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [9, 34, 272, 274, 38, 40, 11], ⟨areaIndex (3,7,8), true, (106667/1000000)⟩⟩, ⟨.polynomial 49, [32, 303, 5], ⟨areaIndex (0,2,7), true, (337879/1000000)⟩⟩, ⟨.polynomial 22, [10, 308, 12], ⟨areaIndex (0,3,5), true, (510389/1000000)⟩⟩, ⟨.polynomial 52, [11, 305, 18], ⟨areaIndex (0,3,7), true, (200403/500000)⟩⟩, ⟨.polynomial 53, [12, 34, 31], ⟨areaIndex (0,3,9), true, (488699/1000000)⟩⟩, ⟨.polynomial 23, [312, 311, 19], ⟨areaIndex (0,4,5), true, (341243/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,5), true, (341243/1000000)⟩, ⟨areaIndex (0,3,9), true, (488699/1000000)⟩, ⟨areaIndex (0,3,7), true, (200403/500000)⟩, ⟨areaIndex (0,3,5), true, (510389/1000000)⟩, ⟨areaIndex (0,2,7), true, (337879/1000000)⟩, ⟨areaIndex (3,7,8), true, (106667/1000000)⟩, ⟨areaIndex (3,6,7), false, (18203/62500)⟩, ⟨areaIndex (3,5,7), true, (42631/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 24, [311, 11, 280], ⟨areaIndex (0,5,1), true, (187989/500000)⟩⟩, ⟨.polynomial 25, [9, 33, 277], ⟨areaIndex (2,5,9), true, (17503/50000)⟩⟩, ⟨.polynomial 26, [15, 12, 42], ⟨areaIndex (2,1,7), true, (67471/200000)⟩⟩, ⟨.polynomial 27, [16, 299, 42], ⟨areaIndex (2,1,9), true, (358107/1000000)⟩⟩, ⟨.polynomial 28, [11, 291, 280], ⟨areaIndex (3,5,9), true, (89131/250000)⟩⟩, ⟨.polynomial 29, [294, 26, 45], ⟨areaIndex (3,1,7), true, (22209/62500)⟩⟩, ⟨.polynomial 31, [326, 298, 29, 51, 273], ⟨areaIndex (2,3,1), true, (60783/500000)⟩⟩, ⟨.polynomial 54, [327, 12, 9, 312, 31], ⟨areaIndex (0,3,8), true, (49657/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,3,8), true, (49657/500000)⟩, ⟨areaIndex (2,3,1), true, (60783/500000)⟩, ⟨areaIndex (3,1,7), true, (22209/62500)⟩, ⟨areaIndex (3,5,9), true, (89131/250000)⟩, ⟨areaIndex (2,1,9), true, (358107/1000000)⟩, ⟨areaIndex (2,1,7), true, (67471/200000)⟩, ⟨areaIndex (2,5,9), true, (17503/50000)⟩, ⟨areaIndex (0,5,1), true, (187989/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [11, 297, 31, 24, 267], ⟨areaIndex (0,3,6), true, (6507/40000)⟩⟩, ⟨.polynomial 33, [32, 53, 1, 301, 276], ⟨areaIndex (3,1,8), true, (125449/1000000)⟩⟩, ⟨.polynomial 3, [3, 54, 315, 302, 267], ⟨areaIndex (2,3,5), true, (3529/31250)⟩⟩, ⟨.polynomial 35, [306, 1, 304, 303, 245], ⟨areaIndex (3,5,8), true, (55503/500000)⟩⟩, ⟨.polynomial 36, [35, 37, 11, 301, 271], ⟨areaIndex (0,1,6), true, (2636/15625)⟩⟩, ⟨.polynomial 37, [36, 293, 12, 7, 272], ⟨areaIndex (0,1,7), true, (191987/1000000)⟩⟩, ⟨.polynomial 5, [7, 39, 316, 303, 273], ⟨areaIndex (2,1,6), true, (23127/200000)⟩⟩, ⟨.polynomial 38, [0, 326, 25, 14, 12, 327, 286], ⟨areaIndex (1,6,7), true, (118437/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,7), true, (118437/1000000)⟩, ⟨areaIndex (2,1,6), true, (23127/200000)⟩, ⟨areaIndex (0,1,7), true, (191987/1000000)⟩, ⟨areaIndex (0,1,6), true, (2636/15625)⟩, ⟨areaIndex (3,5,8), true, (55503/500000)⟩, ⟨areaIndex (2,3,5), true, (3529/31250)⟩, ⟨areaIndex (3,1,8), true, (125449/1000000)⟩, ⟨areaIndex (0,3,6), true, (6507/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [1, 44, 312, 15, 12, 328, 287], ⟨areaIndex (1,6,9), true, (152241/1000000)⟩⟩, ⟨.polynomial 47, [29, 277, 309, 313, 306, 15, 42], ⟨areaIndex (2,3,9), false, (593017/1000000)⟩⟩, ⟨.polynomial 50, [28, 41, 326, 11, 22, 307, 36], ⟨areaIndex (0,2,6), true, (71057/500000)⟩⟩, ⟨.polynomial 40, [331, 45, 296, 42, 47, 308, 278], ⟨areaIndex (0,6,9), true, (192737/1000000)⟩⟩, ⟨.polynomial 11, [297, 13, 316, 312, 18, 309, 276], ⟨areaIndex (2,5,6), true, (47469/250000)⟩⟩, ⟨.polynomial 55, [23, 300, 308, 20, 22, 301, 280], ⟨areaIndex (0,7,9), true, (134273/1000000)⟩⟩, ⟨.polynomial 56, [342, 299, 11, 2, 25, 318, 293], ⟨areaIndex (3,6,9), true, (137939/1000000)⟩⟩, ⟨.polynomial 14, [12, 297, 325, 310, 16, 299, 282], ⟨areaIndex (2,7,9), true, (98517/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,7,9), true, (98517/1000000)⟩, ⟨areaIndex (3,6,9), true, (137939/1000000)⟩, ⟨areaIndex (0,7,9), true, (134273/1000000)⟩, ⟨areaIndex (2,5,6), true, (47469/250000)⟩, ⟨areaIndex (0,6,9), true, (192737/1000000)⟩, ⟨areaIndex (0,2,6), true, (71057/500000)⟩, ⟨areaIndex (2,3,9), false, (593017/1000000)⟩, ⟨areaIndex (1,6,9), true, (152241/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 42, [5, 4, 320], ⟨areaIndex (0,2,9), true, (427851/1000000)⟩⟩, ⟨.polynomial 43, [16, 337, 41], ⟨areaIndex (0,3,5), true, (127697/250000)⟩⟩, ⟨.polynomial 44, [17, 334, 47], ⟨areaIndex (0,3,7), true, (80241/200000)⟩⟩, ⟨.polynomial 16, [338, 13, 307], ⟨areaIndex (0,5,1), true, (377987/1000000)⟩⟩, ⟨.polynomial 45, [339, 6, 304], ⟨areaIndex (0,5,9), true, (320273/1000000)⟩⟩, ⟨.polynomial 19, [318, 50, 13], ⟨areaIndex (3,1,7), true, (356967/1000000)⟩⟩, ⟨.polynomial 48, [319, 7, 13], ⟨areaIndex (3,1,9), true, (19159/50000)⟩⟩, ⟨.polynomial 46, [311, 309, 15], ⟨areaIndex (5,1,6), true, (304437/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,1,6), true, (304437/1000000)⟩, ⟨areaIndex (3,1,9), true, (19159/50000)⟩, ⟨areaIndex (3,1,7), true, (356967/1000000)⟩, ⟨areaIndex (0,5,9), true, (320273/1000000)⟩, ⟨areaIndex (0,5,1), true, (377987/1000000)⟩, ⟨areaIndex (0,3,7), true, (80241/200000)⟩, ⟨areaIndex (0,3,5), true, (127697/250000)⟩, ⟨areaIndex (0,2,9), true, (427851/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [38, 54], ⟨areaIndex (2,3,7), false, (46143/100000)⟩⟩, ⟨.polynomial 20, [5], ⟨areaIndex (0,3,1), true, (377987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,3, true⟩, [302, 330, 14, 15, 306, 16], ⟨areaIndex (2,3,6), false, (368653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [303, 331, 15, 16, 8, 44, 322], ⟨areaIndex (3,6,7), true, (146607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [304, 332, 16, 17, 36, 340, 320], ⟨areaIndex (4,5,6), true, (155769/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [301, 320, 24, 350, 357, 344, 30], ⟨areaIndex (2,3,6), true, (6033/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [301, 318, 24, 349, 4, 297], ⟨areaIndex (3,1,7), false, (72027/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [300, 7, 24, 18, 344, 27, 29], ⟨areaIndex (3,6,8), true, (102821/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,8), true, (102821/1000000)⟩, ⟨areaIndex (3,1,7), false, (72027/125000)⟩, ⟨areaIndex (2,3,6), true, (6033/62500)⟩, ⟨areaIndex (4,5,6), true, (155769/1000000)⟩, ⟨areaIndex (3,6,7), true, (146607/1000000)⟩, ⟨areaIndex (2,3,6), false, (368653/1000000)⟩, ⟨areaIndex (0,3,1), true, (377987/1000000)⟩, ⟨areaIndex (2,3,7), false, (46143/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [300, 23, 336, 25, 29, 332, 35], ⟨areaIndex (3,5,6), true, (255753/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [301, 24, 337, 26, 302, 320], ⟨areaIndex (5,1,6), false, (516409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [301, 10, 331, 1, 16, 8], ⟨areaIndex (0,3,6), true, (16449/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [302, 11, 332, 2, 36, 345], ⟨areaIndex (2,1,6), true, (5793/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [303, 12, 333, 3, 303], ⟨areaIndex (3,5,6), false, (239529/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [304, 325, 15, 52, 11, 17], ⟨areaIndex (0,1,7), true, (194047/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [304, 322, 333, 53, 8, 25, 342], ⟨areaIndex (2,6,7), true, (527/5000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 31, 325, 327, 36, 40, 9], ⟨areaIndex (2,3,7), true, (52399/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,7), true, (52399/500000)⟩, ⟨areaIndex (2,6,7), true, (527/5000)⟩, ⟨areaIndex (0,1,7), true, (194047/1000000)⟩, ⟨areaIndex (3,5,6), false, (239529/500000)⟩, ⟨areaIndex (2,1,6), true, (5793/50000)⟩, ⟨areaIndex (0,3,6), true, (16449/100000)⟩, ⟨areaIndex (5,1,6), false, (516409/1000000)⟩, ⟨areaIndex (3,5,6), true, (255753/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [6, 32, 326, 328, 350, 27], ⟨areaIndex (2,5,7), true, (159177/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 33, 327, 329, 341, 8], ⟨areaIndex (3,5,7), true, (1069/6250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [8, 34, 328, 330, 5, 339], ⟨areaIndex (3,6,7), false, (289763/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [9, 35, 329, 331, 39, 41, 11], ⟨areaIndex (3,7,8), true, (108773/1000000)⟩⟩, ⟨.polynomial 49, [33, 360, 5], ⟨areaIndex (0,2,7), true, (170257/500000)⟩⟩, ⟨.polynomial 22, [10, 365, 12], ⟨areaIndex (0,3,5), true, (513243/1000000)⟩⟩, ⟨.polynomial 52, [11, 362, 18], ⟨areaIndex (0,3,7), true, (404097/1000000)⟩⟩, ⟨.polynomial 53, [12, 35, 32], ⟨areaIndex (0,3,9), true, (247583/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,9), true, (247583/500000)⟩, ⟨areaIndex (0,3,7), true, (404097/1000000)⟩, ⟨areaIndex (0,3,5), true, (513243/1000000)⟩, ⟨areaIndex (0,2,7), true, (170257/500000)⟩, ⟨areaIndex (3,7,8), true, (108773/1000000)⟩, ⟨areaIndex (3,6,7), false, (289763/1000000)⟩, ⟨areaIndex (3,5,7), true, (1069/6250)⟩, ⟨areaIndex (2,5,7), true, (159177/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 23, [369, 368, 19], ⟨areaIndex (0,4,5), true, (341769/1000000)⟩⟩, ⟨.polynomial 24, [368, 11, 337], ⟨areaIndex (0,5,1), true, (380047/1000000)⟩⟩, ⟨.polynomial 25, [9, 34, 334], ⟨areaIndex (2,5,9), true, (175347/500000)⟩⟩, ⟨.polynomial 26, [15, 12, 43], ⟨areaIndex (2,1,7), true, (339697/1000000)⟩⟩, ⟨.polynomial 27, [16, 356, 43], ⟨areaIndex (2,1,9), true, (361101/1000000)⟩⟩, ⟨.polynomial 28, [11, 348, 337], ⟨areaIndex (3,5,9), true, (4463/12500)⟩⟩, ⟨.polynomial 29, [351, 26, 46], ⟨areaIndex (3,1,7), true, (89511/250000)⟩⟩, ⟨.polynomial 57, [383, 4, 38, 52, 334], ⟨areaIndex (2,3,9), true, (117291/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,3,9), true, (117291/1000000)⟩, ⟨areaIndex (3,1,7), true, (89511/250000)⟩, ⟨areaIndex (3,5,9), true, (4463/12500)⟩, ⟨areaIndex (2,1,9), true, (361101/1000000)⟩, ⟨areaIndex (2,1,7), true, (339697/1000000)⟩, ⟨areaIndex (2,5,9), true, (175347/500000)⟩, ⟨areaIndex (0,5,1), true, (380047/1000000)⟩, ⟨areaIndex (0,4,5), true, (341769/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 31, [384, 356, 30, 53, 331], ⟨areaIndex (2,3,1), true, (3823/31250)⟩⟩, ⟨.polynomial 54, [385, 13, 10, 370, 32], ⟨areaIndex (0,3,8), true, (103367/1000000)⟩⟩, ⟨.polynomial 33, [32, 54, 0, 358, 333], ⟨areaIndex (3,1,8), true, (32429/250000)⟩⟩, ⟨.polynomial 3, [2, 55, 372, 359, 324], ⟨areaIndex (2,3,5), true, (5661/50000)⟩⟩, ⟨.polynomial 35, [363, 1, 361, 360, 302], ⟨areaIndex (3,5,8), true, (111737/1000000)⟩⟩, ⟨.polynomial 36, [35, 37, 11, 358, 328], ⟨areaIndex (0,1,6), true, (42903/250000)⟩⟩, ⟨.polynomial 37, [36, 350, 12, 7, 329], ⟨areaIndex (0,1,7), true, (195353/1000000)⟩⟩, ⟨.polynomial 5, [6, 39, 373, 360, 330], ⟨areaIndex (2,1,6), true, (3629/31250)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,1,6), true, (3629/31250)⟩, ⟨areaIndex (0,1,7), true, (195353/1000000)⟩, ⟨areaIndex (0,1,6), true, (42903/250000)⟩, ⟨areaIndex (3,5,8), true, (111737/1000000)⟩, ⟨areaIndex (2,3,5), true, (5661/50000)⟩, ⟨areaIndex (3,1,8), true, (32429/250000)⟩, ⟨areaIndex (0,3,8), true, (103367/1000000)⟩, ⟨areaIndex (2,3,1), true, (3823/31250)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [0, 383, 25, 14, 12, 384, 343], ⟨areaIndex (1,6,7), true, (11949/100000)⟩⟩, ⟨.polynomial 39, [1, 44, 369, 15, 12, 385, 344], ⟨areaIndex (1,6,9), true, (38449/250000)⟩⟩, ⟨.polynomial 58, [40, 370, 363, 49, 4, 10, 334], ⟨areaIndex (0,3,6), true, (82587/500000)⟩⟩, ⟨.polynomial 47, [30, 335, 367, 371, 364, 16, 43], ⟨areaIndex (2,3,9), false, (586593/1000000)⟩⟩, ⟨.polynomial 50, [29, 42, 384, 11, 23, 365, 37], ⟨areaIndex (0,2,6), true, (143843/1000000)⟩⟩, ⟨.polynomial 40, [389, 46, 354, 43, 48, 366, 336], ⟨areaIndex (0,6,9), true, (194957/1000000)⟩⟩, ⟨.polynomial 11, [355, 13, 374, 370, 19, 367, 334], ⟨areaIndex (2,5,6), true, (2973/15625)⟩⟩, ⟨.polynomial 55, [24, 358, 366, 21, 23, 359, 338], ⟨areaIndex (0,7,9), true, (6787/50000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,7,9), true, (6787/50000)⟩, ⟨areaIndex (2,5,6), true, (2973/15625)⟩, ⟨areaIndex (0,6,9), true, (194957/1000000)⟩, ⟨areaIndex (0,2,6), true, (143843/1000000)⟩, ⟨areaIndex (2,3,9), false, (586593/1000000)⟩, ⟨areaIndex (0,3,6), true, (82587/500000)⟩, ⟨areaIndex (1,6,9), true, (38449/250000)⟩, ⟨areaIndex (1,6,7), true, (11949/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 56, [400, 357, 12, 2, 26, 376, 351], ⟨areaIndex (3,6,9), true, (13877/100000)⟩⟩, ⟨.polynomial 14, [13, 355, 383, 368, 16, 357, 340], ⟨areaIndex (2,7,9), true, (9863/100000)⟩⟩, ⟨.polynomial 42, [5, 4, 378], ⟨areaIndex (0,2,9), true, (2159/5000)⟩⟩, ⟨.polynomial 43, [8, 395, 42], ⟨areaIndex (0,3,5), true, (513927/1000000)⟩⟩, ⟨.polynomial 44, [9, 392, 48], ⟨areaIndex (0,3,7), true, (404781/1000000)⟩⟩, ⟨.polynomial 16, [396, 14, 365], ⟨areaIndex (0,5,1), true, (381353/1000000)⟩⟩, ⟨.polynomial 45, [397, 6, 362], ⟨areaIndex (0,5,9), true, (16087/50000)⟩⟩, ⟨.polynomial 19, [376, 51, 14], ⟨areaIndex (3,1,7), true, (359097/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,1,7), true, (359097/1000000)⟩, ⟨areaIndex (0,5,9), true, (16087/50000)⟩, ⟨areaIndex (0,5,1), true, (381353/1000000)⟩, ⟨areaIndex (0,3,7), true, (404781/1000000)⟩, ⟨areaIndex (0,3,5), true, (513927/1000000)⟩, ⟨areaIndex (0,2,9), true, (2159/5000)⟩, ⟨areaIndex (2,7,9), true, (9863/100000)⟩, ⟨areaIndex (3,6,9), true, (13877/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 48, [377, 7, 14], ⟨areaIndex (3,1,9), true, (192783/500000)⟩⟩, ⟨.polynomial 46, [369, 367, 16], ⟨areaIndex (5,1,6), true, (30549/100000)⟩⟩, ⟨.polynomial 51, [39, 55], ⟨areaIndex (2,3,7), false, (453013/1000000)⟩⟩, ⟨.polynomial 20, [5], ⟨areaIndex (0,3,1), true, (381353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,3, true⟩, [360, 388, 14, 15, 412, 358], ⟨areaIndex (0,3,6), false, (387923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,3, true⟩, [361, 389, 15, 16, 365, 17], ⟨areaIndex (2,3,6), false, (90789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [362, 390, 16, 17, 9, 46, 381], ⟨areaIndex (3,6,7), true, (36843/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [363, 391, 17, 18, 38, 399, 379], ⟨areaIndex (4,5,6), true, (31223/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (4,5,6), true, (31223/200000)⟩, ⟨areaIndex (3,6,7), true, (36843/250000)⟩, ⟨areaIndex (2,3,6), false, (90789/250000)⟩, ⟨areaIndex (0,3,6), false, (387923/1000000)⟩, ⟨areaIndex (0,3,1), true, (381353/1000000)⟩, ⟨areaIndex (2,3,7), false, (453013/1000000)⟩, ⟨areaIndex (5,1,6), true, (30549/100000)⟩, ⟨areaIndex (3,1,9), true, (192783/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [360, 379, 26, 409, 416, 403, 31], ⟨areaIndex (2,3,6), true, (96623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [360, 377, 26, 408, 5, 356], ⟨areaIndex (3,1,7), false, (287871/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [359, 8, 26, 19, 403, 29, 31], ⟨areaIndex (3,6,8), true, (20783/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [359, 25, 395, 27, 31, 391, 37], ⟨areaIndex (3,5,6), true, (64063/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [360, 26, 396, 28, 361, 379], ⟨areaIndex (5,1,6), false, (51561/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [360, 11, 390, 1, 17, 9], ⟨areaIndex (0,3,6), true, (83011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [361, 12, 391, 2, 37, 404], ⟨areaIndex (2,1,6), true, (4651/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [362, 13, 392, 3, 362], ⟨areaIndex (3,5,6), false, (95601/200000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,5,6), false, (95601/200000)⟩, ⟨areaIndex (2,1,6), true, (4651/40000)⟩, ⟨areaIndex (0,3,6), true, (83011/500000)⟩, ⟨areaIndex (5,1,6), false, (51561/100000)⟩, ⟨areaIndex (3,5,6), true, (64063/250000)⟩, ⟨areaIndex (3,6,8), true, (20783/200000)⟩, ⟨areaIndex (3,1,7), false, (287871/500000)⟩, ⟨areaIndex (2,3,6), true, (96623/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [363, 384, 16, 54, 12, 18], ⟨areaIndex (0,1,7), true, (98351/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [363, 381, 392, 55, 8, 26, 401], ⟨areaIndex (2,6,7), true, (105461/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 33, 384, 386, 38, 41, 9], ⟨areaIndex (2,3,7), true, (105107/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [6, 34, 385, 387, 409, 28], ⟨areaIndex (2,5,7), true, (31899/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 35, 386, 388, 400, 8], ⟨areaIndex (3,5,7), true, (34279/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [8, 36, 387, 389, 5, 398], ⟨areaIndex (3,6,7), false, (288797/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [9, 37, 388, 390, 41, 43, 11], ⟨areaIndex (3,7,8), true, (110381/1000000)⟩⟩, ⟨.polynomial 49, [34, 419, 5], ⟨areaIndex (0,2,7), true, (10697/31250)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,2,7), true, (10697/31250)⟩, ⟨areaIndex (3,7,8), true, (110381/1000000)⟩, ⟨areaIndex (3,6,7), false, (288797/1000000)⟩, ⟨areaIndex (3,5,7), true, (34279/200000)⟩, ⟨areaIndex (2,5,7), true, (31899/200000)⟩, ⟨areaIndex (2,3,7), true, (105107/1000000)⟩, ⟨areaIndex (2,6,7), true, (105461/1000000)⟩, ⟨areaIndex (0,1,7), true, (98351/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 22, [10, 424, 12], ⟨areaIndex (0,3,5), true, (257637/500000)⟩⟩, ⟨.polynomial 52, [11, 421, 18], ⟨areaIndex (0,3,7), true, (203197/500000)⟩⟩, ⟨.polynomial 53, [12, 36, 33], ⟨areaIndex (0,3,9), true, (499749/1000000)⟩⟩, ⟨.polynomial 23, [428, 427, 19], ⟨areaIndex (0,4,5), true, (68423/200000)⟩⟩, ⟨.polynomial 24, [427, 11, 396], ⟨areaIndex (0,5,1), true, (191351/500000)⟩⟩, ⟨.polynomial 25, [9, 35, 393], ⟨areaIndex (2,5,9), true, (2809/8000)⟩⟩, ⟨.polynomial 27, [15, 414, 44], ⟨areaIndex (2,1,9), true, (363071/1000000)⟩⟩, ⟨.polynomial 28, [10, 406, 395], ⟨areaIndex (3,5,9), true, (71479/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,9), true, (71479/200000)⟩, ⟨areaIndex (2,1,9), true, (363071/1000000)⟩, ⟨areaIndex (2,5,9), true, (2809/8000)⟩, ⟨areaIndex (0,5,1), true, (191351/500000)⟩, ⟨areaIndex (0,4,5), true, (68423/200000)⟩, ⟨areaIndex (0,3,9), true, (499749/1000000)⟩, ⟨areaIndex (0,3,7), true, (203197/500000)⟩, ⟨areaIndex (0,3,5), true, (257637/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 29, [409, 25, 47], ⟨areaIndex (3,1,7), true, (179931/500000)⟩⟩, ⟨.polynomial 57, [441, 3, 38, 53, 392], ⟨areaIndex (2,3,9), true, (59089/500000)⟩⟩, ⟨.polynomial 31, [442, 414, 30, 54, 389], ⟨areaIndex (2,3,1), true, (122897/1000000)⟩⟩, ⟨.polynomial 54, [443, 12, 9, 428, 32], ⟨areaIndex (0,3,8), true, (106089/1000000)⟩⟩, ⟨.polynomial 33, [32, 55, 0, 416, 391], ⟨areaIndex (3,1,8), true, (26523/200000)⟩⟩, ⟨.polynomial 3, [2, 56, 430, 417, 382], ⟨areaIndex (2,3,5), true, (709/6250)⟩⟩, ⟨.polynomial 35, [421, 1, 419, 418, 360], ⟨areaIndex (3,5,8), true, (56117/500000)⟩⟩, ⟨.polynomial 36, [35, 37, 10, 416, 386], ⟨areaIndex (0,1,6), true, (173521/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,1,6), true, (173521/1000000)⟩, ⟨areaIndex (3,5,8), true, (56117/500000)⟩, ⟨areaIndex (2,3,5), true, (709/6250)⟩, ⟨areaIndex (3,1,8), true, (26523/200000)⟩, ⟨areaIndex (0,3,8), true, (106089/1000000)⟩, ⟨areaIndex (2,3,1), true, (122897/1000000)⟩, ⟨areaIndex (2,3,9), true, (59089/500000)⟩, ⟨areaIndex (3,1,7), true, (179931/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 37, [36, 408, 11, 7, 387], ⟨areaIndex (0,1,7), true, (197589/1000000)⟩⟩, ⟨.polynomial 5, [6, 39, 431, 418, 388], ⟨areaIndex (2,1,6), true, (11647/100000)⟩⟩, ⟨.polynomial 39, [0, 43, 426, 13, 11, 442, 401], ⟨areaIndex (1,6,9), true, (77413/500000)⟩⟩, ⟨.polynomial 58, [39, 427, 420, 48, 3, 9, 391], ⟨areaIndex (0,3,6), true, (41753/250000)⟩⟩, ⟨.polynomial 59, [4, 50, 440, 13, 3, 428, 400], ⟨areaIndex (1,6,7), true, (120323/1000000)⟩⟩, ⟨.polynomial 50, [27, 41, 441, 10, 21, 422, 35], ⟨areaIndex (0,2,6), true, (72499/500000)⟩⟩, ⟨.polynomial 40, [446, 45, 411, 42, 47, 423, 393], ⟨areaIndex (0,6,9), true, (98219/500000)⟩⟩, ⟨.polynomial 11, [412, 12, 431, 427, 17, 424, 391], ⟨areaIndex (2,5,6), true, (190557/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,5,6), true, (190557/1000000)⟩, ⟨areaIndex (0,6,9), true, (98219/500000)⟩, ⟨areaIndex (0,2,6), true, (72499/500000)⟩, ⟨areaIndex (1,6,7), true, (120323/1000000)⟩, ⟨areaIndex (0,3,6), true, (41753/250000)⟩, ⟨areaIndex (1,6,9), true, (77413/500000)⟩, ⟨areaIndex (2,1,6), true, (11647/100000)⟩, ⟨areaIndex (0,1,7), true, (197589/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 55, [22, 415, 423, 19, 21, 416, 395], ⟨areaIndex (0,7,9), true, (8547/62500)⟩⟩, ⟨.polynomial 56, [457, 414, 11, 2, 24, 433, 408], ⟨areaIndex (3,6,9), true, (139349/1000000)⟩⟩, ⟨.polynomial 14, [12, 412, 440, 425, 15, 414, 397], ⟨areaIndex (2,7,9), true, (12339/125000)⟩⟩, ⟨.polynomial 42, [5, 4, 435], ⟨areaIndex (0,2,9), true, (108609/250000)⟩⟩, ⟨.polynomial 43, [8, 452, 40], ⟨areaIndex (0,3,5), true, (64533/125000)⟩⟩, ⟨.polynomial 60, [48, 373, 430], ⟨areaIndex (0,3,1), false, (329151/500000)⟩⟩, ⟨.polynomial 44, [10, 450, 47], ⟨areaIndex (0,3,7), true, (50923/125000)⟩⟩, ⟨.polynomial 16, [454, 14, 423], ⟨areaIndex (0,5,1), true, (383589/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,5,1), true, (383589/1000000)⟩, ⟨areaIndex (0,3,7), true, (50923/125000)⟩, ⟨areaIndex (0,3,1), false, (329151/500000)⟩, ⟨areaIndex (0,3,5), true, (64533/125000)⟩, ⟨areaIndex (0,2,9), true, (108609/250000)⟩, ⟨areaIndex (2,7,9), true, (12339/125000)⟩, ⟨areaIndex (3,6,9), true, (139349/1000000)⟩, ⟨areaIndex (0,7,9), true, (8547/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 45, [455, 7, 420], ⟨areaIndex (0,5,9), true, (5043/15625)⟩⟩, ⟨.polynomial 19, [434, 50, 12], ⟨areaIndex (3,1,7), true, (72139/200000)⟩⟩, ⟨.polynomial 48, [435, 8, 15], ⟨areaIndex (3,1,9), true, (15487/40000)⟩⟩, ⟨.polynomial 46, [427, 425, 14], ⟨areaIndex (5,1,6), true, (306323/1000000)⟩⟩, ⟨.polynomial 51, [38, 54], ⟨areaIndex (2,3,7), false, (223871/500000)⟩⟩, ⟨.polynomial 20, [5], ⟨areaIndex (0,3,1), true, (383589/1000000)⟩⟩, ⟨.polynomial 20, [8], ⟨areaIndex (0,5,1), false, (329151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,3, true⟩, [419, 447, 16, 17, 471, 417], ⟨areaIndex (0,3,6), false, (96381/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,6), false, (96381/250000)⟩, ⟨areaIndex (0,5,1), false, (329151/500000)⟩, ⟨areaIndex (0,3,1), true, (383589/1000000)⟩, ⟨areaIndex (2,3,7), false, (223871/500000)⟩, ⟨areaIndex (5,1,6), true, (306323/1000000)⟩, ⟨areaIndex (3,1,9), true, (15487/40000)⟩, ⟨areaIndex (3,1,7), true, (72139/200000)⟩, ⟨areaIndex (0,5,9), true, (5043/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [420, 448, 17, 18, 9, 45, 439], ⟨areaIndex (3,6,7), true, (18491/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [421, 449, 18, 19, 37, 457, 437], ⟨areaIndex (4,5,6), true, (31269/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [418, 437, 26, 467, 474, 461, 31], ⟨areaIndex (2,3,6), true, (24173/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [4, 435, 26, 466, 5, 414], ⟨areaIndex (3,1,7), false, (114931/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [5, 436, 27, 467, 32, 29, 31], ⟨areaIndex (3,7,8), true, (349/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [417, 26, 453, 27, 31, 449, 37], ⟨areaIndex (3,5,6), true, (256609/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [418, 27, 454, 28, 419, 437], ⟨areaIndex (5,1,6), false, (32191/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [418, 11, 448, 1, 18, 9], ⟨areaIndex (0,3,6), true, (4177/25000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,6), true, (4177/25000)⟩, ⟨areaIndex (5,1,6), false, (32191/62500)⟩, ⟨areaIndex (3,5,6), true, (256609/1000000)⟩, ⟨areaIndex (3,7,8), true, (349/3125)⟩, ⟨areaIndex (3,1,7), false, (114931/200000)⟩, ⟨areaIndex (2,3,6), true, (24173/250000)⟩, ⟨areaIndex (4,5,6), true, (31269/200000)⟩, ⟨areaIndex (3,6,7), true, (18491/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [419, 12, 449, 2, 37, 462], ⟨areaIndex (2,1,6), true, (116587/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [420, 441, 15, 52, 11, 17], ⟨areaIndex (0,1,7), true, (39711/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [420, 438, 449, 53, 7, 26, 458], ⟨areaIndex (2,6,7), true, (21101/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 30, 441, 443, 37, 40, 8], ⟨areaIndex (2,3,7), true, (13167/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [5, 31, 442, 444, 466, 28], ⟨areaIndex (2,5,7), true, (79859/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [6, 32, 443, 445, 457, 7], ⟨areaIndex (3,5,7), true, (42911/250000)⟩⟩, ⟨.polynomial 49, [32, 474, 3], ⟨areaIndex (0,2,7), true, (343503/1000000)⟩⟩, ⟨.polynomial 22, [7, 479, 9], ⟨areaIndex (0,3,5), true, (516689/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,3,5), true, (516689/1000000)⟩, ⟨areaIndex (0,2,7), true, (343503/1000000)⟩, ⟨areaIndex (3,5,7), true, (42911/250000)⟩, ⟨areaIndex (2,5,7), true, (79859/500000)⟩, ⟨areaIndex (2,3,7), true, (13167/125000)⟩, ⟨areaIndex (2,6,7), true, (21101/200000)⟩, ⟨areaIndex (0,1,7), true, (39711/200000)⟩, ⟨areaIndex (2,1,6), true, (116587/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 52, [8, 476, 15], ⟨areaIndex (0,3,7), true, (51001/125000)⟩⟩, ⟨.polynomial 53, [9, 34, 31], ⟨areaIndex (0,3,9), true, (502867/1000000)⟩⟩, ⟨.polynomial 23, [483, 482, 16], ⟨areaIndex (0,4,5), true, (68469/200000)⟩⟩, ⟨.polynomial 24, [482, 9, 451], ⟨areaIndex (0,5,1), true, (76911/200000)⟩⟩, ⟨.polynomial 25, [7, 33, 448], ⟨areaIndex (2,5,9), true, (35143/100000)⟩⟩, ⟨.polynomial 27, [12, 469, 42], ⟨areaIndex (2,1,9), true, (364413/1000000)⟩⟩, ⟨.polynomial 28, [8, 461, 450], ⟨areaIndex (3,5,9), true, (89411/250000)⟩⟩, ⟨.polynomial 29, [464, 22, 42], ⟨areaIndex (3,1,7), true, (361251/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,1,7), true, (361251/1000000)⟩, ⟨areaIndex (3,5,9), true, (89411/250000)⟩, ⟨areaIndex (2,1,9), true, (364413/1000000)⟩, ⟨areaIndex (2,5,9), true, (35143/100000)⟩, ⟨areaIndex (0,5,1), true, (76911/200000)⟩, ⟨areaIndex (0,4,5), true, (68469/200000)⟩, ⟨areaIndex (0,3,9), true, (502867/1000000)⟩, ⟨areaIndex (0,3,7), true, (51001/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 57, [496, 3, 36, 50, 447], ⟨areaIndex (2,3,9), true, (11879/100000)⟩⟩, ⟨.polynomial 31, [497, 469, 27, 51, 444], ⟨areaIndex (2,3,1), true, (61641/500000)⟩⟩, ⟨.polynomial 54, [498, 21, 9, 483, 29], ⟨areaIndex (0,3,8), true, (107943/1000000)⟩⟩, ⟨.polynomial 33, [29, 52, 0, 471, 446], ⟨areaIndex (3,1,8), true, (67293/500000)⟩⟩, ⟨.polynomial 3, [2, 53, 485, 472, 437], ⟨areaIndex (2,3,5), true, (113591/1000000)⟩⟩, ⟨.polynomial 35, [476, 1, 474, 473, 415], ⟨areaIndex (3,5,8), true, (112571/1000000)⟩⟩, ⟨.polynomial 36, [32, 34, 10, 471, 441], ⟨areaIndex (0,1,6), true, (87431/500000)⟩⟩, ⟨.polynomial 37, [33, 463, 11, 7, 442], ⟨areaIndex (0,1,7), true, (49799/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,1,7), true, (49799/250000)⟩, ⟨areaIndex (0,1,6), true, (87431/500000)⟩, ⟨areaIndex (3,5,8), true, (112571/1000000)⟩, ⟨areaIndex (2,3,5), true, (113591/1000000)⟩, ⟨areaIndex (3,1,8), true, (67293/500000)⟩, ⟨areaIndex (0,3,8), true, (107943/1000000)⟩, ⟨areaIndex (2,3,1), true, (61641/500000)⟩, ⟨areaIndex (2,3,9), true, (11879/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 5, [6, 36, 486, 473, 443], ⟨areaIndex (2,1,6), true, (116721/1000000)⟩⟩, ⟨.polynomial 39, [0, 40, 481, 13, 11, 497, 456], ⟨areaIndex (1,6,9), true, (19443/125000)⟩⟩, ⟨.polynomial 58, [36, 482, 475, 46, 3, 9, 446], ⟨areaIndex (0,3,6), true, (168261/1000000)⟩⟩, ⟨.polynomial 59, [4, 48, 495, 13, 3, 483, 455], ⟨areaIndex (1,6,7), true, (60527/500000)⟩⟩, ⟨.polynomial 50, [25, 38, 496, 10, 21, 477, 32], ⟨areaIndex (0,2,6), true, (9123/62500)⟩⟩, ⟨.polynomial 40, [501, 42, 466, 39, 44, 478, 448], ⟨areaIndex (0,6,9), true, (49357/250000)⟩⟩, ⟨.polynomial 11, [467, 12, 486, 482, 17, 479, 446], ⟨areaIndex (2,5,6), true, (95377/500000)⟩⟩, ⟨.polynomial 55, [22, 470, 478, 19, 21, 471, 450], ⟨areaIndex (0,7,9), true, (137451/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,7,9), true, (137451/1000000)⟩, ⟨areaIndex (2,5,6), true, (95377/500000)⟩, ⟨areaIndex (0,6,9), true, (49357/250000)⟩, ⟨areaIndex (0,2,6), true, (9123/62500)⟩, ⟨areaIndex (1,6,7), true, (60527/500000)⟩, ⟨areaIndex (0,3,6), true, (168261/1000000)⟩, ⟨areaIndex (1,6,9), true, (19443/125000)⟩, ⟨areaIndex (2,1,6), true, (116721/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 56, [512, 469, 11, 2, 24, 488, 463], ⟨areaIndex (3,6,9), true, (69873/500000)⟩⟩, ⟨.polynomial 14, [12, 467, 495, 480, 15, 469, 452], ⟨areaIndex (2,7,9), true, (98769/1000000)⟩⟩, ⟨.polynomial 42, [5, 4, 490], ⟨areaIndex (0,2,9), true, (109099/250000)⟩⟩, ⟨.polynomial 43, [8, 507, 37], ⟨areaIndex (0,3,5), true, (51787/100000)⟩⟩, ⟨.polynomial 60, [44, 428, 485], ⟨areaIndex (0,3,1), false, (655903/1000000)⟩⟩, ⟨.polynomial 44, [10, 505, 44], ⟨areaIndex (0,3,7), true, (409189/1000000)⟩⟩, ⟨.polynomial 61, [11, 8, 5], ⟨areaIndex (0,3,9), true, (101087/200000)⟩⟩, ⟨.polynomial 16, [510, 15, 479], ⟨areaIndex (0,5,1), true, (96299/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,5,1), true, (96299/250000)⟩, ⟨areaIndex (0,3,9), true, (101087/200000)⟩, ⟨areaIndex (0,3,7), true, (409189/1000000)⟩, ⟨areaIndex (0,3,1), false, (655903/1000000)⟩, ⟨areaIndex (0,3,5), true, (51787/100000)⟩, ⟨areaIndex (0,2,9), true, (109099/250000)⟩, ⟨areaIndex (2,7,9), true, (98769/1000000)⟩, ⟨areaIndex (3,6,9), true, (69873/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [511, 8, 476], ⟨areaIndex (0,5,9), true, (323451/1000000)⟩⟩, ⟨.polynomial 19, [490, 48, 13], ⟨areaIndex (3,1,7), true, (180991/500000)⟩⟩, ⟨.polynomial 48, [491, 9, 16], ⟨areaIndex (3,1,9), true, (38829/100000)⟩⟩, ⟨.polynomial 46, [483, 481, 15], ⟨areaIndex (5,1,6), true, (153527/500000)⟩⟩, ⟨.polynomial 20, [4], ⟨areaIndex (0,3,1), true, (96299/250000)⟩⟩, ⟨.polynomial 20, [8], ⟨areaIndex (0,5,1), false, (655903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,3, true⟩, [474, 502, 16, 17, 526, 472], ⟨areaIndex (0,3,6), false, (4799/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [475, 503, 17, 18, 9, 43, 494], ⟨areaIndex (3,6,7), true, (148319/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,6,7), true, (148319/1000000)⟩, ⟨areaIndex (0,3,6), false, (4799/12500)⟩, ⟨areaIndex (0,5,1), false, (655903/1000000)⟩, ⟨areaIndex (0,3,1), true, (96299/250000)⟩, ⟨areaIndex (5,1,6), true, (153527/500000)⟩, ⟨areaIndex (3,1,9), true, (38829/100000)⟩, ⟨areaIndex (3,1,7), true, (180991/500000)⟩, ⟨areaIndex (0,5,9), true, (323451/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [476, 504, 18, 19, 37, 512, 492], ⟨areaIndex (4,5,6), true, (156499/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [473, 492, 26, 522, 529, 516, 31], ⟨areaIndex (2,3,6), true, (4837/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [4, 490, 26, 521, 14, 502], ⟨areaIndex (3,5,7), true, (17183/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [5, 491, 27, 522, 6, 470], ⟨areaIndex (3,1,7), false, (573323/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [472, 26, 508, 27, 31, 504, 37], ⟨areaIndex (3,5,6), true, (256861/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [473, 27, 509, 28, 474, 492], ⟨areaIndex (5,1,6), false, (10293/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [473, 10, 503, 1, 36, 516], ⟨areaIndex (2,1,6), true, (14603/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [474, 495, 13, 4, 10, 15], ⟨areaIndex (0,1,7), true, (12497/62500)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,1,7), true, (12497/62500)⟩, ⟨areaIndex (2,1,6), true, (14603/125000)⟩, ⟨areaIndex (5,1,6), false, (10293/20000)⟩, ⟨areaIndex (3,5,6), true, (256861/1000000)⟩, ⟨areaIndex (3,1,7), false, (573323/1000000)⟩, ⟨areaIndex (3,5,7), true, (17183/100000)⟩, ⟨areaIndex (2,3,6), true, (4837/50000)⟩, ⟨areaIndex (4,5,6), true, (156499/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [474, 492, 503, 5, 6, 25, 512], ⟨areaIndex (2,6,7), true, (21107/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [3, 29, 495, 497, 36, 39, 7], ⟨areaIndex (2,3,7), true, (105499/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [4, 30, 496, 498, 520, 27], ⟨areaIndex (2,5,7), true, (159879/1000000)⟩⟩, ⟨.polynomial 49, [30, 527, 2], ⟨areaIndex (0,2,7), true, (344503/1000000)⟩⟩, ⟨.polynomial 22, [33, 532, 7], ⟨areaIndex (0,3,5), true, (259061/500000)⟩⟩, ⟨.polynomial 52, [34, 529, 13], ⟨areaIndex (0,3,7), true, (20479/50000)⟩⟩, ⟨.polynomial 23, [535, 534, 13], ⟨areaIndex (0,4,5), true, (342499/1000000)⟩⟩, ⟨.polynomial 24, [534, 7, 503], ⟨areaIndex (0,5,1), true, (12061/31250)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,5,1), true, (12061/31250)⟩, ⟨areaIndex (0,4,5), true, (342499/1000000)⟩, ⟨areaIndex (0,3,7), true, (20479/50000)⟩, ⟨areaIndex (0,3,5), true, (259061/500000)⟩, ⟨areaIndex (0,2,7), true, (344503/1000000)⟩, ⟨areaIndex (2,5,7), true, (159879/1000000)⟩, ⟨areaIndex (2,3,7), true, (105499/1000000)⟩, ⟨areaIndex (2,6,7), true, (21107/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 25, [5, 30, 500], ⟨areaIndex (2,5,9), true, (10989/31250)⟩⟩, ⟨.polynomial 27, [10, 521, 39], ⟨areaIndex (2,1,9), true, (45671/125000)⟩⟩, ⟨.polynomial 28, [15, 513, 502], ⟨areaIndex (3,5,9), true, (35783/100000)⟩⟩, ⟨.polynomial 29, [516, 19, 39], ⟨areaIndex (3,1,7), true, (362373/1000000)⟩⟩, ⟨.polynomial 57, [548, 3, 33, 47, 499], ⟨areaIndex (2,3,9), true, (119237/1000000)⟩⟩, ⟨.polynomial 31, [549, 521, 24, 48, 496], ⟨areaIndex (2,3,1), true, (30889/250000)⟩⟩, ⟨.polynomial 3, [0, 48, 535, 522, 487], ⟨areaIndex (2,3,5), true, (3553/31250)⟩⟩, ⟨.polynomial 62, [526, 28, 525, 4, 490], ⟨areaIndex (3,4,9), true, (113991/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,4,9), true, (113991/500000)⟩, ⟨areaIndex (2,3,5), true, (3553/31250)⟩, ⟨areaIndex (2,3,1), true, (30889/250000)⟩, ⟨areaIndex (2,3,9), true, (119237/1000000)⟩, ⟨areaIndex (3,1,7), true, (362373/1000000)⟩, ⟨areaIndex (3,5,9), true, (35783/100000)⟩, ⟨areaIndex (2,1,9), true, (45671/125000)⟩, ⟨areaIndex (2,5,9), true, (10989/31250)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 4, [11, 512, 543, 524, 26], ⟨areaIndex (3,5,7), true, (34373/200000)⟩⟩, ⟨.polynomial 36, [28, 29, 9, 522, 492], ⟨areaIndex (0,1,6), true, (175893/1000000)⟩⟩, ⟨.polynomial 37, [29, 514, 10, 6, 493], ⟨areaIndex (0,1,7), true, (50109/250000)⟩⟩, ⟨.polynomial 5, [5, 31, 537, 524, 494], ⟨areaIndex (2,1,6), true, (2923/25000)⟩⟩, ⟨.polynomial 39, [0, 35, 532, 12, 10, 548, 507], ⟨areaIndex (1,6,9), true, (156073/1000000)⟩⟩, ⟨.polynomial 58, [32, 533, 526, 42, 3, 8, 497], ⟨areaIndex (0,3,6), true, (169187/1000000)⟩⟩, ⟨.polynomial 59, [4, 44, 546, 12, 3, 534, 506], ⟨areaIndex (1,6,7), true, (121603/1000000)⟩⟩, ⟨.polynomial 50, [22, 34, 547, 9, 19, 528, 27], ⟨areaIndex (0,2,6), true, (14683/100000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,2,6), true, (14683/100000)⟩, ⟨areaIndex (1,6,7), true, (121603/1000000)⟩, ⟨areaIndex (0,3,6), true, (169187/1000000)⟩, ⟨areaIndex (1,6,9), true, (156073/1000000)⟩, ⟨areaIndex (2,1,6), true, (2923/25000)⟩, ⟨areaIndex (0,1,7), true, (50109/250000)⟩, ⟨areaIndex (0,1,6), true, (175893/1000000)⟩, ⟨areaIndex (3,5,7), true, (34373/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 40, [552, 37, 517, 35, 39, 529, 499], ⟨areaIndex (0,6,9), true, (49533/250000)⟩⟩, ⟨.polynomial 11, [518, 11, 537, 533, 16, 530, 497], ⟨areaIndex (2,5,6), true, (95447/500000)⟩⟩, ⟨.polynomial 55, [20, 521, 529, 18, 43, 522, 501], ⟨areaIndex (0,7,9), true, (69019/500000)⟩⟩, ⟨.polynomial 63, [3, 551, 26], ⟨areaIndex (0,2,7), true, (69073/200000)⟩⟩, ⟨.polynomial 42, [4, 3, 540], ⟨areaIndex (0,2,9), true, (218981/500000)⟩⟩, ⟨.polynomial 43, [7, 557, 32], ⟨areaIndex (0,3,5), true, (64881/125000)⟩⟩, ⟨.polynomial 60, [39, 478, 535], ⟨areaIndex (0,3,1), false, (654299/1000000)⟩⟩, ⟨.polynomial 44, [9, 555, 39], ⟨areaIndex (0,3,7), true, (205253/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,3,7), true, (205253/500000)⟩, ⟨areaIndex (0,3,1), false, (654299/1000000)⟩, ⟨areaIndex (0,3,5), true, (64881/125000)⟩, ⟨areaIndex (0,2,9), true, (218981/500000)⟩, ⟨areaIndex (0,2,7), true, (69073/200000)⟩, ⟨areaIndex (0,7,9), true, (69019/500000)⟩, ⟨areaIndex (2,5,6), true, (95447/500000)⟩, ⟨areaIndex (0,6,9), true, (49533/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 16, [559, 13, 528], ⟨areaIndex (0,5,1), true, (96609/250000)⟩⟩, ⟨.polynomial 45, [560, 6, 525], ⟨areaIndex (0,5,9), true, (162019/500000)⟩⟩, ⟨.polynomial 64, [14, 33, 11], ⟨areaIndex (2,1,7), true, (172029/500000)⟩⟩, ⟨.polynomial 17, [15, 547, 14], ⟨areaIndex (2,1,9), true, (365993/1000000)⟩⟩, ⟨.polynomial 18, [19, 539, 528], ⟨areaIndex (3,5,9), true, (71573/200000)⟩⟩, ⟨.polynomial 19, [542, 45, 14], ⟨areaIndex (3,1,7), true, (181461/500000)⟩⟩, ⟨.polynomial 46, [534, 532, 15], ⟨areaIndex (5,1,6), true, (307603/1000000)⟩⟩, ⟨.polynomial 20, [6], ⟨areaIndex (0,3,1), true, (96609/250000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,3,1), true, (96609/250000)⟩, ⟨areaIndex (5,1,6), true, (307603/1000000)⟩, ⟨areaIndex (3,1,7), true, (181461/500000)⟩, ⟨areaIndex (3,5,9), true, (71573/200000)⟩, ⟨areaIndex (2,1,9), true, (365993/1000000)⟩, ⟨areaIndex (2,1,7), true, (172029/500000)⟩, ⟨areaIndex (0,5,9), true, (162019/500000)⟩, ⟨areaIndex (0,5,1), true, (96609/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 20, [9], ⟨areaIndex (0,5,1), false, (654299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [525, 553, 16, 17, 9, 39, 544], ⟨areaIndex (3,6,7), true, (148603/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [522, 541, 24, 571, 578, 565, 28], ⟨areaIndex (2,3,6), true, (96773/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [2, 539, 24, 570, 13, 551], ⟨areaIndex (3,5,7), true, (86209/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [520, 23, 556, 24, 567, 554, 28], ⟨areaIndex (3,4,6), true, (10873/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [521, 24, 557, 25, 30, 553, 8], ⟨areaIndex (3,5,6), true, (257057/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [522, 25, 558, 26, 523, 541], ⟨areaIndex (5,1,6), false, (514327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [522, 8, 552, 1, 7, 14], ⟨areaIndex (0,1,6), true, (176621/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,1,6), true, (176621/1000000)⟩, ⟨areaIndex (5,1,6), false, (514327/1000000)⟩, ⟨areaIndex (3,5,6), true, (257057/1000000)⟩, ⟨areaIndex (3,4,6), true, (10873/62500)⟩, ⟨areaIndex (3,5,7), true, (86209/500000)⟩, ⟨areaIndex (2,3,6), true, (96773/1000000)⟩, ⟨areaIndex (3,6,7), true, (148603/1000000)⟩, ⟨areaIndex (0,5,1), false, (654299/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [523, 544, 10, 4, 8, 15], ⟨areaIndex (0,1,7), true, (20101/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [524, 545, 11, 5, 524], ⟨areaIndex (3,5,7), false, (420573/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [3, 27, 544, 546, 568, 24], ⟨areaIndex (2,5,7), true, (32001/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [4, 28, 545, 547, 4], ⟨areaIndex (5,1,7), false, (74931/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (5,1,7), false, (74931/250000)⟩, ⟨areaIndex (2,5,7), true, (32001/200000)⟩, ⟨areaIndex (3,5,7), false, (420573/1000000)⟩, ⟨areaIndex (0,1,7), true, (20101/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-218981/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-96609/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-162019/500000),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-96609/250000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-365993/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-96773/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-176621/1000000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-10873/62500),[])]
def factor15 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-69073/200000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-20101/100000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((74931/250000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-148603/1000000),[])]
def factor19 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-95447/500000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-32001/200000),[])]
def factor22 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-172029/500000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (35844169/25000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-6332461/6250000),[2]), ((6332461/6250000),[1]), ((35844169/25000000),[2, 9]), ((-35844169/25000000),[1, 9])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (57121/40000)
end CoordinateRelation31
def factor31 : Polynomial := [((220/251),[2, 11]), ((5537371/10040000),[0, 2]), ((-5537371/10040000),[0, 10]), ((-57121/40000),[4, 11]), ((57121/40000),[10]), ((-57121/40000),[2])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-14683/100000),[])]
def factor34 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-49533/250000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (5,9,1,6) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[6]), (1,[4, 13]), (1,[5, 12]), (-1,[12]), ((-449/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation40
def factor40 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,9), true, (218981/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((218981/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (96609/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((96609/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (162019/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((162019/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,1), true, (96609/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((96609/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (365993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((365993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (96773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((96773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (176621/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((176621/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (10873/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((10873/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (69073/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((69073/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (20101/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((20101/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), false, (74931/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((74931/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (148603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((148603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (95447/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((95447/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (32001/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((32001/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (172029/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((172029/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (1469/2500) (3049/10000) (35844169/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (1469/2500) (69073/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (69073/200000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (420573/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((420573/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (1463/2500) (57121/40000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (1463/2500) (342499/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,0), true, (342499/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,3,5), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (14683/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((14683/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,9), true, (49533/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((49533/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (5,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation40.terms (by simpa [CoordinateRelation40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((101399/500000),(19291/62500)), ((206511/500000),(31233/62500)), ((363261/500000),(832597/1000000)), ((316877/500000),(148719/200000)), ((363261/500000),(832597/1000000)), ((41311/62500),(797547/1000000)), ((323091/1000000),(382517/1000000)), ((425653/1000000),(497309/1000000)), ((56809/125000),(549483/1000000)), ((92829/125000),(832437/1000000)), ((91953/100000),1), ((43011/200000),(218647/500000)), ((144203/500000),(419193/1000000)), ((57913/62500),1)]

def box0 : Box := [((31/251),(217803/500000)), ((125663/500000),(31657/55000)), ((513203/1000000),(220/251)), ((23343/55000),(220/251)), ((513203/1000000),(220/251)), ((282197/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(506797/1000000)), ((760903/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(125663/500000)⟩, ⟨0,13,true,(760903/1000000)⟩, ⟨1,0,false,(217803/500000)⟩, ⟨1,2,true,(513203/1000000)⟩, ⟨1,5,true,(282197/500000)⟩, ⟨2,4,true,(493203/1000000)⟩, ⟨2,12,false,(506797/1000000)⟩, ⟨3,4,true,(513203/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(217803/500000)), ((125663/500000),(31657/55000)), ((513203/1000000),(872207/1000000)), ((23343/55000),(784753/1000000)), ((355343/500000),(220/251)), ((282197/500000),(430831/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((701927/1000000),1), ((3719/25000),(31657/55000)), ((204229/1000000),(506797/1000000)), ((760903/1000000),1)]
def cutGroup1 : List Cut := [⟨4,11,true,(3719/25000)⟩, ⟨5,4,true,(355343/500000)⟩, ⟨6,12,true,(204229/1000000)⟩, ⟨7,2,false,(872207/1000000)⟩, ⟨7,10,true,(701927/1000000)⟩, ⟨8,3,false,(869549/1000000)⟩, ⟨9,3,false,(784753/1000000)⟩, ⟨10,5,false,(430831/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(217803/500000)), ((125663/500000),(31657/55000)), ((513203/1000000),(872207/1000000)), ((23343/55000),(784753/1000000)), ((355343/500000),(220/251)), ((282197/500000),(430831/500000)), ((239273/1000000),(77427/100000)), ((19483/125000),(292493/500000)), ((272313/1000000),(220/251)), ((61913/200000),(220/251)), ((701927/1000000),1), ((3719/25000),(31657/55000)), ((204229/1000000),(506797/1000000)), ((771997/1000000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(771997/1000000)⟩, ⟨11,7,true,(19483/125000)⟩, ⟨12,7,false,(292493/500000)⟩, ⟨13,6,true,(239273/1000000)⟩, ⟨14,6,false,(77427/100000)⟩, ⟨15,9,true,(29061/100000)⟩, ⟨16,8,true,(272313/1000000)⟩, ⟨17,9,true,(61913/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(217803/500000)), ((125663/500000),(31657/55000)), ((513203/1000000),(872207/1000000)), ((23343/55000),(784753/1000000)), ((355343/500000),(220/251)), ((282197/500000),(430831/500000)), ((239273/1000000),(462737/1000000)), ((144253/500000),(292493/500000)), ((291319/1000000),(27173/40000)), ((8786/15625),(220/251)), ((701927/1000000),1), ((3719/25000),(31657/55000)), ((204229/1000000),(506797/1000000)), ((771997/1000000),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(359839/500000)⟩, ⟨19,8,false,(743379/1000000)⟩, ⟨20,6,false,(280359/500000)⟩, ⟨21,8,false,(27173/40000)⟩, ⟨22,9,true,(8786/15625)⟩, ⟨23,7,true,(144253/500000)⟩, ⟨24,6,false,(462737/1000000)⟩, ⟨25,8,true,(291319/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(217803/500000)), ((125663/500000),(262983/500000)), ((355343/500000),(872207/1000000)), ((248439/500000),(784753/1000000)), ((355343/500000),(872207/1000000)), ((282197/500000),(430831/500000)), ((239273/1000000),(462737/1000000)), ((144253/500000),(292493/500000)), ((69717/200000),(161721/250000)), ((141333/200000),(220/251)), ((753563/1000000),1), ((3719/25000),(31657/55000)), ((204229/1000000),(506797/1000000)), ((771997/1000000),1)]
def cutGroup4 : List Cut := [⟨26,8,false,(161721/250000)⟩, ⟨27,2,true,(355343/500000)⟩, ⟨27,4,false,(872207/1000000)⟩, ⟨28,1,false,(262983/500000)⟩, ⟨28,3,true,(248439/500000)⟩, ⟨29,8,true,(69717/200000)⟩, ⟨30,9,true,(141333/200000)⟩, ⟨31,10,true,(753563/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((149787/1000000),(418607/1000000)), ((192417/500000),(262983/500000)), ((355343/500000),(872207/1000000)), ((248439/500000),(784753/1000000)), ((720977/1000000),(872207/1000000)), ((296421/500000),(430831/500000)), ((239273/1000000),(462737/1000000)), ((144253/500000),(292493/500000)), ((69717/200000),(161721/250000)), ((141333/200000),(220/251)), ((753563/1000000),1), ((95409/500000),(31657/55000)), ((204229/1000000),(245541/500000)), ((41907/50000),1)]
def cutGroup5 : List Cut := [⟨32,0,true,(149787/1000000)⟩, ⟨0,1,true,(192417/500000)⟩, ⟨0,13,true,(41907/50000)⟩, ⟨1,0,false,(418607/1000000)⟩, ⟨1,5,true,(296421/500000)⟩, ⟨2,12,false,(245541/500000)⟩, ⟨4,11,true,(95409/500000)⟩, ⟨5,4,true,(720977/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((149787/1000000),(418607/1000000)), ((192417/500000),(262983/500000)), ((355343/500000),(421709/500000)), ((128067/250000),(770599/1000000)), ((720977/1000000),(872207/1000000)), ((296421/500000),(849047/1000000)), ((239273/1000000),(462737/1000000)), ((144253/500000),(292493/500000)), ((69717/200000),(161721/250000)), ((141333/200000),(220/251)), ((899543/1000000),1), ((95409/500000),(463303/1000000)), ((2049/8000),(245541/500000)), ((41907/50000),1)]
def cutGroup6 : List Cut := [⟨6,12,true,(2049/8000)⟩, ⟨7,2,false,(421709/500000)⟩, ⟨7,3,true,(128067/250000)⟩, ⟨7,10,true,(899543/1000000)⟩, ⟨7,11,false,(463303/1000000)⟩, ⟨8,3,false,(193293/250000)⟩, ⟨9,3,false,(770599/1000000)⟩, ⟨10,5,false,(849047/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((149787/1000000),(418607/1000000)), ((192417/500000),(262983/500000)), ((355343/500000),(421709/500000)), ((128067/250000),(770599/1000000)), ((720977/1000000),(872207/1000000)), ((296421/500000),(849047/1000000)), ((126291/500000),(462737/1000000)), ((168847/500000),(547139/1000000)), ((197487/500000),(319231/500000)), ((141333/200000),(849047/1000000)), ((899543/1000000),1), ((95409/500000),(463303/1000000)), ((2049/8000),(475449/1000000)), ((41907/50000),1)]
def cutGroup7 : List Cut := [⟨33,7,true,(296801/1000000)⟩, ⟨12,7,false,(547139/1000000)⟩, ⟨12,12,false,(475449/1000000)⟩, ⟨13,6,true,(126291/500000)⟩, ⟨34,7,true,(168847/500000)⟩, ⟨35,9,false,(849047/1000000)⟩, ⟨19,8,false,(319231/500000)⟩, ⟨36,8,true,(197487/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((149787/1000000),(418607/1000000)), ((192417/500000),(517259/1000000)), ((720977/1000000),(421709/500000)), ((302357/500000),(770599/1000000)), ((720977/1000000),(421709/500000)), ((296421/500000),(849047/1000000)), ((274619/1000000),(415673/1000000)), ((342331/1000000),(547139/1000000)), ((197487/500000),(121593/200000)), ((141333/200000),(849047/1000000)), ((899543/1000000),1), ((95409/500000),(463303/1000000)), ((2049/8000),(475449/1000000)), ((41907/50000),1)]
def cutGroup8 : List Cut := [⟨37,6,true,(274619/1000000)⟩, ⟨23,7,true,(342331/1000000)⟩, ⟨24,6,false,(415673/1000000)⟩, ⟨26,8,false,(121593/200000)⟩, ⟨27,2,true,(720977/1000000)⟩, ⟨27,4,false,(421709/500000)⟩, ⟨28,1,false,(517259/1000000)⟩, ⟨28,3,true,(302357/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((101399/500000),(48301/125000)), ((410971/1000000),(517259/1000000)), ((720977/1000000),(421709/500000)), ((302357/500000),(770599/1000000)), ((720977/1000000),(421709/500000)), ((41311/62500),(422293/500000)), ((274619/1000000),(415673/1000000)), ((342331/1000000),(68083/125000)), ((197487/500000),(121593/200000)), ((141333/200000),(849047/1000000)), ((899543/1000000),1), ((95409/500000),(463303/1000000)), ((2049/8000),(475449/1000000)), ((863089/1000000),1)]
def cutGroup9 : List Cut := [⟨38,5,false,(422293/500000)⟩, ⟨39,7,false,(68083/125000)⟩, ⟨40,5,true,(302357/500000)⟩, ⟨32,0,true,(101399/500000)⟩, ⟨0,1,true,(410971/1000000)⟩, ⟨0,13,true,(863089/1000000)⟩, ⟨1,0,false,(48301/125000)⟩, ⟨1,5,true,(41311/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((101399/500000),(48301/125000)), ((410971/1000000),(517259/1000000)), ((720977/1000000),(832597/1000000)), ((302357/500000),(74423/100000)), ((363261/500000),(421709/500000)), ((41311/62500),(422293/500000)), ((274619/1000000),(415673/1000000)), ((342331/1000000),(68083/125000)), ((197487/500000),(121593/200000)), ((141333/200000),(849047/1000000)), ((91953/100000),1), ((43011/200000),(218647/500000)), ((144203/500000),(436949/1000000)), ((863089/1000000),1)]
def cutGroup10 : List Cut := [⟨2,12,false,(436949/1000000)⟩, ⟨4,11,true,(43011/200000)⟩, ⟨5,4,true,(363261/500000)⟩, ⟨6,12,true,(144203/500000)⟩, ⟨7,2,false,(832597/1000000)⟩, ⟨7,10,true,(91953/100000)⟩, ⟨7,11,false,(218647/500000)⟩, ⟨8,3,false,(74423/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((101399/500000),(48301/125000)), ((410971/1000000),(517259/1000000)), ((720977/1000000),(832597/1000000)), ((302357/500000),(148719/200000)), ((363261/500000),(421709/500000)), ((41311/62500),(832437/1000000)), ((12769/40000),(415673/1000000)), ((408887/1000000),(497309/1000000)), ((197487/500000),(121593/200000)), ((141333/200000),(849047/1000000)), ((91953/100000),1), ((43011/200000),(218647/500000)), ((144203/500000),(419193/1000000)), ((88717/100000),1)]
def cutGroup11 : List Cut := [⟨9,3,false,(148719/200000)⟩, ⟨10,5,false,(832437/1000000)⟩, ⟨10,13,true,(88717/100000)⟩, ⟨12,7,false,(497309/1000000)⟩, ⟨12,12,false,(419193/1000000)⟩, ⟨13,6,true,(280511/1000000)⟩, ⟨34,6,true,(12769/40000)⟩, ⟨34,7,true,(408887/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((101399/500000),(19291/62500)), ((206511/500000),(517259/1000000)), ((720977/1000000),(832597/1000000)), ((302357/500000),(148719/200000)), ((363261/500000),(421709/500000)), ((41311/62500),(832437/1000000)), ((323091/1000000),(415673/1000000)), ((425653/1000000),(497309/1000000)), ((56809/125000),(112967/200000)), ((722197/1000000),(832437/1000000)), ((91953/100000),1), ((43011/200000),(218647/500000)), ((144203/500000),(419193/1000000)), ((88717/100000),1)]
def cutGroup12 : List Cut := [⟨35,9,false,(832437/1000000)⟩, ⟨19,8,false,(112967/200000)⟩, ⟨36,8,true,(56809/125000)⟩, ⟨37,6,true,(323091/1000000)⟩, ⟨22,9,true,(722197/1000000)⟩, ⟨23,0,false,(19291/62500)⟩, ⟨23,7,true,(425653/1000000)⟩, ⟨24,1,true,(206511/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((101399/500000),(19291/62500)), ((206511/500000),(31233/62500)), ((363261/500000),(832597/1000000)), ((316877/500000),(148719/200000)), ((363261/500000),(832597/1000000)), ((41311/62500),(797547/1000000)), ((323091/1000000),(382517/1000000)), ((425653/1000000),(497309/1000000)), ((56809/125000),(549483/1000000)), ((92829/125000),(832437/1000000)), ((91953/100000),1), ((43011/200000),(218647/500000)), ((144203/500000),(419193/1000000)), ((88717/100000),1)]
def cutGroup13 : List Cut := [⟨24,6,false,(382517/1000000)⟩, ⟨26,8,false,(549483/1000000)⟩, ⟨26,9,true,(92829/125000)⟩, ⟨27,2,true,(363261/500000)⟩, ⟨27,4,false,(832597/1000000)⟩, ⟨28,1,false,(31233/62500)⟩, ⟨28,3,true,(316877/500000)⟩, ⟨38,5,false,(797547/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨39,13,true,(57913/62500)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hAEP : 0 < sarea (W 0) (W 4) (W 6) := by
    exact Bracket.read_sound (b := (0,4,6)) (sg := true) hs (by decide +kernel)
  have hESP : 0 < sarea (W 4) (W 9) (W 6) := by
    exact Bracket.read_sound (b := (4,9,6)) (sg := true) hs (by decide +kernel)
  have hSAP : 0 < sarea (W 9) (W 0) (W 6) := by
    exact Bracket.read_sound (b := (9,0,6)) (sg := true) hs (by decide +kernel)
  have hinP : InTriangle (W 6) (V 0) (V 4) (V 6) := ⟨hAEP, hESP, hSAP⟩
  have hAEQ : 0 < sarea (W 0) (W 4) (W 7) := by
    exact Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)
  have hESQ : 0 < sarea (W 4) (W 9) (W 7) := by
    have hl := p.domain.abs_clearance (a := 4) (b := 9) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 9 7 false
            [(-1,[9, 12]), (1,[3, 12]), (1,[9]), (1,[8, 13]), (-1,[13]), (-1,[3, 8])] ((147592581/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  have hSAQ : 0 < sarea (W 9) (W 0) (W 7) := by
    exact Bracket.read_sound (b := (9,0,7)) (sg := true) hs (by decide +kernel)
  have hinQ : InTriangle (W 7) (V 0) (V 4) (V 6) := ⟨hAEQ, hESQ, hSAQ⟩
  have hcost := p.two_triangle_cost (i := 0) (j := 4) (k := 6) (by decide) (by decide) (by decide) hinP hinQ
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 4 9 true
      [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((84113962983/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  change (347/500:ℝ) ≤ sarea (W 0) (W 4) (W 9) at hcost
  norm_num [vertices,sixConfig,nConfig,sarea] at hcost hcap
  nlinarith only [hcost,hcap]

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAEP hBPS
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
  exact coordinate_false p hs hstate65

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmpm
