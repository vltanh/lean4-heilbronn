module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/FS route rpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmpp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (5,0,7) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,4) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf5 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb6 := (Bracket.fact (6,2,1) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (3,7,5) false
    exact h
  let tb7 := (Bracket.fact (3,7,5) false) :: tb6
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
  have hf8 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,2,4) true) :: tb8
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
  have hf10 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb12 := (Bracket.fact (6,8,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb13 := (Bracket.fact (6,8,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb14 := (Bracket.fact (7,8,0) false) :: tb13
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
  have hf15 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb16 := (Bracket.fact (7,8,1) false) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 0) (W 2) := ⟨Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,5,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb18 := (Bracket.fact (5,0,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,6,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,6,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,5,9), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨5,0,2,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 2 7 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 5 1 0 2 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 35, 18], ⟨areaIndex (2,5,6), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [4, 35, 18], ⟨areaIndex (2,5,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [5, 42, 19], ⟨areaIndex (2,7,9), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [62, 44, 60, 47, 17], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [63, 43, 58, 48, 18], ⟨areaIndex (2,3,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [63, 42, 62, 44, 9], ⟨areaIndex (0,2,9), true, (107811/1000000)⟩⟩, ⟨.polynomial 5, [46, 41, 45, 42, 3], ⟨areaIndex (2,5,6), true, (129087/1000000)⟩⟩, ⟨.polynomial 6, [3, 36, 50, 37, 7], ⟨areaIndex (2,3,5), true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,5), true, (21567/200000)⟩, ⟨areaIndex (2,5,6), true, (129087/1000000)⟩, ⟨areaIndex (0,2,9), true, (107811/1000000)⟩, ⟨areaIndex (2,3,9), true, (106073/1000000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,7,9), false, (566989/1000000)⟩, ⟨areaIndex (2,5,7), false, (380989/1000000)⟩, ⟨areaIndex (2,5,6), false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [66, 29, 56, 49, 15], ⟨areaIndex (2,5,7), true, (68553/500000)⟩⟩, ⟨.polynomial 8, [61, 30, 57, 39, 16], ⟨areaIndex (3,5,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 9, [52, 32, 3, 37, 14], ⟨areaIndex (4,5,6), true, (96317/1000000)⟩⟩, ⟨.polynomial 10, [7, 33, 52, 39, 13], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 11, [0, 31, 48, 34, 11], ⟨areaIndex (1,6,7), true, (94321/1000000)⟩⟩, ⟨.polynomial 12, [68, 34, 61, 51, 11], ⟨areaIndex (0,1,7), true, (8513/62500)⟩⟩, ⟨.polynomial 13, [8, 34, 61, 53, 20], ⟨areaIndex (2,1,9), true, (14123/125000)⟩⟩, ⟨.polynomial 14, [7, 2, 45, 51, 11, 34, 19], ⟨areaIndex (3,6,7), true, (3149/31250)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,7), true, (3149/31250)⟩, ⟨areaIndex (2,1,9), true, (14123/125000)⟩, ⟨areaIndex (0,1,7), true, (8513/62500)⟩, ⟨areaIndex (1,6,7), true, (94321/1000000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (4,5,6), true, (96317/1000000)⟩, ⟨areaIndex (3,5,7), true, (157597/1000000)⟩, ⟨areaIndex (2,5,7), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [72, 65, 9], ⟨areaIndex (0,2,5), true, (315087/1000000)⟩⟩, ⟨.polynomial 16, [67, 66, 6], ⟨areaIndex (0,4,5), true, (282317/1000000)⟩⟩, ⟨.polynomial 17, [66, 4, 39], ⟨areaIndex (0,5,1), true, (10069/31250)⟩⟩, ⟨.polynomial 18, [12, 22, 54], ⟨areaIndex (5,6,9), false, (265451/500000)⟩⟩, ⟨.polynomial 19, [11, 23, 37], ⟨areaIndex (2,7,9), false, (522883/1000000)⟩⟩, ⟨.polynomial 20, [42, 40, 8], ⟨areaIndex (5,1,6), true, (280321/1000000)⟩⟩, ⟨.polynomial 21, [77, 1], ⟨areaIndex (0,2,9), true, (27279/200000)⟩⟩, ⟨.polynomial 22, [4], ⟨areaIndex (0,3,1), true, (10069/31250)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,1), true, (10069/31250)⟩, ⟨areaIndex (0,2,9), true, (27279/200000)⟩, ⟨areaIndex (5,1,6), true, (280321/1000000)⟩, ⟨areaIndex (2,7,9), false, (522883/1000000)⟩, ⟨areaIndex (5,6,9), false, (265451/500000)⟩, ⟨areaIndex (0,5,1), true, (10069/31250)⟩, ⟨areaIndex (0,4,5), true, (282317/1000000)⟩, ⟨areaIndex (0,2,5), true, (315087/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [51], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [37, 61, 71, 81, 7, 67, 51], ⟨areaIndex (4,5,6), true, (64133/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [35, 0, 75, 76, 85, 71, 18], ⟨areaIndex (2,3,6), true, (94999/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [34, 48, 13, 75, 41, 40], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [35, 49, 14, 76, 39, 38], ⟨areaIndex (0,3,7), false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [36, 50, 15, 77, 12, 70], ⟨areaIndex (2,5,7), true, (142191/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [37, 51, 16, 78, 87, 34], ⟨areaIndex (2,1,7), false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,9, false⟩, [38, 52, 17, 79, 8, 34, 16], ⟨areaIndex (2,7,9), false, (505639/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,7,9), false, (505639/1000000)⟩, ⟨areaIndex (2,1,7), false, (589683/1000000)⟩, ⟨areaIndex (2,5,7), true, (142191/1000000)⟩, ⟨areaIndex (0,3,7), false, (722479/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (2,3,6), true, (94999/1000000)⟩, ⟨areaIndex (4,5,6), true, (64133/500000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [39, 53, 18, 80, 85, 65, 64], ⟨areaIndex (3,4,7), true, (5747/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [40, 54, 19, 81, 9, 35], ⟨areaIndex (3,1,7), false, (146019/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [37, 51, 68, 4, 91, 15, 81], ⟨areaIndex (0,1,7), true, (177927/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [4, 22, 71, 23, 27, 65, 25], ⟨areaIndex (3,5,6), true, (209343/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [5, 23, 72, 24, 78, 63, 62], ⟨areaIndex (4,5,6), true, (66579/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [5, 52, 72, 73, 7, 76], ⟨areaIndex (2,5,6), true, (153797/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [40, 16, 66, 2, 34, 79], ⟨areaIndex (2,1,6), true, (2689/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 26, 23, 67, 98, 96, 94], ⟨areaIndex (0,2,6), true, (15327/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,6), true, (15327/125000)⟩, ⟨areaIndex (2,1,6), true, (2689/25000)⟩, ⟨areaIndex (2,5,6), true, (153797/1000000)⟩, ⟨areaIndex (4,5,6), true, (66579/500000)⟩, ⟨areaIndex (3,5,6), true, (209343/1000000)⟩, ⟨areaIndex (0,1,7), true, (177927/1000000)⟩, ⟨areaIndex (3,1,7), false, (146019/250000)⟩, ⟨areaIndex (3,4,7), true, (5747/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,3, false⟩, [20, 55, 57, 59, 32, 13, 35], ⟨areaIndex (2,3,7), true, (99187/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [21, 56, 58, 60, 3, 80], ⟨areaIndex (2,5,7), true, (148511/1000000)⟩⟩, ⟨.polynomial 24, [2, 91, 4], ⟨areaIndex (0,2,5), true, (369413/1000000)⟩⟩, ⟨.polynomial 25, [3, 89, 79], ⟨areaIndex (0,2,7), true, (38577/125000)⟩⟩, ⟨.polynomial 26, [94, 93, 7], ⟨areaIndex (0,4,5), true, (159579/500000)⟩⟩, ⟨.polynomial 27, [93, 10, 66], ⟨areaIndex (0,5,1), true, (363927/1000000)⟩⟩, ⟨.polynomial 0, [49, 8, 81], ⟨areaIndex (5,6,9), false, (31637/62500)⟩⟩, ⟨.polynomial 28, [8, 83, 34], ⟨areaIndex (2,1,7), true, (294881/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,1,7), true, (294881/1000000)⟩, ⟨areaIndex (5,6,9), false, (31637/62500)⟩, ⟨areaIndex (0,5,1), true, (363927/1000000)⟩, ⟨areaIndex (0,4,5), true, (159579/500000)⟩, ⟨areaIndex (0,2,7), true, (38577/125000)⟩, ⟨areaIndex (0,2,5), true, (369413/1000000)⟩, ⟨areaIndex (2,5,7), true, (148511/1000000)⟩, ⟨areaIndex (2,3,7), true, (99187/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 3, [107, 87, 25, 40, 62], ⟨areaIndex (2,3,9), true, (22971/200000)⟩⟩, ⟨.polynomial 5, [7, 84, 88, 85, 17], ⟨areaIndex (2,5,6), true, (154959/1000000)⟩⟩, ⟨.polynomial 29, [109, 80, 26, 42, 61], ⟨areaIndex (2,3,1), true, (113277/1000000)⟩⟩, ⟨.polynomial 30, [27, 80, 102, 81, 62], ⟨areaIndex (3,1,8), true, (6739/62500)⟩⟩, ⟨.polynomial 31, [97, 82, 1, 85, 27], ⟨areaIndex (2,3,5), true, (108921/1000000)⟩⟩, ⟨.polynomial 32, [86, 1, 84, 83, 28], ⟨areaIndex (3,5,8), true, (107987/1000000)⟩⟩, ⟨.polynomial 7, [11, 75, 102, 95, 61], ⟨areaIndex (2,5,7), true, (74923/500000)⟩⟩, ⟨.polynomial 33, [12, 75, 9, 94, 59], ⟨areaIndex (0,5,9), true, (68369/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,5,9), true, (68369/200000)⟩, ⟨areaIndex (2,5,7), true, (74923/500000)⟩, ⟨areaIndex (3,5,8), true, (107987/1000000)⟩, ⟨areaIndex (2,3,5), true, (108921/1000000)⟩, ⟨areaIndex (3,1,8), true, (6739/62500)⟩, ⟨areaIndex (2,3,1), true, (113277/1000000)⟩, ⟨areaIndex (2,5,6), true, (154959/1000000)⟩, ⟨areaIndex (2,3,9), true, (22971/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [1, 76, 95, 77, 60], ⟨areaIndex (5,7,9), true, (187/2000)⟩⟩, ⟨.polynomial 35, [7, 0, 96, 76, 10], ⟨areaIndex (2,5,7), true, (156127/1000000)⟩⟩, ⟨.polynomial 36, [34, 36, 12, 86, 60], ⟨areaIndex (0,1,6), true, (141663/1000000)⟩⟩, ⟨.polynomial 10, [8, 37, 100, 87, 61], ⟨areaIndex (2,1,6), true, (13733/125000)⟩⟩, ⟨.polynomial 13, [37, 80, 107, 99, 66], ⟨areaIndex (2,1,9), true, (29253/250000)⟩⟩, ⟨.polynomial 37, [1, 109, 97, 15, 13, 110, 75], ⟨areaIndex (1,6,7), true, (103603/1000000)⟩⟩, ⟨.polynomial 38, [98, 6, 96, 111, 97, 110, 76], ⟨areaIndex (6,7,9), true, (96213/1000000)⟩⟩, ⟨.polynomial 39, [39, 99, 91, 19, 4, 22, 32], ⟨areaIndex (0,3,6), true, (30829/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,6), true, (30829/250000)⟩, ⟨areaIndex (6,7,9), true, (96213/1000000)⟩, ⟨areaIndex (1,6,7), true, (103603/1000000)⟩, ⟨areaIndex (2,1,9), true, (29253/250000)⟩, ⟨areaIndex (2,1,6), true, (13733/125000)⟩, ⟨areaIndex (0,1,6), true, (141663/1000000)⟩, ⟨areaIndex (2,5,7), true, (156127/1000000)⟩, ⟨areaIndex (5,7,9), true, (187/2000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [11, 2, 94, 100, 13, 83, 68], ⟨areaIndex (3,6,7), true, (102893/1000000)⟩⟩, ⟨.polynomial 40, [22, 81, 19, 99, 122, 8, 69], ⟨areaIndex (0,7,9), true, (21533/125000)⟩⟩, ⟨.polynomial 41, [2, 115, 30], ⟨areaIndex (0,3,5), true, (425659/1000000)⟩⟩, ⟨.polynomial 18, [17, 70, 102], ⟨areaIndex (5,6,9), false, (50503/100000)⟩⟩, ⟨.polynomial 19, [10, 71, 11], ⟨areaIndex (2,7,9), false, (251681/500000)⟩⟩, ⟨.polynomial 42, [9, 105, 7], ⟨areaIndex (2,1,7), true, (306467/1000000)⟩⟩, ⟨.polynomial 43, [106, 105, 7], ⟨areaIndex (2,7,9), true, (282213/1000000)⟩⟩, ⟨.polynomial 20, [92, 90, 9], ⟨areaIndex (5,1,6), true, (289603/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,1,6), true, (289603/1000000)⟩, ⟨areaIndex (2,7,9), true, (282213/1000000)⟩, ⟨areaIndex (2,1,7), true, (306467/1000000)⟩, ⟨areaIndex (2,7,9), false, (251681/500000)⟩, ⟨areaIndex (5,6,9), false, (50503/100000)⟩, ⟨areaIndex (0,3,5), true, (425659/1000000)⟩, ⟨areaIndex (0,7,9), true, (21533/125000)⟩, ⟨areaIndex (3,6,7), true, (102893/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [28, 3], ⟨areaIndex (0,2,9), true, (156763/1000000)⟩⟩, ⟨.polynomial 22, [27], ⟨areaIndex (0,3,1), true, (363927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [46, 110, 120, 34, 29, 116, 100], ⟨areaIndex (4,5,6), true, (142093/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [83, 99, 16, 125, 134, 120, 24], ⟨areaIndex (2,3,6), true, (5969/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,9, false⟩, [83, 97, 41, 124, 3, 79, 15], ⟨areaIndex (2,7,9), false, (502201/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [84, 98, 42, 125, 10, 107], ⟨areaIndex (3,5,7), true, (39443/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [85, 99, 43, 126, 4, 80], ⟨areaIndex (3,1,7), false, (578197/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [83, 100, 9, 21, 118, 99], ⟨areaIndex (5,7,9), true, (23549/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,7,9), true, (23549/250000)⟩, ⟨areaIndex (3,1,7), false, (578197/1000000)⟩, ⟨areaIndex (3,5,7), true, (39443/250000)⟩, ⟨areaIndex (2,7,9), false, (502201/1000000)⟩, ⟨areaIndex (2,3,6), true, (5969/62500)⟩, ⟨areaIndex (4,5,6), true, (142093/1000000)⟩, ⟨areaIndex (0,3,1), true, (363927/1000000)⟩, ⟨areaIndex (0,2,9), true, (156763/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [83, 0, 9, 22, 137, 34, 127], ⟨areaIndex (0,1,7), true, (9727/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [50, 19, 117, 21, 28, 111, 3], ⟨areaIndex (3,5,6), true, (26287/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [5, 19, 117, 118, 24, 121], ⟨areaIndex (2,5,6), true, (15743/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [85, 11, 111, 1, 32, 124], ⟨areaIndex (2,1,6), true, (13883/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 22, 19, 112, 143, 141, 40], ⟨areaIndex (0,2,6), true, (399/3125)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,3, false⟩, [17, 22, 5, 104, 32, 9, 36], ⟨areaIndex (2,3,7), true, (101623/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [18, 23, 6, 105, 3, 125], ⟨areaIndex (2,5,7), true, (157161/1000000)⟩⟩, ⟨.polynomial 24, [2, 136, 4], ⟨areaIndex (0,2,5), true, (37811/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,5), true, (37811/100000)⟩, ⟨areaIndex (2,5,7), true, (157161/1000000)⟩, ⟨areaIndex (2,3,7), true, (101623/1000000)⟩, ⟨areaIndex (0,2,6), true, (399/3125)⟩, ⟨areaIndex (2,1,6), true, (13883/125000)⟩, ⟨areaIndex (2,5,6), true, (15743/100000)⟩, ⟨areaIndex (3,5,6), true, (26287/125000)⟩, ⟨areaIndex (0,1,7), true, (9727/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [3, 134, 124], ⟨areaIndex (0,2,7), true, (3921/12500)⟩⟩, ⟨.polynomial 26, [139, 138, 14], ⟨areaIndex (0,4,5), true, (328093/1000000)⟩⟩, ⟨.polynomial 27, [138, 9, 111], ⟨areaIndex (0,5,1), true, (19027/50000)⟩⟩, ⟨.polynomial 44, [139, 25, 11], ⟨areaIndex (0,5,9), true, (17973/50000)⟩⟩, ⟨.polynomial 45, [96, 5, 113], ⟨areaIndex (2,1,7), false, (589169/1000000)⟩⟩, ⟨.polynomial 0, [96, 10, 128], ⟨areaIndex (5,6,9), false, (502559/1000000)⟩⟩, ⟨.polynomial 1, [97, 7, 14], ⟨areaIndex (2,7,9), false, (7838/15625)⟩⟩, ⟨.polynomial 28, [11, 131, 33], ⟨areaIndex (2,1,7), true, (307667/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,1,7), true, (307667/1000000)⟩, ⟨areaIndex (2,7,9), false, (7838/15625)⟩, ⟨areaIndex (5,6,9), false, (502559/1000000)⟩, ⟨areaIndex (2,1,7), false, (589169/1000000)⟩, ⟨areaIndex (0,5,9), true, (17973/50000)⟩, ⟨areaIndex (0,5,1), true, (19027/50000)⟩, ⟨areaIndex (0,4,5), true, (328093/1000000)⟩, ⟨areaIndex (0,2,7), true, (3921/12500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 5, [9, 131, 135, 132, 1], ⟨areaIndex (2,5,6), true, (789/5000)⟩⟩, ⟨.polynomial 29, [156, 127, 23, 44, 108], ⟨areaIndex (2,3,1), true, (118861/1000000)⟩⟩, ⟨.polynomial 30, [24, 44, 149, 128, 109], ⟨areaIndex (3,1,8), true, (118473/1000000)⟩⟩, ⟨.polynomial 6, [1, 45, 142, 129, 99], ⟨areaIndex (2,3,5), true, (112141/1000000)⟩⟩, ⟨.polynomial 32, [133, 1, 131, 130, 75], ⟨areaIndex (3,5,8), true, (109811/1000000)⟩⟩, ⟨.polynomial 34, [14, 121, 140, 122, 105], ⟨areaIndex (5,7,9), true, (9431/100000)⟩⟩, ⟨.polynomial 35, [5, 0, 141, 121, 8], ⟨areaIndex (2,5,7), true, (158039/1000000)⟩⟩, ⟨.polynomial 36, [29, 31, 12, 131, 105], ⟨areaIndex (0,1,6), true, (80311/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,1,6), true, (80311/500000)⟩, ⟨areaIndex (2,5,7), true, (158039/1000000)⟩, ⟨areaIndex (5,7,9), true, (9431/100000)⟩, ⟨areaIndex (3,5,8), true, (109811/1000000)⟩, ⟨areaIndex (2,3,5), true, (112141/1000000)⟩, ⟨areaIndex (3,1,8), true, (118473/1000000)⟩, ⟨areaIndex (2,3,1), true, (118861/1000000)⟩, ⟨areaIndex (2,5,6), true, (789/5000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [6, 32, 145, 132, 106], ⟨areaIndex (2,1,6), true, (112909/1000000)⟩⟩, ⟨.polynomial 37, [0, 153, 141, 14, 9, 154, 119], ⟨areaIndex (1,6,7), true, (13497/125000)⟩⟩, ⟨.polynomial 38, [142, 14, 35, 155, 141, 154, 120], ⟨areaIndex (6,7,9), true, (99021/1000000)⟩⟩, ⟨.polynomial 39, [33, 143, 135, 18, 3, 21, 14], ⟨areaIndex (0,3,6), true, (16833/125000)⟩⟩, ⟨.polynomial 46, [144, 34, 154, 10, 19, 136, 29], ⟨areaIndex (0,2,6), true, (128107/1000000)⟩⟩, ⟨.polynomial 14, [9, 3, 139, 145, 11, 128, 113], ⟨areaIndex (3,6,7), true, (104493/1000000)⟩⟩, ⟨.polynomial 40, [22, 126, 19, 39, 167, 8, 114], ⟨areaIndex (0,7,9), true, (22537/125000)⟩⟩, ⟨.polynomial 47, [2, 157, 147], ⟨areaIndex (0,2,7), true, (314107/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,7), true, (314107/1000000)⟩, ⟨areaIndex (0,7,9), true, (22537/125000)⟩, ⟨areaIndex (3,6,7), true, (104493/1000000)⟩, ⟨areaIndex (0,2,6), true, (128107/1000000)⟩, ⟨areaIndex (0,3,6), true, (16833/125000)⟩, ⟨areaIndex (6,7,9), true, (99021/1000000)⟩, ⟨areaIndex (1,6,7), true, (13497/125000)⟩, ⟨areaIndex (2,1,6), true, (112909/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [4, 161, 30], ⟨areaIndex (0,3,5), true, (10949/25000)⟩⟩, ⟨.polynomial 48, [117, 10, 134], ⟨areaIndex (2,1,7), false, (588291/1000000)⟩⟩, ⟨.polynomial 18, [17, 117, 149], ⟨areaIndex (5,6,9), false, (502189/1000000)⟩⟩, ⟨.polynomial 19, [12, 118, 13], ⟨areaIndex (2,7,9), false, (3129/6250)⟩⟩, ⟨.polynomial 42, [11, 152, 10], ⟨areaIndex (2,1,7), true, (62777/200000)⟩⟩, ⟨.polynomial 43, [153, 152, 10], ⟨areaIndex (2,7,9), true, (285021/1000000)⟩⟩, ⟨.polynomial 20, [139, 137, 12], ⟨areaIndex (5,1,6), true, (36747/125000)⟩⟩, ⟨.polynomial 21, [7, 3], ⟨areaIndex (0,2,9), true, (40097/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,9), true, (40097/250000)⟩, ⟨areaIndex (5,1,6), true, (36747/125000)⟩, ⟨areaIndex (2,7,9), true, (285021/1000000)⟩, ⟨areaIndex (2,1,7), true, (62777/200000)⟩, ⟨areaIndex (2,7,9), false, (3129/6250)⟩, ⟨areaIndex (5,6,9), false, (502189/1000000)⟩, ⟨areaIndex (2,1,7), false, (588291/1000000)⟩, ⟨areaIndex (0,3,5), true, (10949/25000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [29], ⟨areaIndex (0,3,1), true, (19027/50000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [93, 157, 167, 12, 31, 163, 147], ⟨areaIndex (4,5,6), true, (71793/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [129, 143, 41, 170, 9, 152], ⟨areaIndex (3,5,7), true, (31901/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [130, 144, 42, 171, 2, 125], ⟨areaIndex (3,1,7), false, (35991/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [128, 145, 7, 21, 163, 144], ⟨areaIndex (5,7,9), true, (11801/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [128, 0, 7, 22, 182, 34, 172], ⟨areaIndex (0,1,7), true, (201839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [129, 1, 8, 23, 129], ⟨areaIndex (2,7,9), false, (250271/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [13, 21, 163, 22, 27, 157, 4], ⟨areaIndex (3,5,6), true, (106607/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,6), true, (106607/500000)⟩, ⟨areaIndex (2,7,9), false, (250271/500000)⟩, ⟨areaIndex (0,1,7), true, (201839/1000000)⟩, ⟨areaIndex (5,7,9), true, (11801/125000)⟩, ⟨areaIndex (3,1,7), false, (35991/62500)⟩, ⟨areaIndex (3,5,7), true, (31901/200000)⟩, ⟨areaIndex (4,5,6), true, (71793/500000)⟩, ⟨areaIndex (0,3,1), true, (19027/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [1, 21, 163, 164, 25, 167], ⟨areaIndex (2,5,6), true, (158307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [131, 10, 157, 1, 16, 8], ⟨areaIndex (0,3,6), true, (69519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [132, 11, 158, 2, 32, 171], ⟨areaIndex (2,1,6), true, (56751/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 25, 21, 159, 190, 188, 19], ⟨areaIndex (0,2,6), true, (32177/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [17, 25, 7, 151, 3, 171], ⟨areaIndex (2,5,7), true, (158281/1000000)⟩⟩, ⟨.polynomial 25, [1, 179, 169], ⟨areaIndex (0,2,7), true, (78677/250000)⟩⟩, ⟨.polynomial 49, [4, 183, 6], ⟨areaIndex (0,3,5), true, (111313/250000)⟩⟩, ⟨.polynomial 26, [185, 184, 13], ⟨areaIndex (0,4,5), true, (164793/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,5), true, (164793/500000)⟩, ⟨areaIndex (0,3,5), true, (111313/250000)⟩, ⟨areaIndex (0,2,7), true, (78677/250000)⟩, ⟨areaIndex (2,5,7), true, (158281/1000000)⟩, ⟨areaIndex (0,2,6), true, (32177/250000)⟩, ⟨areaIndex (2,1,6), true, (56751/500000)⟩, ⟨areaIndex (0,3,6), true, (69519/500000)⟩, ⟨areaIndex (2,5,6), true, (158307/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [184, 10, 157], ⟨areaIndex (0,5,1), true, (387839/1000000)⟩⟩, ⟨.polynomial 44, [185, 26, 12], ⟨areaIndex (0,5,9), true, (45963/125000)⟩⟩, ⟨.polynomial 0, [141, 9, 173], ⟨areaIndex (5,6,9), false, (250841/500000)⟩⟩, ⟨.polynomial 1, [142, 6, 14], ⟨areaIndex (2,7,9), false, (5003/10000)⟩⟩, ⟨.polynomial 28, [9, 176, 34], ⟨areaIndex (2,1,7), true, (157239/500000)⟩⟩, ⟨.polynomial 5, [8, 176, 180, 177, 1], ⟨areaIndex (2,5,6), true, (158429/1000000)⟩⟩, ⟨.polynomial 29, [201, 172, 21, 42, 153], ⟨areaIndex (2,3,1), true, (122323/1000000)⟩⟩, ⟨.polynomial 50, [8, 171, 22, 15, 145], ⟨areaIndex (0,3,6), true, (34953/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,6), true, (34953/250000)⟩, ⟨areaIndex (2,3,1), true, (122323/1000000)⟩, ⟨areaIndex (2,5,6), true, (158429/1000000)⟩, ⟨areaIndex (2,1,7), true, (157239/500000)⟩, ⟨areaIndex (2,7,9), false, (5003/10000)⟩, ⟨areaIndex (5,6,9), false, (250841/500000)⟩, ⟨areaIndex (0,5,9), true, (45963/125000)⟩, ⟨areaIndex (0,5,1), true, (387839/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [23, 43, 195, 174, 155], ⟨areaIndex (3,1,8), true, (3791/31250)⟩⟩, ⟨.polynomial 6, [2, 44, 188, 175, 145], ⟨areaIndex (2,3,5), true, (56503/500000)⟩⟩, ⟨.polynomial 32, [179, 1, 177, 176, 121], ⟨areaIndex (3,5,8), true, (110297/1000000)⟩⟩, ⟨.polynomial 34, [14, 167, 186, 168, 151], ⟨areaIndex (5,7,9), true, (18887/200000)⟩⟩, ⟨.polynomial 35, [6, 0, 187, 167, 9], ⟨areaIndex (2,5,7), true, (158473/1000000)⟩⟩, ⟨.polynomial 10, [6, 30, 190, 177, 151], ⟨areaIndex (2,1,6), true, (114663/1000000)⟩⟩, ⟨.polynomial 37, [0, 198, 186, 13, 9, 199, 164], ⟨areaIndex (1,6,7), true, (55057/500000)⟩⟩, ⟨.polynomial 38, [187, 13, 33, 200, 186, 199, 165], ⟨areaIndex (6,7,9), true, (10051/100000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (6,7,9), true, (10051/100000)⟩, ⟨areaIndex (1,6,7), true, (55057/500000)⟩, ⟨areaIndex (2,1,6), true, (114663/1000000)⟩, ⟨areaIndex (2,5,7), true, (158473/1000000)⟩, ⟨areaIndex (5,7,9), true, (18887/200000)⟩, ⟨areaIndex (3,5,8), true, (110297/1000000)⟩, ⟨areaIndex (2,3,5), true, (56503/500000)⟩, ⟨areaIndex (3,1,8), true, (3791/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [188, 31, 198, 9, 18, 180, 28], ⟨areaIndex (0,2,6), true, (33009/250000)⟩⟩, ⟨.polynomial 51, [19, 173, 35, 16, 33, 174, 157], ⟨areaIndex (0,7,9), true, (23043/125000)⟩⟩, ⟨.polynomial 47, [1, 200, 190], ⟨areaIndex (0,2,7), true, (79509/250000)⟩⟩, ⟨.polynomial 41, [11, 204, 27], ⟨areaIndex (0,3,5), true, (223013/500000)⟩⟩, ⟨.polynomial 48, [160, 7, 177], ⟨areaIndex (2,1,7), false, (587857/1000000)⟩⟩, ⟨.polynomial 18, [15, 160, 192], ⟨areaIndex (5,6,9), false, (12539/25000)⟩⟩, ⟨.polynomial 19, [9, 161, 10], ⟨areaIndex (2,7,9), false, (500081/1000000)⟩⟩, ⟨.polynomial 42, [9, 195, 8], ⟨areaIndex (2,1,7), true, (317777/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,1,7), true, (317777/1000000)⟩, ⟨areaIndex (2,7,9), false, (500081/1000000)⟩, ⟨areaIndex (5,6,9), false, (12539/25000)⟩, ⟨areaIndex (2,1,7), false, (587857/1000000)⟩, ⟨areaIndex (0,3,5), true, (223013/500000)⟩, ⟨areaIndex (0,2,7), true, (79509/250000)⟩, ⟨areaIndex (0,7,9), true, (23043/125000)⟩, ⟨areaIndex (0,2,6), true, (33009/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [196, 195, 8], ⟨areaIndex (2,7,9), true, (28651/100000)⟩⟩, ⟨.polynomial 20, [182, 180, 10], ⟨areaIndex (5,1,6), true, (148057/500000)⟩⟩, ⟨.polynomial 21, [7, 3], ⟨areaIndex (0,2,9), true, (20321/125000)⟩⟩, ⟨.polynomial 22, [26], ⟨areaIndex (0,3,1), true, (387839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [136, 200, 210, 11, 28, 206, 190], ⟨areaIndex (4,5,6), true, (28767/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [172, 186, 39, 213, 9, 195], ⟨areaIndex (3,5,7), true, (80321/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [173, 187, 40, 214, 2, 168], ⟨areaIndex (3,1,7), false, (143707/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [171, 188, 7, 18, 206, 187], ⟨areaIndex (5,7,9), true, (11807/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,7,9), true, (11807/125000)⟩, ⟨areaIndex (3,1,7), false, (143707/250000)⟩, ⟨areaIndex (3,5,7), true, (80321/500000)⟩, ⟨areaIndex (4,5,6), true, (28767/200000)⟩, ⟨areaIndex (0,3,1), true, (387839/1000000)⟩, ⟨areaIndex (0,2,9), true, (20321/125000)⟩, ⟨areaIndex (5,1,6), true, (148057/500000)⟩, ⟨areaIndex (2,7,9), true, (28651/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [171, 0, 7, 19, 225, 31, 215], ⟨areaIndex (0,1,7), true, (41037/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [172, 1, 8, 20, 172], ⟨areaIndex (2,7,9), false, (25003/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [13, 19, 206, 20, 24, 200, 4], ⟨areaIndex (3,5,6), true, (214211/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [1, 19, 206, 207, 22, 210], ⟨areaIndex (2,5,6), true, (7927/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [174, 10, 200, 1, 16, 8], ⟨areaIndex (0,3,6), true, (142111/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [175, 11, 201, 2, 30, 214], ⟨areaIndex (2,1,6), true, (57481/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [16, 22, 6, 193, 2, 213], ⟨areaIndex (2,5,7), true, (158539/1000000)⟩⟩, ⟨.polynomial 49, [2, 224, 4], ⟨areaIndex (0,3,5), true, (224661/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,5), true, (224661/500000)⟩, ⟨areaIndex (2,5,7), true, (158539/1000000)⟩, ⟨areaIndex (2,1,6), true, (57481/500000)⟩, ⟨areaIndex (0,3,6), true, (142111/1000000)⟩, ⟨areaIndex (2,5,6), true, (7927/50000)⟩, ⟨areaIndex (3,5,6), true, (214211/1000000)⟩, ⟨areaIndex (2,7,9), false, (25003/50000)⟩, ⟨areaIndex (0,1,7), true, (41037/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [226, 225, 11], ⟨areaIndex (0,4,5), true, (65967/200000)⟩⟩, ⟨.polynomial 27, [225, 8, 198], ⟨areaIndex (0,5,1), true, (78237/200000)⟩⟩, ⟨.polynomial 44, [226, 24, 10], ⟨areaIndex (0,5,9), true, (1859/5000)⟩⟩, ⟨.polynomial 0, [182, 7, 214], ⟨areaIndex (5,6,9), false, (501449/1000000)⟩⟩, ⟨.polynomial 1, [183, 5, 12], ⟨areaIndex (2,7,9), false, (249997/500000)⟩⟩, ⟨.polynomial 28, [7, 217, 30], ⟨areaIndex (2,1,7), true, (79519/250000)⟩⟩, ⟨.polynomial 5, [7, 217, 221, 218, 1], ⟨areaIndex (2,5,6), true, (79287/500000)⟩⟩, ⟨.polynomial 29, [242, 213, 19, 37, 194], ⟨areaIndex (2,3,1), true, (3091/25000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,1), true, (3091/25000)⟩, ⟨areaIndex (2,5,6), true, (79287/500000)⟩, ⟨areaIndex (2,1,7), true, (79519/250000)⟩, ⟨areaIndex (2,7,9), false, (249997/500000)⟩, ⟨areaIndex (5,6,9), false, (501449/1000000)⟩, ⟨areaIndex (0,5,9), true, (1859/5000)⟩, ⟨areaIndex (0,5,1), true, (78237/200000)⟩, ⟨areaIndex (0,4,5), true, (65967/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [8, 212, 20, 13, 186], ⟨areaIndex (0,3,6), true, (142461/1000000)⟩⟩, ⟨.polynomial 30, [21, 38, 236, 215, 196], ⟨areaIndex (3,1,8), true, (122441/1000000)⟩⟩, ⟨.polynomial 6, [2, 39, 229, 216, 186], ⟨areaIndex (2,3,5), true, (113303/1000000)⟩⟩, ⟨.polynomial 32, [220, 1, 218, 217, 162], ⟨areaIndex (3,5,8), true, (110491/1000000)⟩⟩, ⟨.polynomial 34, [13, 208, 227, 209, 192], ⟨areaIndex (5,7,9), true, (94463/1000000)⟩⟩, ⟨.polynomial 35, [6, 0, 228, 208, 9], ⟨areaIndex (2,5,7), true, (158583/1000000)⟩⟩, ⟨.polynomial 36, [26, 28, 12, 218, 192], ⟨areaIndex (0,1,6), true, (172533/1000000)⟩⟩, ⟨.polynomial 10, [7, 29, 232, 219, 193], ⟨areaIndex (2,1,6), true, (57703/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,1,6), true, (57703/500000)⟩, ⟨areaIndex (0,1,6), true, (172533/1000000)⟩, ⟨areaIndex (2,5,7), true, (158583/1000000)⟩, ⟨areaIndex (5,7,9), true, (94463/1000000)⟩, ⟨areaIndex (3,5,8), true, (110491/1000000)⟩, ⟨areaIndex (2,3,5), true, (113303/1000000)⟩, ⟨areaIndex (3,1,8), true, (122441/1000000)⟩, ⟨areaIndex (0,3,6), true, (142461/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [0, 240, 228, 14, 10, 241, 206], ⟨areaIndex (1,6,7), true, (2223/20000)⟩⟩, ⟨.polynomial 38, [229, 14, 32, 242, 228, 241, 207], ⟨areaIndex (6,7,9), true, (101263/1000000)⟩⟩, ⟨.polynomial 46, [230, 30, 240, 10, 39, 222, 27], ⟨areaIndex (0,2,6), true, (26841/200000)⟩⟩, ⟨.polynomial 51, [40, 215, 34, 17, 32, 216, 199], ⟨areaIndex (0,7,9), true, (37357/200000)⟩⟩, ⟨.polynomial 47, [1, 242, 232], ⟨areaIndex (0,2,7), true, (64041/200000)⟩⟩, ⟨.polynomial 41, [12, 246, 26], ⟨areaIndex (0,3,5), true, (56209/125000)⟩⟩, ⟨.polynomial 48, [202, 8, 219], ⟨areaIndex (2,1,7), false, (587747/1000000)⟩⟩, ⟨.polynomial 18, [16, 202, 234], ⟨areaIndex (5,6,9), false, (100283/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,9), false, (100283/200000)⟩, ⟨areaIndex (2,1,7), false, (587747/1000000)⟩, ⟨areaIndex (0,3,5), true, (56209/125000)⟩, ⟨areaIndex (0,2,7), true, (64041/200000)⟩, ⟨areaIndex (0,7,9), true, (37357/200000)⟩, ⟨areaIndex (0,2,6), true, (26841/200000)⟩, ⟨areaIndex (6,7,9), true, (101263/1000000)⟩, ⟨areaIndex (1,6,7), true, (2223/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [10, 203, 11], ⟨areaIndex (2,7,9), false, (499943/1000000)⟩⟩, ⟨.polynomial 42, [9, 237, 8], ⟨areaIndex (2,1,7), true, (79889/250000)⟩⟩, ⟨.polynomial 43, [238, 237, 8], ⟨areaIndex (2,7,9), true, (287263/1000000)⟩⟩, ⟨.polynomial 20, [224, 222, 10], ⟨areaIndex (5,1,6), true, (5943/20000)⟩⟩, ⟨.polynomial 52, [223, 15, 10], ⟨areaIndex (5,6,9), true, (144363/500000)⟩⟩, ⟨.polynomial 21, [8, 4], ⟨areaIndex (0,2,9), true, (163719/1000000)⟩⟩, ⟨.polynomial 22, [28], ⟨areaIndex (0,3,1), true, (78237/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [179, 243, 253, 12, 30, 249, 233], ⟨areaIndex (4,5,6), true, (143877/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,5,6), true, (143877/1000000)⟩, ⟨areaIndex (0,3,1), true, (78237/200000)⟩, ⟨areaIndex (0,2,9), true, (163719/1000000)⟩, ⟨areaIndex (5,6,9), true, (144363/500000)⟩, ⟨areaIndex (5,1,6), true, (5943/20000)⟩, ⟨areaIndex (2,7,9), true, (287263/1000000)⟩, ⟨areaIndex (2,1,7), true, (79889/250000)⟩, ⟨areaIndex (2,7,9), false, (499943/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [216, 232, 17, 258, 267, 253, 24], ⟨areaIndex (2,3,6), true, (6049/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [216, 230, 40, 257, 11, 239], ⟨areaIndex (3,5,7), true, (40289/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [217, 231, 41, 258, 3, 212], ⟨areaIndex (3,1,7), false, (143589/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [215, 232, 9, 21, 250, 231], ⟨areaIndex (5,7,9), true, (23617/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [215, 7, 247, 29, 216, 232], ⟨areaIndex (5,1,6), false, (134831/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [216, 1, 10, 23, 270, 35, 260], ⟨areaIndex (0,1,7), true, (51689/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [217, 2, 11, 24, 217], ⟨areaIndex (2,7,9), false, (249969/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [16, 22, 251, 23, 28, 245, 5], ⟨areaIndex (3,5,6), true, (214583/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,5,6), true, (214583/1000000)⟩, ⟨areaIndex (2,7,9), false, (249969/500000)⟩, ⟨areaIndex (0,1,7), true, (51689/250000)⟩, ⟨areaIndex (5,1,6), false, (134831/250000)⟩, ⟨areaIndex (5,7,9), true, (23617/250000)⟩, ⟨areaIndex (3,1,7), false, (143589/250000)⟩, ⟨areaIndex (3,5,7), true, (40289/250000)⟩, ⟨areaIndex (2,3,6), true, (6049/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [1, 22, 251, 252, 26, 255], ⟨areaIndex (2,5,6), true, (793/5000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [219, 13, 245, 1, 33, 258], ⟨areaIndex (2,1,6), true, (115553/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 25, 237, 239, 31, 34, 9], ⟨areaIndex (2,3,7), true, (104819/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [19, 25, 7, 238, 2, 258], ⟨areaIndex (2,5,7), true, (793/5000)⟩⟩, ⟨.polynomial 26, [270, 269, 12], ⟨areaIndex (0,4,5), true, (329877/1000000)⟩⟩, ⟨.polynomial 27, [269, 7, 242], ⟨areaIndex (0,5,1), true, (98189/250000)⟩⟩, ⟨.polynomial 44, [270, 26, 10], ⟨areaIndex (0,5,9), true, (374253/1000000)⟩⟩, ⟨.polynomial 45, [227, 3, 244], ⟨areaIndex (2,1,7), false, (58773/100000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,1,7), false, (58773/100000)⟩, ⟨areaIndex (0,5,9), true, (374253/1000000)⟩, ⟨areaIndex (0,5,1), true, (98189/250000)⟩, ⟨areaIndex (0,4,5), true, (329877/1000000)⟩, ⟨areaIndex (2,5,7), true, (793/5000)⟩, ⟨areaIndex (2,3,7), true, (104819/1000000)⟩, ⟨areaIndex (2,1,6), true, (115553/1000000)⟩, ⟨areaIndex (2,5,6), true, (793/5000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [227, 7, 259], ⟨areaIndex (5,6,9), false, (501389/1000000)⟩⟩, ⟨.polynomial 1, [228, 5, 13], ⟨areaIndex (2,7,9), false, (499921/1000000)⟩⟩, ⟨.polynomial 28, [8, 262, 33], ⟨areaIndex (2,1,7), true, (319703/1000000)⟩⟩, ⟨.polynomial 5, [7, 262, 266, 263, 1], ⟨areaIndex (2,5,6), true, (9913/62500)⟩⟩, ⟨.polynomial 29, [287, 258, 21, 41, 239], ⟨areaIndex (2,3,1), true, (31051/250000)⟩⟩, ⟨.polynomial 30, [22, 41, 280, 259, 240], ⟨areaIndex (3,1,8), true, (122949/1000000)⟩⟩, ⟨.polynomial 6, [1, 42, 273, 260, 230], ⟨areaIndex (2,3,5), true, (28357/250000)⟩⟩, ⟨.polynomial 32, [264, 1, 262, 261, 206], ⟨areaIndex (3,5,8), true, (55289/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,8), true, (55289/500000)⟩, ⟨areaIndex (2,3,5), true, (28357/250000)⟩, ⟨areaIndex (3,1,8), true, (122949/1000000)⟩, ⟨areaIndex (2,3,1), true, (31051/250000)⟩, ⟨areaIndex (2,5,6), true, (9913/62500)⟩, ⟨areaIndex (2,1,7), true, (319703/1000000)⟩, ⟨areaIndex (2,7,9), false, (499921/1000000)⟩, ⟨areaIndex (5,6,9), false, (501389/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 34, [12, 252, 271, 253, 236], ⟨areaIndex (5,7,9), true, (9447/100000)⟩⟩, ⟨.polynomial 35, [5, 0, 272, 252, 8], ⟨areaIndex (2,5,7), true, (15861/100000)⟩⟩, ⟨.polynomial 36, [27, 30, 12, 262, 236], ⟨areaIndex (0,1,6), true, (174293/1000000)⟩⟩, ⟨.polynomial 10, [6, 31, 276, 263, 237], ⟨areaIndex (2,1,6), true, (3617/31250)⟩⟩, ⟨.polynomial 37, [0, 284, 272, 14, 9, 285, 250], ⟨areaIndex (1,6,7), true, (111627/1000000)⟩⟩, ⟨.polynomial 38, [273, 14, 34, 286, 272, 285, 251], ⟨areaIndex (6,7,9), true, (20339/200000)⟩⟩, ⟨.polynomial 39, [31, 274, 266, 41, 3, 19, 14], ⟨areaIndex (0,3,6), true, (143651/1000000)⟩⟩, ⟨.polynomial 46, [275, 32, 285, 10, 42, 267, 28], ⟨areaIndex (0,2,6), true, (135299/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,2,6), true, (135299/1000000)⟩, ⟨areaIndex (0,3,6), true, (143651/1000000)⟩, ⟨areaIndex (6,7,9), true, (20339/200000)⟩, ⟨areaIndex (1,6,7), true, (111627/1000000)⟩, ⟨areaIndex (2,1,6), true, (3617/31250)⟩, ⟨areaIndex (0,1,6), true, (174293/1000000)⟩, ⟨areaIndex (2,5,7), true, (15861/100000)⟩, ⟨areaIndex (5,7,9), true, (9447/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [43, 260, 37, 18, 34, 261, 244], ⟨areaIndex (0,7,9), true, (188041/1000000)⟩⟩, ⟨.polynomial 47, [1, 287, 277], ⟨areaIndex (0,2,7), true, (321299/1000000)⟩⟩, ⟨.polynomial 41, [3, 291, 26], ⟨areaIndex (0,3,5), true, (225617/500000)⟩⟩, ⟨.polynomial 48, [247, 9, 264], ⟨areaIndex (2,1,7), false, (14693/25000)⟩⟩, ⟨.polynomial 18, [16, 247, 279], ⟨areaIndex (5,6,9), false, (501381/1000000)⟩⟩, ⟨.polynomial 19, [11, 248, 12], ⟨areaIndex (2,7,9), false, (499909/1000000)⟩⟩, ⟨.polynomial 42, [10, 282, 9], ⟨areaIndex (2,1,7), true, (320371/1000000)⟩⟩, ⟨.polynomial 43, [283, 282, 9], ⟨areaIndex (2,7,9), true, (57539/200000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,7,9), true, (57539/200000)⟩, ⟨areaIndex (2,1,7), true, (320371/1000000)⟩, ⟨areaIndex (2,7,9), false, (499909/1000000)⟩, ⟨areaIndex (5,6,9), false, (501381/1000000)⟩, ⟨areaIndex (2,1,7), false, (14693/25000)⟩, ⟨areaIndex (0,3,5), true, (225617/500000)⟩, ⟨areaIndex (0,2,7), true, (321299/1000000)⟩, ⟨areaIndex (0,7,9), true, (188041/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [269, 267, 11], ⟨areaIndex (5,1,6), true, (297627/1000000)⟩⟩, ⟨.polynomial 52, [268, 16, 11], ⟨areaIndex (5,6,9), true, (57833/200000)⟩⟩, ⟨.polynomial 21, [8, 4], ⟨areaIndex (0,2,9), true, (164289/1000000)⟩⟩, ⟨.polynomial 22, [29], ⟨areaIndex (0,3,1), true, (98189/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [224, 288, 298, 12, 31, 294, 278], ⟨areaIndex (4,5,6), true, (35971/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [261, 277, 18, 303, 312, 298, 24], ⟨areaIndex (2,3,6), true, (96853/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [261, 275, 40, 302, 11, 284], ⟨areaIndex (3,5,7), true, (5043/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [262, 276, 41, 303, 3, 257], ⟨areaIndex (3,1,7), false, (114827/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,1,7), false, (114827/200000)⟩, ⟨areaIndex (3,5,7), true, (5043/31250)⟩, ⟨areaIndex (2,3,6), true, (96853/1000000)⟩, ⟨areaIndex (4,5,6), true, (35971/250000)⟩, ⟨areaIndex (0,3,1), true, (98189/250000)⟩, ⟨areaIndex (0,2,9), true, (164289/1000000)⟩, ⟨areaIndex (5,6,9), true, (57833/200000)⟩, ⟨areaIndex (5,1,6), true, (297627/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [260, 277, 9, 22, 295, 276], ⟨areaIndex (5,7,9), true, (94471/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [260, 7, 292, 29, 261, 277], ⟨areaIndex (5,1,6), false, (269641/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [261, 1, 10, 24, 315, 36, 305], ⟨areaIndex (0,1,7), true, (25941/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [262, 2, 11, 25, 262], ⟨areaIndex (2,7,9), false, (124977/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [16, 23, 296, 24, 29, 290, 5], ⟨areaIndex (3,5,6), true, (214739/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [1, 23, 296, 297, 27, 300], ⟨areaIndex (2,5,6), true, (79307/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [264, 13, 290, 1, 33, 303], ⟨areaIndex (2,1,6), true, (115811/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 26, 282, 284, 32, 34, 9], ⟨areaIndex (2,3,7), true, (21/200)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,3,7), true, (21/200)⟩, ⟨areaIndex (2,1,6), true, (115811/1000000)⟩, ⟨areaIndex (2,5,6), true, (79307/500000)⟩, ⟨areaIndex (3,5,6), true, (214739/1000000)⟩, ⟨areaIndex (2,7,9), false, (124977/250000)⟩, ⟨areaIndex (0,1,7), true, (25941/125000)⟩, ⟨areaIndex (5,1,6), false, (269641/500000)⟩, ⟨areaIndex (5,7,9), true, (94471/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [19, 26, 7, 283, 2, 303], ⟨areaIndex (2,5,7), true, (79307/500000)⟩⟩, ⟨.polynomial 26, [315, 314, 12], ⟨areaIndex (0,4,5), true, (82471/250000)⟩⟩, ⟨.polynomial 27, [314, 7, 287], ⟨areaIndex (0,5,1), true, (49191/125000)⟩⟩, ⟨.polynomial 44, [315, 26, 10], ⟨areaIndex (0,5,9), true, (46939/125000)⟩⟩, ⟨.polynomial 45, [272, 3, 289], ⟨areaIndex (2,1,7), false, (146929/250000)⟩⟩, ⟨.polynomial 0, [272, 7, 304], ⟨areaIndex (5,6,9), false, (4011/8000)⟩⟩, ⟨.polynomial 1, [273, 5, 13], ⟨areaIndex (2,7,9), false, (7811/15625)⟩⟩, ⟨.polynomial 28, [8, 307, 34], ⟨areaIndex (2,1,7), true, (160219/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,1,7), true, (160219/500000)⟩, ⟨areaIndex (2,7,9), false, (7811/15625)⟩, ⟨areaIndex (5,6,9), false, (4011/8000)⟩, ⟨areaIndex (2,1,7), false, (146929/250000)⟩, ⟨areaIndex (0,5,9), true, (46939/125000)⟩, ⟨areaIndex (0,5,1), true, (49191/125000)⟩, ⟨areaIndex (0,4,5), true, (82471/250000)⟩, ⟨areaIndex (2,5,7), true, (79307/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 5, [7, 307, 311, 308, 1], ⟨areaIndex (2,5,6), true, (19827/125000)⟩⟩, ⟨.polynomial 29, [332, 303, 21, 42, 284], ⟨areaIndex (2,3,1), true, (124463/1000000)⟩⟩, ⟨.polynomial 30, [22, 42, 325, 304, 285], ⟨areaIndex (3,1,8), true, (61593/500000)⟩⟩, ⟨.polynomial 6, [1, 43, 318, 305, 275], ⟨areaIndex (2,3,5), true, (22697/200000)⟩⟩, ⟨.polynomial 32, [309, 1, 307, 306, 251], ⟨areaIndex (3,5,8), true, (55309/500000)⟩⟩, ⟨.polynomial 35, [4, 20, 316, 296, 7], ⟨areaIndex (2,5,7), true, (158617/1000000)⟩⟩, ⟨.polynomial 36, [26, 29, 11, 306, 280], ⟨areaIndex (0,1,6), true, (175121/1000000)⟩⟩, ⟨.polynomial 10, [5, 30, 320, 307, 281], ⟨areaIndex (2,1,6), true, (115899/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,1,6), true, (115899/1000000)⟩, ⟨areaIndex (0,1,6), true, (175121/1000000)⟩, ⟨areaIndex (2,5,7), true, (158617/1000000)⟩, ⟨areaIndex (3,5,8), true, (55309/500000)⟩, ⟨areaIndex (2,3,5), true, (22697/200000)⟩, ⟨areaIndex (3,1,8), true, (61593/500000)⟩, ⟨areaIndex (2,3,1), true, (124463/1000000)⟩, ⟨areaIndex (2,5,6), true, (19827/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [0, 328, 316, 13, 8, 329, 294], ⟨areaIndex (1,6,7), true, (111851/1000000)⟩⟩, ⟨.polynomial 38, [317, 13, 33, 330, 316, 329, 295], ⟨areaIndex (6,7,9), true, (101923/1000000)⟩⟩, ⟨.polynomial 39, [30, 318, 310, 40, 3, 18, 13], ⟨areaIndex (0,3,6), true, (72139/500000)⟩⟩, ⟨.polynomial 46, [319, 31, 329, 9, 41, 311, 27], ⟨areaIndex (0,2,6), true, (5433/40000)⟩⟩, ⟨.polynomial 51, [42, 304, 36, 17, 33, 305, 288], ⟨areaIndex (0,7,9), true, (188693/1000000)⟩⟩, ⟨.polynomial 47, [1, 331, 321], ⟨areaIndex (0,2,7), true, (12873/40000)⟩⟩, ⟨.polynomial 41, [3, 335, 25], ⟨areaIndex (0,3,5), true, (452017/1000000)⟩⟩, ⟨.polynomial 48, [291, 9, 308], ⟨areaIndex (2,1,7), false, (587713/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,1,7), false, (587713/1000000)⟩, ⟨areaIndex (0,3,5), true, (452017/1000000)⟩, ⟨areaIndex (0,2,7), true, (12873/40000)⟩, ⟨areaIndex (0,7,9), true, (188693/1000000)⟩, ⟨areaIndex (0,2,6), true, (5433/40000)⟩, ⟨areaIndex (0,3,6), true, (72139/500000)⟩, ⟨areaIndex (6,7,9), true, (101923/1000000)⟩, ⟨areaIndex (1,6,7), true, (111851/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [15, 291, 323], ⟨areaIndex (5,6,9), false, (501373/1000000)⟩⟩, ⟨.polynomial 19, [11, 292, 32], ⟨areaIndex (2,7,9), false, (499901/1000000)⟩⟩, ⟨.polynomial 42, [10, 326, 9], ⟨areaIndex (2,1,7), true, (1283/4000)⟩⟩, ⟨.polynomial 43, [327, 326, 9], ⟨areaIndex (2,7,9), true, (287923/1000000)⟩⟩, ⟨.polynomial 20, [313, 311, 11], ⟨areaIndex (5,1,6), true, (297851/1000000)⟩⟩, ⟨.polynomial 52, [312, 36, 11], ⟨areaIndex (5,6,9), true, (144697/500000)⟩⟩, ⟨.polynomial 21, [8, 4], ⟨areaIndex (0,2,9), true, (164561/1000000)⟩⟩, ⟨.polynomial 22, [28], ⟨areaIndex (0,3,1), true, (49191/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,1), true, (49191/125000)⟩, ⟨areaIndex (0,2,9), true, (164561/1000000)⟩, ⟨areaIndex (5,6,9), true, (144697/500000)⟩, ⟨areaIndex (5,1,6), true, (297851/1000000)⟩, ⟨areaIndex (2,7,9), true, (287923/1000000)⟩, ⟨areaIndex (2,1,7), true, (1283/4000)⟩, ⟨areaIndex (2,7,9), false, (499901/1000000)⟩, ⟨areaIndex (5,6,9), false, (501373/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [268, 332, 342, 12, 30, 338, 322], ⟨areaIndex (4,5,6), true, (28777/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [305, 321, 18, 347, 356, 342, 23], ⟨areaIndex (2,3,6), true, (19377/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [305, 319, 39, 346, 11, 328], ⟨areaIndex (3,5,7), true, (80743/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [306, 320, 40, 347, 3, 301], ⟨areaIndex (3,1,7), false, (287013/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [304, 321, 9, 22, 339, 320], ⟨areaIndex (5,7,9), true, (11809/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [304, 7, 336, 28, 305, 321], ⟨areaIndex (5,1,6), false, (67409/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [305, 1, 10, 24, 359, 35, 349], ⟨areaIndex (0,1,7), true, (103957/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [306, 2, 11, 25, 306], ⟨areaIndex (2,7,9), false, (4999/10000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,7,9), false, (4999/10000)⟩, ⟨areaIndex (0,1,7), true, (103957/500000)⟩, ⟨areaIndex (5,1,6), false, (67409/125000)⟩, ⟨areaIndex (5,7,9), true, (11809/125000)⟩, ⟨areaIndex (3,1,7), false, (287013/500000)⟩, ⟨areaIndex (3,5,7), true, (80743/500000)⟩, ⟨areaIndex (2,3,6), true, (19377/200000)⟩, ⟨areaIndex (4,5,6), true, (28777/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [16, 23, 340, 24, 28, 334, 5], ⟨areaIndex (3,5,6), true, (214811/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [1, 23, 340, 341, 27, 344], ⟨areaIndex (2,5,6), true, (79309/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [308, 13, 334, 1, 32, 347], ⟨areaIndex (2,1,6), true, (115931/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 26, 326, 328, 31, 33, 9], ⟨areaIndex (2,3,7), true, (105083/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [19, 26, 7, 327, 2, 347], ⟨areaIndex (2,5,7), true, (79309/500000)⟩⟩, ⟨.polynomial 26, [359, 358, 12], ⟨areaIndex (0,4,5), true, (65977/200000)⟩⟩, ⟨.polynomial 27, [358, 7, 331], ⟨areaIndex (0,5,1), true, (196957/500000)⟩⟩, ⟨.polynomial 44, [359, 26, 10], ⟨areaIndex (0,5,9), true, (75233/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,5,9), true, (75233/200000)⟩, ⟨areaIndex (0,5,1), true, (196957/500000)⟩, ⟨areaIndex (0,4,5), true, (65977/200000)⟩, ⟨areaIndex (2,5,7), true, (79309/500000)⟩, ⟨areaIndex (2,3,7), true, (105083/1000000)⟩, ⟨areaIndex (2,1,6), true, (115931/1000000)⟩, ⟨areaIndex (2,5,6), true, (79309/500000)⟩, ⟨areaIndex (3,5,6), true, (214811/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [316, 3, 333], ⟨areaIndex (2,1,7), false, (9183/15625)⟩⟩, ⟨.polynomial 0, [316, 7, 348], ⟨areaIndex (5,6,9), false, (501371/1000000)⟩⟩, ⟨.polynomial 1, [317, 5, 13], ⟨areaIndex (2,7,9), false, (499899/1000000)⟩⟩, ⟨.polynomial 28, [8, 351, 34], ⟨areaIndex (2,1,7), true, (160391/500000)⟩⟩, ⟨.polynomial 29, [375, 346, 20, 40, 327], ⟨areaIndex (2,3,1), true, (124589/1000000)⟩⟩, ⟨.polynomial 30, [21, 40, 368, 347, 328], ⟨areaIndex (3,1,8), true, (123301/1000000)⟩⟩, ⟨.polynomial 6, [1, 41, 361, 348, 318], ⟨areaIndex (2,3,5), true, (14189/125000)⟩⟩, ⟨.polynomial 32, [352, 1, 350, 349, 294], ⟨areaIndex (3,5,8), true, (55319/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,5,8), true, (55319/500000)⟩, ⟨areaIndex (2,3,5), true, (14189/125000)⟩, ⟨areaIndex (3,1,8), true, (123301/1000000)⟩, ⟨areaIndex (2,3,1), true, (124589/1000000)⟩, ⟨areaIndex (2,1,7), true, (160391/500000)⟩, ⟨areaIndex (2,7,9), false, (499899/1000000)⟩, ⟨areaIndex (5,6,9), false, (501371/1000000)⟩, ⟨areaIndex (2,1,7), false, (9183/15625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 36, [24, 27, 9, 348, 322], ⟨areaIndex (0,1,6), true, (7021/40000)⟩⟩, ⟨.polynomial 10, [4, 28, 362, 349, 323], ⟨areaIndex (2,1,6), true, (57987/500000)⟩⟩, ⟨.polynomial 37, [0, 370, 358, 11, 6, 371, 336], ⟨areaIndex (1,6,7), true, (111959/1000000)⟩⟩, ⟨.polynomial 38, [359, 11, 31, 372, 358, 371, 337], ⟨areaIndex (6,7,9), true, (51021/500000)⟩⟩, ⟨.polynomial 39, [28, 360, 352, 38, 3, 16, 11], ⟨areaIndex (0,3,6), true, (144581/1000000)⟩⟩, ⟨.polynomial 46, [361, 29, 371, 8, 39, 353, 25], ⟨areaIndex (0,2,6), true, (136081/1000000)⟩⟩, ⟨.polynomial 51, [40, 346, 34, 15, 31, 347, 330], ⟨areaIndex (0,7,9), true, (9451/50000)⟩⟩, ⟨.polynomial 47, [1, 373, 363], ⟨areaIndex (0,2,7), true, (322081/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,2,7), true, (322081/1000000)⟩, ⟨areaIndex (0,7,9), true, (9451/50000)⟩, ⟨areaIndex (0,2,6), true, (136081/1000000)⟩, ⟨areaIndex (0,3,6), true, (144581/1000000)⟩, ⟨areaIndex (6,7,9), true, (51021/500000)⟩, ⟨areaIndex (1,6,7), true, (111959/1000000)⟩, ⟨areaIndex (2,1,6), true, (57987/500000)⟩, ⟨areaIndex (0,1,6), true, (7021/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [3, 377, 23], ⟨areaIndex (0,3,5), true, (56549/125000)⟩⟩, ⟨.polynomial 53, [377, 2, 28], ⟨areaIndex (0,5,9), true, (94123/250000)⟩⟩, ⟨.polynomial 43, [366, 365, 6], ⟨areaIndex (2,7,9), true, (144021/500000)⟩⟩, ⟨.polynomial 20, [352, 350, 8], ⟨areaIndex (5,1,6), true, (297959/1000000)⟩⟩, ⟨.polynomial 52, [351, 31, 8], ⟨areaIndex (5,6,9), true, (144757/500000)⟩⟩, ⟨.polynomial 21, [5, 18], ⟨areaIndex (0,2,9), true, (41173/250000)⟩⟩, ⟨.polynomial 22, [23], ⟨areaIndex (0,3,1), true, (196957/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [343, 359, 14, 385, 394, 380, 18], ⟨areaIndex (2,3,6), true, (96901/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,3,6), true, (96901/1000000)⟩, ⟨areaIndex (0,3,1), true, (196957/500000)⟩, ⟨areaIndex (0,2,9), true, (41173/250000)⟩, ⟨areaIndex (5,6,9), true, (144757/500000)⟩, ⟨areaIndex (5,1,6), true, (297959/1000000)⟩, ⟨areaIndex (2,7,9), true, (144021/500000)⟩, ⟨areaIndex (0,5,9), true, (94123/250000)⟩, ⟨areaIndex (0,3,5), true, (56549/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [343, 357, 33, 384, 7, 366], ⟨areaIndex (3,5,7), true, (161539/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [344, 358, 34, 385, 2, 339], ⟨areaIndex (3,1,7), false, (143493/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [341, 5, 373, 32, 342, 358], ⟨areaIndex (5,1,6), false, (53927/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [342, 38, 8, 30, 396, 28, 386], ⟨areaIndex (0,1,7), true, (208109/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [27, 17, 376, 18, 21, 370, 3], ⟨areaIndex (3,5,6), true, (107423/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [343, 9, 369, 0, 24, 382], ⟨areaIndex (2,1,6), true, (115989/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [3, 19, 361, 363, 23, 25, 6], ⟨areaIndex (2,3,7), true, (26281/250000)⟩⟩, ⟨.polynomial 27, [391, 3, 364], ⟨areaIndex (0,5,1), true, (394109/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,5,1), true, (394109/1000000)⟩, ⟨areaIndex (2,3,7), true, (26281/250000)⟩, ⟨areaIndex (2,1,6), true, (115989/1000000)⟩, ⟨areaIndex (3,5,6), true, (107423/500000)⟩, ⟨areaIndex (0,1,7), true, (208109/1000000)⟩, ⟨areaIndex (5,1,6), false, (53927/100000)⟩, ⟨areaIndex (3,1,7), false, (143493/250000)⟩, ⟨areaIndex (3,5,7), true, (161539/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 28, [2, 380, 21], ⟨areaIndex (2,1,7), true, (80237/250000)⟩⟩, ⟨.polynomial 29, [404, 375, 10, 26, 356], ⟨areaIndex (2,3,1), true, (124651/1000000)⟩⟩, ⟨.polynomial 30, [11, 26, 397, 376, 357], ⟨areaIndex (3,1,8), true, (123359/1000000)⟩⟩, ⟨.polynomial 6, [1, 27, 390, 377, 347], ⟨areaIndex (2,3,5), true, (56763/500000)⟩⟩, ⟨.polynomial 32, [381, 1, 379, 378, 323], ⟨areaIndex (3,5,8), true, (13831/125000)⟩⟩, ⟨.polynomial 36, [14, 17, 5, 377, 351], ⟨areaIndex (0,1,6), true, (7029/40000)⟩⟩, ⟨.polynomial 54, [15, 370, 397, 380, 357], ⟨areaIndex (3,1,9), true, (153299/1000000)⟩⟩, ⟨.polynomial 10, [5, 19, 392, 379, 353], ⟨areaIndex (2,1,6), true, (11601/100000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,1,6), true, (11601/100000)⟩, ⟨areaIndex (3,1,9), true, (153299/1000000)⟩, ⟨areaIndex (0,1,6), true, (7029/40000)⟩, ⟨areaIndex (3,5,8), true, (13831/125000)⟩, ⟨areaIndex (2,3,5), true, (56763/500000)⟩, ⟨areaIndex (3,1,8), true, (123359/1000000)⟩, ⟨areaIndex (2,3,1), true, (124651/1000000)⟩, ⟨areaIndex (2,1,7), true, (80237/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [0, 400, 388, 8, 7, 401, 366], ⟨areaIndex (1,6,7), true, (112013/1000000)⟩⟩, ⟨.polynomial 38, [389, 23, 22, 402, 388, 401, 367], ⟨areaIndex (6,7,9), true, (51051/500000)⟩⟩, ⟨.polynomial 39, [19, 390, 382, 26, 4, 11, 41], ⟨areaIndex (0,3,6), true, (144731/1000000)⟩⟩, ⟨.polynomial 46, [391, 20, 401, 9, 27, 383, 17], ⟨areaIndex (0,2,6), true, (8513/62500)⟩⟩, ⟨.polynomial 51, [28, 376, 25, 12, 22, 377, 360], ⟨areaIndex (0,7,9), true, (94593/500000)⟩⟩, ⟨.polynomial 14, [9, 4, 387, 393, 11, 376, 361], ⟨areaIndex (3,6,7), true, (105859/1000000)⟩⟩, ⟨.polynomial 47, [2, 404, 394], ⟨areaIndex (0,2,7), true, (10069/31250)⟩⟩, ⟨.polynomial 41, [4, 408, 18], ⟨areaIndex (0,3,5), true, (452577/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,5), true, (452577/1000000)⟩, ⟨areaIndex (0,2,7), true, (10069/31250)⟩, ⟨areaIndex (3,6,7), true, (105859/1000000)⟩, ⟨areaIndex (0,7,9), true, (94593/500000)⟩, ⟨areaIndex (0,2,6), true, (8513/62500)⟩, ⟨areaIndex (0,3,6), true, (144731/1000000)⟩, ⟨areaIndex (6,7,9), true, (51051/500000)⟩, ⟨areaIndex (1,6,7), true, (112013/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [408, 3, 59], ⟨areaIndex (0,5,9), true, (188329/500000)⟩⟩, ⟨.polynomial 43, [397, 396, 7], ⟨areaIndex (2,7,9), true, (144051/500000)⟩⟩, ⟨.polynomial 20, [383, 381, 9], ⟨areaIndex (5,1,6), true, (298013/1000000)⟩⟩, ⟨.polynomial 52, [382, 62, 9], ⟨areaIndex (5,6,9), true, (144787/500000)⟩⟩, ⟨.polynomial 21, [5, 49], ⟨areaIndex (0,2,9), true, (164757/1000000)⟩⟩, ⟨.polynomial 22, [21], ⟨areaIndex (0,3,1), true, (394109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [337, 8, 412, 11, 413, 15, 382], ⟨areaIndex (1,6,9), true, (100761/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [375, 391, 17, 417, 426, 412, 21], ⟨areaIndex (2,3,6), true, (96909/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,6), true, (96909/1000000)⟩, ⟨areaIndex (1,6,9), true, (100761/1000000)⟩, ⟨areaIndex (0,3,1), true, (394109/1000000)⟩, ⟨areaIndex (0,2,9), true, (164757/1000000)⟩, ⟨areaIndex (5,6,9), true, (144787/500000)⟩, ⟨areaIndex (5,1,6), true, (298013/1000000)⟩, ⟨areaIndex (2,7,9), true, (144051/500000)⟩, ⟨areaIndex (0,5,9), true, (188329/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [375, 389, 28, 416, 8, 398], ⟨areaIndex (3,5,7), true, (32313/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [376, 390, 29, 417, 3, 371], ⟨areaIndex (3,1,7), false, (71743/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [373, 69, 8, 61, 427, 26, 417], ⟨areaIndex (0,1,7), true, (208207/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [58, 18, 407, 19, 23, 401, 2], ⟨areaIndex (3,5,6), true, (214863/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [374, 9, 400, 0, 26, 413], ⟨areaIndex (2,1,6), true, (58009/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [34, 20, 392, 394, 25, 27, 5], ⟨areaIndex (2,3,7), true, (13143/125000)⟩⟩, ⟨.polynomial 27, [422, 3, 395], ⟨areaIndex (0,5,1), true, (394207/1000000)⟩⟩, ⟨.polynomial 28, [2, 411, 22], ⟨areaIndex (2,1,7), true, (321031/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,1,7), true, (321031/1000000)⟩, ⟨areaIndex (0,5,1), true, (394207/1000000)⟩, ⟨areaIndex (2,3,7), true, (13143/125000)⟩, ⟨areaIndex (2,1,6), true, (58009/500000)⟩, ⟨areaIndex (3,5,6), true, (214863/1000000)⟩, ⟨areaIndex (0,1,7), true, (208207/1000000)⟩, ⟨areaIndex (3,1,7), false, (71743/125000)⟩, ⟨areaIndex (3,5,7), true, (32313/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 29, [435, 406, 10, 28, 387], ⟨areaIndex (2,3,1), true, (62341/500000)⟩⟩, ⟨.polynomial 6, [0, 28, 420, 407, 377], ⟨areaIndex (2,3,5), true, (113533/1000000)⟩⟩, ⟨.polynomial 36, [12, 15, 3, 406, 380], ⟨areaIndex (0,1,6), true, (87913/500000)⟩⟩, ⟨.polynomial 54, [13, 399, 426, 409, 386], ⟨areaIndex (3,1,9), true, (76663/500000)⟩⟩, ⟨.polynomial 10, [3, 17, 421, 408, 382], ⟨areaIndex (2,1,6), true, (116029/1000000)⟩⟩, ⟨.polynomial 55, [413, 401, 1, 408, 383], ⟨areaIndex (4,1,9), true, (46919/500000)⟩⟩, ⟨.polynomial 37, [1, 430, 418, 7, 6, 431, 396], ⟨areaIndex (1,6,7), true, (2801/25000)⟩⟩, ⟨.polynomial 38, [419, 22, 21, 432, 418, 431, 397], ⟨areaIndex (6,7,9), true, (25533/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (6,7,9), true, (25533/250000)⟩, ⟨areaIndex (1,6,7), true, (2801/25000)⟩, ⟨areaIndex (4,1,9), true, (46919/500000)⟩, ⟨areaIndex (2,1,6), true, (116029/1000000)⟩, ⟨areaIndex (3,1,9), true, (76663/500000)⟩, ⟨areaIndex (0,1,6), true, (87913/500000)⟩, ⟨areaIndex (2,3,5), true, (113533/1000000)⟩, ⟨areaIndex (2,3,1), true, (62341/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [408, 423, 17, 426, 2, 78, 388], ⟨areaIndex (4,6,9), true, (113919/1000000)⟩⟩, ⟨.polynomial 39, [19, 421, 413, 26, 6, 11, 72], ⟨areaIndex (0,3,6), true, (72403/500000)⟩⟩, ⟨.polynomial 46, [422, 20, 432, 9, 27, 414, 16], ⟨areaIndex (0,2,6), true, (8517/62500)⟩⟩, ⟨.polynomial 57, [436, 7, 23, 21, 26, 415, 389], ⟨areaIndex (0,6,9), true, (93219/500000)⟩⟩, ⟨.polynomial 51, [29, 408, 26, 13, 23, 409, 392], ⟨areaIndex (0,7,9), true, (189269/1000000)⟩⟩, ⟨.polynomial 47, [2, 435, 425], ⟨areaIndex (0,2,7), true, (10071/31250)⟩⟩, ⟨.polynomial 41, [4, 439, 18], ⟨areaIndex (0,3,5), true, (452669/1000000)⟩⟩, ⟨.polynomial 58, [441, 3, 6], ⟨areaIndex (0,4,9), true, (393357/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,9), true, (393357/1000000)⟩, ⟨areaIndex (0,3,5), true, (452669/1000000)⟩, ⟨areaIndex (0,2,7), true, (10071/31250)⟩, ⟨areaIndex (0,7,9), true, (189269/1000000)⟩, ⟨areaIndex (0,6,9), true, (93219/500000)⟩, ⟨areaIndex (0,2,6), true, (8517/62500)⟩, ⟨areaIndex (0,3,6), true, (72403/500000)⟩, ⟨areaIndex (4,6,9), true, (113919/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [440, 3, 91], ⟨areaIndex (0,5,9), true, (376741/1000000)⟩⟩, ⟨.polynomial 43, [429, 428, 9], ⟨areaIndex (2,7,9), true, (72033/250000)⟩⟩, ⟨.polynomial 20, [415, 413, 11], ⟨areaIndex (5,1,6), true, (7451/25000)⟩⟩, ⟨.polynomial 52, [414, 81, 11], ⟨areaIndex (5,7,9), false, (306239/1000000)⟩⟩, ⟨.polynomial 52, [415, 95, 12], ⟨areaIndex (5,6,9), true, (72401/250000)⟩⟩, ⟨.polynomial 21, [7, 82], ⟨areaIndex (0,2,9), true, (16479/100000)⟩⟩, ⟨.polynomial 22, [23], ⟨areaIndex (0,3,1), true, (394207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [407, 423, 20, 449, 458, 444, 22], ⟨areaIndex (2,3,6), true, (6057/62500)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,6), true, (6057/62500)⟩, ⟨areaIndex (0,3,1), true, (394207/1000000)⟩, ⟨areaIndex (0,2,9), true, (16479/100000)⟩, ⟨areaIndex (5,6,9), true, (72401/250000)⟩, ⟨areaIndex (5,7,9), false, (306239/1000000)⟩, ⟨areaIndex (5,1,6), true, (7451/25000)⟩, ⟨areaIndex (2,7,9), true, (72033/250000)⟩, ⟨areaIndex (0,5,9), true, (376741/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [407, 421, 29, 448, 9, 430], ⟨areaIndex (3,5,7), true, (80789/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [404, 100, 7, 92, 458, 26, 448], ⟨areaIndex (0,1,7), true, (208257/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,5, true⟩, [405, 101, 8, 93, 407, 403], ⟨areaIndex (3,5,7), false, (464857/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [90, 20, 439, 22, 448, 435, 370], ⟨areaIndex (3,4,6), true, (16339/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [91, 21, 440, 23, 26, 434, 3], ⟨areaIndex (3,5,6), true, (214871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [407, 10, 433, 0, 6, 30], ⟨areaIndex (0,1,6), true, (175871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [408, 11, 434, 1, 408], ⟨areaIndex (3,5,6), false, (97091/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [68, 24, 426, 428, 29, 30, 7], ⟨areaIndex (2,3,7), true, (52577/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,7), true, (52577/500000)⟩, ⟨areaIndex (3,5,6), false, (97091/200000)⟩, ⟨areaIndex (0,1,6), true, (175871/1000000)⟩, ⟨areaIndex (3,5,6), true, (214871/1000000)⟩, ⟨areaIndex (3,4,6), true, (16339/100000)⟩, ⟨areaIndex (3,5,7), false, (464857/1000000)⟩, ⟨areaIndex (0,1,7), true, (208257/1000000)⟩, ⟨areaIndex (3,5,7), true, (80789/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 5,1, true⟩, [94, 24, 107, 427, 69, 428], ⟨areaIndex (5,1,7), false, (156069/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (5,1,7), false, (156069/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-394207/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-393357/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-376741/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-6057/62500),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-72401/250000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-175871/1000000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-16339/100000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-52577/500000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12]), ((306239/1000000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-208257/1000000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((156069/500000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-79309/500000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-79309/500000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-72033/250000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,8,5,1) [6, 7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (-1,[4, 11]), (1,[2, 11]), (1,[10]), ((-93/125),[])]
namespace CoordinateRelation25
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (34656769/25000000)
end CoordinateRelation25
def factor25 : Polynomial := [((-1439709/1562500),[2]), ((1439709/1562500),[1]), ((34656769/25000000),[2, 9]), ((-34656769/25000000),[1, 9])]
namespace CoordinateRelation26
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (140209281/100000000)
end CoordinateRelation26
def factor26 : Polynomial := [((220/251),[2, 11]), ((13192529531/25100000000),[0, 2]), ((-13192529531/25100000000),[0, 10]), ((-140209281/100000000),[4, 11]), ((140209281/100000000),[10]), ((-140209281/100000000),[2])]
namespace CoordinateRelation27
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (323761/250000)
end CoordinateRelation27
def factor27 : Polynomial := [((220/251),[2, 11]), ((-26264011/62750000),[5, 10]), ((26264011/62750000),[2, 5]), ((-323761/250000),[4, 11]), ((323761/250000),[10]), ((-323761/250000),[2])]
def factor28 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-16479/100000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor32 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-10071/31250),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-11809/125000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93219/500000),[])]
def factor38 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((97091/200000),[])]
def factor39 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor41 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-7451/25000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (394207/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((394207/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (393357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((393357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (376741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((376741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (6057/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((6057/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (72401/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((72401/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (175871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((175871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (16339/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((16339/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (52577/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((52577/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), false, (306239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,7,9)) ≤ (((306239/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (208257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((208257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), false, (156069/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((156069/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,9), true, (72033/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((72033/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,5,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (1419/2500) (3049/10000) (34656769/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (1419/2500) (10071/31250) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (10071/31250)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (464857/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((464857/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (5743/10000) (140209281/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (5743/10000) (65977/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,0), true, (65977/200000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,3,5), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (2641/5000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,1), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,9), true, (16479/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((16479/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (10071/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((10071/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (11809/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((11809/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,9), true, (93219/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93219/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), false, (97091/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((97091/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (7451/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((7451/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((135827/1000000),(41231/125000)), ((44739/200000),(235403/500000)), ((206543/250000),(846229/1000000)), ((64543/100000),(736901/1000000)), ((206543/250000),(846229/1000000)), ((64543/100000),(414181/500000)), ((335499/1000000),(461739/1000000)), ((9951/25000),(583187/1000000)), ((108581/250000),(592823/1000000)), ((73843/100000),(423403/500000)), ((30517/31250),1), ((135827/1000000),(115509/500000)), ((33043/250000),(157363/1000000)), ((233451/250000),1)]

def box0 : Box := [((31/251),(21337/50000)), ((31/251),(31657/55000)), ((523523/1000000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((28663/50000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(446667/1000000)), ((676839/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(21337/50000)⟩, ⟨0,2,true,(523523/1000000)⟩, ⟨0,5,true,(28663/50000)⟩, ⟨1,13,true,(554027/1000000)⟩, ⟨2,4,true,(553333/1000000)⟩, ⟨2,12,false,(446667/1000000)⟩, ⟨2,13,true,(676839/1000000)⟩, ⟨3,4,true,(163501/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(21337/50000)), ((31/251),(31657/55000)), ((523523/1000000),(220/251)), ((23343/55000),(753981/1000000)), ((163501/200000),(220/251)), ((28663/50000),(220/251)), ((58391/250000),(220/251)), ((128703/1000000),(307697/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((696767/1000000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((803969/1000000),1)]
def cutGroup1 : List Cut := [⟨3,12,false,(36499/200000)⟩, ⟨3,13,true,(803969/1000000)⟩, ⟨4,10,true,(696767/1000000)⟩, ⟨5,3,false,(106933/125000)⟩, ⟨6,3,false,(753981/1000000)⟩, ⟨7,7,true,(128703/1000000)⟩, ⟨8,7,false,(307697/500000)⟩, ⟨9,6,true,(58391/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(21337/50000)), ((31/251),(31657/55000)), ((523523/1000000),(220/251)), ((23343/55000),(753981/1000000)), ((163501/200000),(220/251)), ((28663/50000),(220/251)), ((58391/250000),(18817/31250)), ((128703/1000000),(307697/500000)), ((138287/500000),(85089/125000)), ((167907/500000),(220/251)), ((696767/1000000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((803969/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(829427/1000000)⟩, ⟨11,9,true,(2182/15625)⟩, ⟨12,9,true,(607/2000)⟩, ⟨13,8,true,(138287/500000)⟩, ⟨14,9,true,(167907/500000)⟩, ⟨15,8,false,(152617/200000)⟩, ⟨16,6,false,(18817/31250)⟩, ⟨17,8,false,(85089/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(21337/50000)), ((31/251),(506619/1000000)), ((163501/200000),(220/251)), ((23343/55000),(753981/1000000)), ((163501/200000),(220/251)), ((28663/50000),(220/251)), ((58391/250000),(18817/31250)), ((71697/250000),(307697/500000)), ((411637/1000000),(161721/250000)), ((66467/100000),(220/251)), ((699581/1000000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((803969/1000000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(564941/1000000)⟩, ⟨19,7,true,(71697/250000)⟩, ⟨20,8,false,(161721/250000)⟩, ⟨21,8,true,(411637/1000000)⟩, ⟨22,2,true,(163501/200000)⟩, ⟨23,1,false,(506619/1000000)⟩, ⟨24,10,true,(699581/1000000)⟩, ⟨25,9,true,(66467/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(91723/250000)), ((15161/100000),(506619/1000000)), ((163501/200000),(220/251)), ((23343/55000),(753981/1000000)), ((163501/200000),(220/251)), ((158277/250000),(220/251)), ((58391/250000),(18817/31250)), ((71697/250000),(307697/500000)), ((411637/1000000),(161721/250000)), ((66467/100000),(220/251)), ((857557/1000000),1), ((16037/125000),(562743/1000000)), ((31/251),(36499/200000)), ((803969/1000000),1)]
def cutGroup4 : List Cut := [⟨26,10,true,(857191/1000000)⟩, ⟨26,11,false,(567931/1000000)⟩, ⟨27,10,true,(857557/1000000)⟩, ⟨27,11,false,(562743/1000000)⟩, ⟨28,1,true,(15161/100000)⟩, ⟨29,0,false,(91723/250000)⟩, ⟨29,5,true,(158277/250000)⟩, ⟨30,11,true,(16037/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(91723/250000)), ((15161/100000),(506619/1000000)), ((163501/200000),(851363/1000000)), ((637899/1000000),(740621/1000000)), ((163501/200000),(430011/500000)), ((158277/250000),(87373/100000)), ((58391/250000),(18817/31250)), ((71697/250000),(307697/500000)), ((411637/1000000),(161721/250000)), ((66467/100000),(220/251)), ((971903/1000000),1), ((16037/125000),(122189/500000)), ((31/251),(36499/200000)), ((420259/500000),1)]
def cutGroup5 : List Cut := [⟨3,13,true,(420259/500000)⟩, ⟨4,2,false,(851363/1000000)⟩, ⟨4,3,true,(637899/1000000)⟩, ⟨4,10,true,(971903/1000000)⟩, ⟨4,11,false,(122189/500000)⟩, ⟨5,3,false,(740621/1000000)⟩, ⟨31,4,false,(430011/500000)⟩, ⟨32,5,false,(87373/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(91723/250000)), ((16667/100000),(506619/1000000)), ((163501/200000),(851363/1000000)), ((637899/1000000),(740621/1000000)), ((163501/200000),(430011/500000)), ((158277/250000),(87373/100000)), ((58929/250000),(497453/1000000)), ((71697/250000),(75849/125000)), ((411637/1000000),(161721/250000)), ((9101/12500),(86057/100000)), ((971903/1000000),1), ((16037/125000),(122189/500000)), ((31/251),(36499/200000)), ((420259/500000),1)]
def cutGroup6 : List Cut := [⟨8,7,false,(75849/125000)⟩, ⟨9,6,true,(29303/125000)⟩, ⟨33,1,true,(16667/100000)⟩, ⟨34,9,false,(217933/250000)⟩, ⟨35,9,false,(86057/100000)⟩, ⟨36,6,false,(497453/1000000)⟩, ⟨37,6,true,(58929/250000)⟩, ⟨18,9,true,(9101/12500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31/251),(91723/250000)), ((16667/100000),(497719/1000000)), ((163501/200000),(851363/1000000)), ((637899/1000000),(740621/1000000)), ((163501/200000),(851363/1000000)), ((637899/1000000),(839451/1000000)), ((6641/20000),(497453/1000000)), ((84439/250000),(75849/125000)), ((52207/125000),(154277/250000)), ((9101/12500),(86057/100000)), ((971903/1000000),1), ((16037/125000),(122189/500000)), ((31/251),(36499/200000)), ((420259/500000),1)]
def cutGroup7 : List Cut := [⟨19,7,true,(84439/250000)⟩, ⟨38,6,true,(6641/20000)⟩, ⟨20,8,false,(154277/250000)⟩, ⟨21,8,true,(52207/125000)⟩, ⟨39,5,true,(637899/1000000)⟩, ⟨22,4,false,(851363/1000000)⟩, ⟨23,1,false,(497719/1000000)⟩, ⟨40,5,false,(839451/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((135827/1000000),(41231/125000)), ((16667/100000),(235403/500000)), ((163501/200000),(851363/1000000)), ((637899/1000000),(740621/1000000)), ((206543/250000),(851363/1000000)), ((64543/100000),(839451/1000000)), ((6641/20000),(497453/1000000)), ((84439/250000),(75849/125000)), ((52207/125000),(154277/250000)), ((9101/12500),(86057/100000)), ((971903/1000000),1), ((135827/1000000),(122189/500000)), ((33043/250000),(157363/1000000)), ((420259/500000),1)]
def cutGroup8 : List Cut := [⟨41,0,true,(135827/1000000)⟩, ⟨29,0,false,(41231/125000)⟩, ⟨29,5,true,(64543/100000)⟩, ⟨29,12,true,(33043/250000)⟩, ⟨30,1,false,(235403/500000)⟩, ⟨30,11,true,(135827/1000000)⟩, ⟨3,4,true,(206543/250000)⟩, ⟨3,12,false,(157363/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((135827/1000000),(41231/125000)), ((16667/100000),(235403/500000)), ((163501/200000),(846229/1000000)), ((64543/100000),(736901/1000000)), ((206543/250000),(851363/1000000)), ((64543/100000),(839451/1000000)), ((6641/20000),(497453/1000000)), ((84439/250000),(14933/25000)), ((52207/125000),(154277/250000)), ((9101/12500),(86057/100000)), ((30517/31250),1), ((135827/1000000),(115509/500000)), ((33043/250000),(157363/1000000)), ((233451/250000),1)]
def cutGroup9 : List Cut := [⟨3,13,true,(233451/250000)⟩, ⟨4,2,false,(846229/1000000)⟩, ⟨4,3,true,(64543/100000)⟩, ⟨4,10,true,(30517/31250)⟩, ⟨4,11,false,(115509/500000)⟩, ⟨5,3,false,(73787/100000)⟩, ⟨6,3,false,(736901/1000000)⟩, ⟨8,7,false,(14933/25000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((135827/1000000),(41231/125000)), ((44739/200000),(235403/500000)), ((163501/200000),(846229/1000000)), ((64543/100000),(736901/1000000)), ((206543/250000),(851363/1000000)), ((64543/100000),(839451/1000000)), ((6641/20000),(461739/1000000)), ((9951/25000),(583187/1000000)), ((52207/125000),(610361/1000000)), ((73843/100000),(423403/500000)), ((30517/31250),1), ((135827/1000000),(115509/500000)), ((33043/250000),(157363/1000000)), ((233451/250000),1)]
def cutGroup10 : List Cut := [⟨42,7,true,(73289/200000)⟩, ⟨43,7,false,(583187/1000000)⟩, ⟨33,1,true,(44739/200000)⟩, ⟨35,9,false,(423403/500000)⟩, ⟨36,6,false,(461739/1000000)⟩, ⟨15,8,false,(610361/1000000)⟩, ⟨18,9,true,(73843/100000)⟩, ⟨19,7,true,(9951/25000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨38,6,true,(335499/1000000)⟩, ⟨20,8,false,(592823/1000000)⟩, ⟨21,8,true,(108581/250000)⟩, ⟨22,2,true,(206543/250000)⟩, ⟨22,4,false,(846229/1000000)⟩, ⟨40,5,false,(414181/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hs hstate51

namespace FinalStage

def facts : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-20875249397/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-60102488857/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-167271619381/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    apply Bracket.fact_intro (0,5,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 5 7 false
            [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((3732656937/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-49874927309/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-55240317691/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-33396395139/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-300858276103/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-37658221553/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3764117179/12500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-202535496929/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-172631994017/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-19497371449/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-364433/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-233349/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((16105696217/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-4838716019/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (3,7,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-41533746481/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,6,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((5734047113/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (4,7,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-171459710821/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,6,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-101238634443/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (5,7,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-1324287777/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,7,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-6612858313/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb23 := (Bracket.fact (6,8,9) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((1857634097/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb24 := (Bracket.fact (7,8,9) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (35457/100000)⟩, ⟨areaIndex (4,5,9), false, (131681107803/500000000000)⟩, ⟨areaIndex (3,5,8), false, (43457/250000)⟩, ⟨areaIndex (3,5,1), false, (846229/1000000)⟩, ⟨areaIndex (3,4,5), false, (43457/250000)⟩, ⟨areaIndex (2,7,9), false, (223315112769/500000000000)⟩, ⟨areaIndex (2,5,9), false, (714057/1000000)⟩, ⟨areaIndex (2,4,9), false, (843748390223/1000000000000)⟩, ⟨areaIndex (2,4,6), false, (81665384977/200000000000)⟩, ⟨areaIndex (2,3,5), false, (311267/500000)⟩, ⟨areaIndex (0,6,9), false, (364365160211/1000000000000)⟩, ⟨areaIndex (0,4,9), false, (199204438071/250000000000)⟩, ⟨areaIndex (0,4,5), false, (110788317571/250000000000)⟩, ⟨areaIndex (0,3,9), false, (376331198909/500000000000)⟩, ⟨areaIndex (0,3,8), false, (6204935531/25000000000)⟩, ⟨areaIndex (0,3,5), false, (846229/1000000)⟩, ⟨areaIndex (0,2,9), false, (428231977639/1000000000000)⟩, ⟨areaIndex (0,2,7), false, (109732102263/250000000000)⟩, ⟨areaIndex (0,2,5), false, (74329815713/125000000000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (175962979091/1000000000000)⟩, ⟨areaIndex (4,5,6), true, (165252686333/1000000000000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (668809/1000000)⟩, ⟨areaIndex (3,5,8), true, (26063/200000)⟩, ⟨areaIndex (3,5,7), true, (233349/1000000)⟩, ⟨areaIndex (3,5,6), true, (364433/1000000)⟩, ⟨areaIndex (3,5,1), true, (206543/250000)⟩, ⟨areaIndex (3,4,9), true, (36762922329/62500000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,5), true, (153771/1000000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (348234494733/500000000000)⟩, ⟨areaIndex (2,4,1), true, (64543/100000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (11468193869/50000000000)⟩, ⟨areaIndex (2,3,5), true, (177683/500000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (347/500)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (206543/250000)⟩, ⟨areaIndex (0,3,4), true, (139211682429/250000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (35457/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((35457/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (131681107803/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((131681107803/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (43457/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((43457/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (846229/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((846229/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (43457/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((43457/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (223315112769/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((223315112769/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (714057/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((714057/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (843748390223/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((843748390223/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (81665384977/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((81665384977/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (311267/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((311267/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (364365160211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((364365160211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (199204438071/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((199204438071/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (110788317571/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((110788317571/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (376331198909/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((376331198909/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (6204935531/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((6204935531/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (846229/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((846229/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (428231977639/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((428231977639/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (109732102263/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((109732102263/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (74329815713/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((74329815713/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,9) true (175962979091/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 5 9 false
              [(-1,[4, 13]), (1,[3, 4]), (1,[13]), (1,[12]), (-1,[]), (-1,[3, 12])] ((-175962979091/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (165252686333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-165252686333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (668809/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-668809/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,8) false (26063/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 8 true
              [(1,[4, 11]), (-1,[2, 11]), (-1,[10]), (1,[2])] ((-26063/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,7) true (233349/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-233349/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,6) true (364433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-364433/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (206543/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-206543/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (36762922329/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-36762922329/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (153771/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-153771/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (348234494733/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-348234494733/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (64543/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-64543/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (11468193869/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-11468193869/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (177683/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-177683/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (206543/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-206543/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (139211682429/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-139211682429/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 9 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 6 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C34

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 47, 38], ⟨areaIndex (0,2,6), false, (252929/1000000)⟩⟩, ⟨.polynomial 1, [52, 50, 26], ⟨areaIndex (0,4,5), true, (87813/250000)⟩⟩, ⟨.polynomial 2, [5, 29, 23], ⟨areaIndex (3,5,6), false, (474229/1000000)⟩⟩, ⟨.polynomial 2, [6, 34, 30], ⟨areaIndex (5,1,6), false, (97199/250000)⟩⟩, ⟨.polynomial 3, [7, 34, 24], ⟨areaIndex (3,1,7), false, (12997/25000)⟩⟩, ⟨.polynomial 4, [5, 28, 27], ⟨areaIndex (1,7,9), false, (16857/100000)⟩⟩, ⟨.polynomial 5, [59, 55, 58, 57, 18], ⟨areaIndex (0,3,6), true, (290239/1000000)⟩⟩, ⟨.polynomial 6, [47, 44, 46, 45, 12], ⟨areaIndex (2,5,6), true, (163873/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,6), true, (163873/1000000)⟩, ⟨areaIndex (0,3,6), true, (290239/1000000)⟩, ⟨areaIndex (1,7,9), false, (16857/100000)⟩, ⟨areaIndex (3,1,7), false, (12997/25000)⟩, ⟨areaIndex (5,1,6), false, (97199/250000)⟩, ⟨areaIndex (3,5,6), false, (474229/1000000)⟩, ⟨areaIndex (0,4,5), true, (87813/250000)⟩, ⟨areaIndex (0,2,6), false, (252929/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 39, 1, 54, 23], ⟨areaIndex (2,3,6), true, (80967/500000)⟩⟩, ⟨.polynomial 8, [63, 38, 61, 53, 18], ⟨areaIndex (0,3,8), true, (142889/1000000)⟩⟩, ⟨.polynomial 8, [64, 39, 62, 54, 24], ⟨areaIndex (2,3,5), true, (358397/1000000)⟩⟩, ⟨.polynomial 9, [63, 45, 1, 46, 13], ⟨areaIndex (0,3,4), true, (568413/1000000)⟩⟩, ⟨.polynomial 10, [1, 46, 56, 47, 14], ⟨areaIndex (2,3,4), true, (54803/200000)⟩⟩, ⟨.polynomial 11, [10, 8, 43, 40, 45], ⟨areaIndex (3,6,7), false, (68037/250000)⟩⟩, ⟨.polynomial 12, [57, 36, 56, 37, 14], ⟨areaIndex (2,4,7), true, (175983/500000)⟩⟩, ⟨.polynomial 13, [56, 34, 7, 35, 11], ⟨areaIndex (2,5,7), true, (205203/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,7), true, (205203/1000000)⟩, ⟨areaIndex (2,4,7), true, (175983/500000)⟩, ⟨areaIndex (3,6,7), false, (68037/250000)⟩, ⟨areaIndex (2,3,4), true, (54803/200000)⟩, ⟨areaIndex (0,3,4), true, (568413/1000000)⟩, ⟨areaIndex (2,3,5), true, (358397/1000000)⟩, ⟨areaIndex (0,3,8), true, (142889/1000000)⟩, ⟨areaIndex (2,3,6), true, (80967/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [48, 35, 47, 36, 12], ⟨areaIndex (3,5,7), true, (35599/125000)⟩⟩, ⟨.polynomial 15, [10, 55, 64, 8, 3], ⟨areaIndex (0,2,6), true, (154519/1000000)⟩⟩, ⟨.polynomial 15, [11, 56, 65, 9, 17], ⟨areaIndex (3,6,7), true, (8313/50000)⟩⟩, ⟨.polynomial 16, [69, 58, 35, 20, 26], ⟨areaIndex (0,5,9), true, (437163/1000000)⟩⟩, ⟨.polynomial 17, [59, 42, 56, 44, 27], ⟨areaIndex (5,7,9), true, (134679/1000000)⟩⟩, ⟨.polynomial 18, [40, 9, 2, 19, 4, 72, 18], ⟨areaIndex (0,4,7), true, (58093/200000)⟩⟩, ⟨.polynomial 19, [60, 2, 58, 71, 59, 70, 40], ⟨areaIndex (6,7,9), true, (126551/1000000)⟩⟩, ⟨.polynomial 20, [1, 60, 45, 5, 73, 61, 31], ⟨areaIndex (0,7,9), true, (259413/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,7,9), true, (259413/1000000)⟩, ⟨areaIndex (6,7,9), true, (126551/1000000)⟩, ⟨areaIndex (0,4,7), true, (58093/200000)⟩, ⟨areaIndex (5,7,9), true, (134679/1000000)⟩, ⟨areaIndex (0,5,9), true, (437163/1000000)⟩, ⟨areaIndex (3,6,7), true, (8313/50000)⟩, ⟨areaIndex (0,2,6), true, (154519/1000000)⟩, ⟨areaIndex (3,5,7), true, (35599/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [34, 28, 35, 21, 75, 52, 76], ⟨areaIndex (4,6,9), false, (458757/1000000)⟩⟩, ⟨.polynomial 22, [63, 53, 2, 14, 62, 8, 22], ⟨areaIndex (2,7,9), true, (282649/1000000)⟩⟩, ⟨.polynomial 23, [49, 54, 48, 58, 20, 30, 26], ⟨areaIndex (3,5,7), true, (77369/250000)⟩⟩, ⟨.polynomial 24, [46, 72, 65, 59, 11, 54, 22], ⟨areaIndex (2,5,6), true, (22553/100000)⟩⟩, ⟨.polynomial 25, [26, 54, 77, 61, 79, 56, 41], ⟨areaIndex (4,5,6), true, (198719/1000000)⟩⟩, ⟨.polynomial 26, [1, 51, 48, 71, 67, 53, 4], ⟨areaIndex (2,5,7), true, (11129/50000)⟩⟩, ⟨.polynomial 27, [84, 1, 17, 79, 18, 2, 27], ⟨areaIndex (0,2,4), true, (90757/250000)⟩⟩, ⟨.polynomial 28, [85, 50, 20, 78, 83, 69, 49], ⟨areaIndex (3,6,7), true, (3122/15625)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,6,7), true, (3122/15625)⟩, ⟨areaIndex (0,2,4), true, (90757/250000)⟩, ⟨areaIndex (2,5,7), true, (11129/50000)⟩, ⟨areaIndex (4,5,6), true, (198719/1000000)⟩, ⟨areaIndex (2,5,6), true, (22553/100000)⟩, ⟨areaIndex (3,5,7), true, (77369/250000)⟩, ⟨areaIndex (2,7,9), true, (282649/1000000)⟩, ⟨areaIndex (4,6,9), false, (458757/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [20, 51, 67, 79, 30, 0, 47], ⟨areaIndex (4,6,7), true, (162303/1000000)⟩⟩, ⟨.polynomial 30, [84, 82, 4], ⟨areaIndex (0,4,5), true, (384719/1000000)⟩⟩, ⟨.polynomial 31, [85, 81, 1], ⟨areaIndex (0,4,7), true, (348303/1000000)⟩⟩, ⟨.polynomial 32, [0, 46, 57], ⟨areaIndex (0,7,9), false, (71103/200000)⟩⟩, ⟨.polynomial 33, [21, 10, 58], ⟨areaIndex (2,4,9), true, (145523/200000)⟩⟩, ⟨.polynomial 34, [75, 74, 14], ⟨areaIndex (2,7,9), true, (312551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [55, 76, 85, 20, 90, 27, 11], ⟨areaIndex (3,5,6), true, (214659/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [54, 0, 88, 32, 5, 74], ⟨areaIndex (4,5,6), true, (212079/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,6), true, (212079/1000000)⟩, ⟨areaIndex (3,5,6), true, (214659/500000)⟩, ⟨areaIndex (2,7,9), true, (312551/1000000)⟩, ⟨areaIndex (2,4,9), true, (145523/200000)⟩, ⟨areaIndex (0,7,9), false, (71103/200000)⟩, ⟨areaIndex (0,4,7), true, (348303/1000000)⟩, ⟨areaIndex (0,4,5), true, (384719/1000000)⟩, ⟨areaIndex (4,6,7), true, (162303/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 7,9, true⟩, [52, 0, 89, 91, 4, 62, 19], ⟨areaIndex (6,7,9), false, (79259/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,4, false⟩, [52, 63, 17, 6, 10, 4], ⟨areaIndex (2,4,7), true, (360423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 5,9, false⟩, [49, 64, 4, 0, 81, 66], ⟨areaIndex (5,7,9), true, (35419/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,7,9), true, (35419/250000)⟩, ⟨areaIndex (2,4,7), true, (360423/1000000)⟩, ⟨areaIndex (6,7,9), false, (79259/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨areaIndex (2,5,9), false, (714057/1000000)⟩, ⟨areaIndex (5,7,9), true, (35419/250000)⟩, ⟨areaIndex (2,7,9), true, (312551/1000000)⟩, ⟨areaIndex (2,5,7), true, (11129/50000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (6,7,9), false, (79259/500000)⟩]
def zeroTest : BaryTest := ⟨(2,5,9),7,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-17589651/11900950000) := by decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAEP hBPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate5 (⟨areaIndex (2,5,9), false, (714057/1000000)⟩) (by decide +kernel), hstate5 (⟨areaIndex (5,7,9), true, (35419/250000)⟩) (by decide +kernel), hstate5 (⟨areaIndex (2,7,9), true, (312551/1000000)⟩) (by decide +kernel), hstate5 (⟨areaIndex (2,5,7), true, (11129/50000)⟩) (by decide +kernel), hstate5 (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel), hstate5 (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel), hstate5 (⟨areaIndex (6,7,9), false, (79259/500000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₂₃] at hh

end FinalStage

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := phaseOne_box p hc hEHP hEHQ hAFP hAEP hBPS
  exact FinalStage.excluded p hc hbox hEHP hEHQ hAFP hAEP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmpp
