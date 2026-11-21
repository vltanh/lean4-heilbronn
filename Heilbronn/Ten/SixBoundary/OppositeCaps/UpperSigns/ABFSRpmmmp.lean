module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/FS route rpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmmp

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

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,4,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf2 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (1,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,0,3) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,0,4) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb6 := (Bracket.fact (6,9,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb7 := (Bracket.fact (6,9,4) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb8 := (Bracket.fact (3,6,5) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb9 := (Bracket.fact (6,2,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (3,7,5) false
    exact h
  let tb10 := (Bracket.fact (3,7,5) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb11 := (Bracket.fact (7,2,1) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,2,4) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,8,5) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb14 := (Bracket.fact (6,4,2) false) :: tb13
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
  have hf15 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb16 := (Bracket.fact (7,8,0) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb17 := (Bracket.fact (7,8,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 0) (W 2) := ⟨Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb19 := (Bracket.fact (5,0,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (5,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 4 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 7 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 54, 23], ⟨areaIndex (0,1,7), false, (47399/100000)⟩⟩, ⟨.polynomial 1, [10, 41, 24], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [11, 44, 25], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 2, [8, 36, 26], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 3, [68, 47, 66, 53, 19], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [48, 44, 47, 46, 2], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 5, [1, 38, 53, 40, 9], ⟨areaIndex (2,3,5), true, (21567/200000)⟩⟩, ⟨.polynomial 6, [44, 37, 42, 41, 13], ⟨areaIndex (3,5,8), true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,5,8), true, (2259/20000)⟩, ⟨areaIndex (2,3,5), true, (21567/200000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩, ⟨areaIndex (0,1,7), false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [44, 34, 43, 36, 15], ⟨areaIndex (4,1,8), true, (22731/200000)⟩⟩, ⟨.polynomial 8, [72, 32, 63, 52, 19], ⟨areaIndex (2,5,7), true, (68553/500000)⟩⟩, ⟨.polynomial 9, [69, 38, 65, 47, 15], ⟨areaIndex (0,4,5), true, (174411/1000000)⟩⟩, ⟨.polynomial 10, [70, 34, 65, 45, 21], ⟨areaIndex (3,5,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 11, [74, 40, 67, 57, 21], ⟨areaIndex (0,4,1), true, (85997/500000)⟩⟩, ⟨.polynomial 12, [8, 37, 56, 44, 18], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 13, [74, 37, 68, 54, 12], ⟨areaIndex (0,1,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 14, [49, 66, 37, 73, 7, 68, 18], ⟨areaIndex (0,5,6), true, (146367/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6), true, (146367/1000000)⟩, ⟨areaIndex (0,1,7), true, (111043/1000000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (0,4,1), true, (85997/500000)⟩, ⟨areaIndex (3,5,7), true, (157597/1000000)⟩, ⟨areaIndex (0,4,5), true, (174411/1000000)⟩, ⟨areaIndex (2,5,7), true, (68553/500000)⟩, ⟨areaIndex (4,1,8), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [53, 2, 44, 64, 52, 10, 21], ⟨areaIndex (2,4,6), true, (49491/500000)⟩⟩, ⟨.polynomial 16, [41, 67, 3, 54, 11, 53, 26], ⟨areaIndex (3,4,6), true, (20673/200000)⟩⟩, ⟨.polynomial 17, [39, 13, 57, 52, 8, 49, 14], ⟨areaIndex (2,5,6), true, (7889/62500)⟩⟩, ⟨.polynomial 18, [12, 36, 53, 58, 14, 40, 28], ⟨areaIndex (3,6,7), true, (50299/500000)⟩⟩, ⟨.polynomial 19, [63, 71, 75, 58, 82, 40, 35], ⟨areaIndex (1,6,8), true, (71839/500000)⟩⟩, ⟨.polynomial 20, [82, 77, 4], ⟨areaIndex (0,2,4), true, (142491/500000)⟩⟩, ⟨.polynomial 21, [83, 6, 3], ⟨areaIndex (0,2,5), true, (365591/1000000)⟩⟩, ⟨.polynomial 22, [81, 79, 5], ⟨areaIndex (0,3,4), true, (57873/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,4), true, (57873/200000)⟩, ⟨areaIndex (0,2,5), true, (365591/1000000)⟩, ⟨areaIndex (0,2,4), true, (142491/500000)⟩, ⟨areaIndex (1,6,8), true, (71839/500000)⟩, ⟨areaIndex (3,6,7), true, (50299/500000)⟩, ⟨areaIndex (2,5,6), true, (7889/62500)⟩, ⟨areaIndex (3,4,6), true, (20673/200000)⟩, ⟨areaIndex (2,4,6), true, (49491/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [78, 9, 47], ⟨areaIndex (0,5,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 24, [11, 64, 42], ⟨areaIndex (2,1,7), true, (293401/1000000)⟩⟩, ⟨.polynomial 25, [57, 6, 43], ⟨areaIndex (3,1,7), true, (143299/500000)⟩⟩, ⟨.polynomial 26, [58, 56, 6], ⟨areaIndex (3,1,8), true, (164839/500000)⟩⟩, ⟨.polynomial 27, [1, 31], ⟨areaIndex (1,7,8), true, (93291/1000000)⟩⟩, ⟨.polynomial 28, [4], ⟨areaIndex (0,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 29, [58], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.polynomial 30, [65], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,5), false, (153/500)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (297043/1000000)⟩, ⟨areaIndex (1,7,8), true, (93291/1000000)⟩, ⟨areaIndex (3,1,8), true, (164839/500000)⟩, ⟨areaIndex (3,1,7), true, (143299/500000)⟩, ⟨areaIndex (2,1,7), true, (293401/1000000)⟩, ⟨areaIndex (0,5,1), true, (297043/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [47, 13, 16, 93, 89, 79, 24], ⟨areaIndex (3,6,8), true, (64857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [44, 0, 84, 91, 20, 69, 24], ⟨areaIndex (4,1,6), true, (88507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [45, 1, 85, 92, 9, 68, 56], ⟨areaIndex (5,1,6), true, (8753/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [46, 2, 86, 93, 89, 23, 54], ⟨areaIndex (5,6,7), true, (103437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 3, 87, 94, 21, 9, 7], ⟨areaIndex (1,6,7), true, (5141/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [47, 60, 22, 91, 15, 83, 82], ⟨areaIndex (2,4,7), true, (26919/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [48, 61, 23, 92, 15, 81], ⟨areaIndex (2,5,7), true, (37327/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [49, 62, 24, 93, 101, 48], ⟨areaIndex (2,1,7), false, (589683/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,7), false, (589683/1000000)⟩, ⟨areaIndex (2,5,7), true, (37327/250000)⟩, ⟨areaIndex (2,4,7), true, (26919/125000)⟩, ⟨areaIndex (1,6,7), true, (5141/40000)⟩, ⟨areaIndex (5,6,7), true, (103437/1000000)⟩, ⟨areaIndex (5,1,6), true, (8753/25000)⟩, ⟨areaIndex (4,1,6), true, (88507/500000)⟩, ⟨areaIndex (3,6,8), true, (64857/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 63, 25, 94, 16, 77, 76], ⟨areaIndex (3,4,7), true, (189279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [51, 64, 26, 95, 11, 46], ⟨areaIndex (3,1,7), false, (293811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [52, 65, 27, 96, 99, 34, 14], ⟨areaIndex (3,7,8), true, (166887/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [52, 66, 17, 4, 87, 69, 34], ⟨areaIndex (4,7,8), true, (48337/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [4, 7, 83, 30, 58, 43], ⟨areaIndex (0,1,6), false, (390391/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 8, 84, 31, 88, 6], ⟨areaIndex (2,5,6), true, (68323/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [6, 9, 85, 32, 96, 82, 5], ⟨areaIndex (3,4,6), true, (40701/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [7, 10, 86, 33, 40, 81, 35], ⟨areaIndex (3,5,6), true, (209343/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,6), true, (209343/1000000)⟩, ⟨areaIndex (3,4,6), true, (40701/250000)⟩, ⟨areaIndex (2,5,6), true, (68323/500000)⟩, ⟨areaIndex (0,1,6), false, (390391/1000000)⟩, ⟨areaIndex (4,7,8), true, (48337/500000)⟩, ⟨areaIndex (3,7,8), true, (166887/1000000)⟩, ⟨areaIndex (3,1,7), false, (293811/500000)⟩, ⟨areaIndex (3,4,7), true, (189279/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [8, 11, 87, 34, 95, 20, 5], ⟨areaIndex (3,6,8), true, (17973/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [57, 28, 87, 35, 11, 74, 5], ⟨areaIndex (4,6,7), true, (57207/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 15, 81, 2, 109, 20], ⟨areaIndex (0,3,6), true, (57989/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [56, 16, 82, 3, 21, 26], ⟨areaIndex (0,1,6), true, (37543/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [57, 17, 83, 4, 47, 95], ⟨areaIndex (2,1,6), true, (116007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [58, 18, 84, 5, 88, 79, 44], ⟨areaIndex (4,6,8), true, (97933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [59, 19, 85, 6, 59], ⟨areaIndex (5,1,6), false, (71769/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [60, 20, 86, 7, 59, 55], ⟨areaIndex (5,6,9), false, (149191/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,9), false, (149191/250000)⟩, ⟨areaIndex (5,1,6), false, (71769/125000)⟩, ⟨areaIndex (4,6,8), true, (97933/1000000)⟩, ⟨areaIndex (2,1,6), true, (116007/1000000)⟩, ⟨areaIndex (0,1,6), true, (37543/250000)⟩, ⟨areaIndex (0,3,6), true, (57989/500000)⟩, ⟨areaIndex (4,6,7), true, (57207/500000)⟩, ⟨areaIndex (3,6,8), true, (17973/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [14, 19, 36, 87, 120, 118, 116], ⟨areaIndex (0,2,6), true, (122437/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [60, 36, 8, 88, 94, 85, 83], ⟨areaIndex (4,5,6), true, (138111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 81, 83, 85, 114, 42, 6], ⟨areaIndex (0,6,7), true, (5543/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 22, 23, 82, 52, 54, 107], ⟨areaIndex (2,3,7), true, (24669/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 76, 78, 24, 35, 8, 112], ⟨areaIndex (0,1,7), true, (133707/1000000)⟩⟩, ⟨.polynomial 31, [95, 64], ⟨areaIndex (5,1,8), true, (322933/1000000)⟩⟩, ⟨.polynomial 32, [5, 46, 16], ⟨areaIndex (0,2,5), true, (8109/20000)⟩⟩, ⟨.polynomial 33, [6, 4, 102], ⟨areaIndex (0,2,7), true, (326297/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,7), true, (326297/1000000)⟩, ⟨areaIndex (0,2,5), true, (8109/20000)⟩, ⟨areaIndex (5,1,8), true, (322933/1000000)⟩, ⟨areaIndex (0,1,7), true, (133707/1000000)⟩, ⟨areaIndex (2,3,7), true, (24669/250000)⟩, ⟨areaIndex (0,6,7), true, (5543/50000)⟩, ⟨areaIndex (4,5,6), true, (138111/1000000)⟩, ⟨areaIndex (0,2,6), true, (122437/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [13, 120, 17], ⟨areaIndex (0,3,4), true, (185891/500000)⟩⟩, ⟨.polynomial 35, [14, 49, 17], ⟨areaIndex (0,3,5), true, (58961/125000)⟩⟩, ⟨.polynomial 36, [15, 7, 46], ⟨areaIndex (0,3,7), true, (81859/250000)⟩⟩, ⟨.polynomial 37, [16, 118, 18], ⟨areaIndex (0,3,8), true, (176381/500000)⟩⟩, ⟨.polynomial 37, [79, 119, 19], ⟨areaIndex (0,3,6), false, (169399/500000)⟩⟩, ⟨.polynomial 0, [123, 8, 92], ⟨areaIndex (0,5,1), true, (319707/1000000)⟩⟩, ⟨.polynomial 38, [17, 109, 33], ⟨areaIndex (2,1,7), true, (84383/250000)⟩⟩, ⟨.polynomial 39, [24, 102, 37], ⟨areaIndex (3,4,1), true, (216409/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,1), true, (216409/500000)⟩, ⟨areaIndex (2,1,7), true, (84383/250000)⟩, ⟨areaIndex (0,5,1), true, (319707/1000000)⟩, ⟨areaIndex (0,3,6), false, (169399/500000)⟩, ⟨areaIndex (0,3,8), true, (176381/500000)⟩, ⟨areaIndex (0,3,7), true, (81859/250000)⟩, ⟨areaIndex (0,3,5), true, (58961/125000)⟩, ⟨areaIndex (0,3,4), true, (185891/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [103, 52, 35], ⟨areaIndex (3,1,7), true, (322123/1000000)⟩⟩, ⟨.polynomial 41, [104, 24, 52], ⟨areaIndex (3,1,8), true, (190231/500000)⟩⟩, ⟨.polynomial 42, [9, 4, 44, 63, 86], ⟨areaIndex (0,4,1), true, (194717/1000000)⟩⟩, ⟨.polynomial 4, [118, 114, 36, 22, 35], ⟨areaIndex (2,5,6), true, (5553/40000)⟩⟩, ⟨.polynomial 43, [140, 110, 46, 69, 88], ⟨areaIndex (2,3,1), true, (110181/1000000)⟩⟩, ⟨.polynomial 44, [11, 108, 47, 29, 82], ⟨areaIndex (0,3,6), true, (60497/500000)⟩⟩, ⟨.polynomial 5, [1, 70, 125, 112, 81], ⟨areaIndex (2,3,5), true, (4463/40000)⟩⟩, ⟨.polynomial 6, [116, 5, 114, 113, 48], ⟨areaIndex (3,5,8), true, (154689/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,5,8), true, (154689/1000000)⟩, ⟨areaIndex (2,3,5), true, (4463/40000)⟩, ⟨areaIndex (0,3,6), true, (60497/500000)⟩, ⟨areaIndex (2,3,1), true, (110181/1000000)⟩, ⟨areaIndex (2,5,6), true, (5553/40000)⟩, ⟨areaIndex (0,4,1), true, (194717/1000000)⟩, ⟨areaIndex (3,1,8), true, (190231/500000)⟩, ⟨areaIndex (3,1,7), true, (322123/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 45, [15, 108, 5, 117, 49], ⟨areaIndex (0,4,5), true, (8861/50000)⟩⟩, ⟨.polynomial 46, [16, 107, 0, 116, 49], ⟨areaIndex (0,4,8), true, (166853/1000000)⟩⟩, ⟨.polynomial 7, [10, 108, 117, 110, 50], ⟨areaIndex (4,1,8), true, (13521/62500)⟩⟩, ⟨.polynomial 47, [20, 111, 13, 129, 92], ⟨areaIndex (0,4,5), true, (7839/40000)⟩⟩, ⟨.polynomial 8, [21, 107, 138, 127, 94], ⟨areaIndex (2,5,7), true, (38731/250000)⟩⟩, ⟨.polynomial 10, [19, 108, 139, 119, 95], ⟨areaIndex (3,5,7), true, (82129/500000)⟩⟩, ⟨.polynomial 48, [7, 24, 129, 6, 91], ⟨areaIndex (2,5,8), true, (163589/1000000)⟩⟩, ⟨.polynomial 49, [121, 113, 7, 115, 88], ⟨areaIndex (3,4,5), true, (32079/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,4,5), true, (32079/250000)⟩, ⟨areaIndex (2,5,8), true, (163589/1000000)⟩, ⟨areaIndex (3,5,7), true, (82129/500000)⟩, ⟨areaIndex (2,5,7), true, (38731/250000)⟩, ⟨areaIndex (0,4,5), true, (7839/40000)⟩, ⟨areaIndex (4,1,8), true, (13521/62500)⟩, ⟨areaIndex (0,4,8), true, (166853/1000000)⟩, ⟨areaIndex (0,4,5), true, (8861/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 49, [122, 114, 8, 116, 56], ⟨areaIndex (5,1,8), true, (351961/1000000)⟩⟩, ⟨.polynomial 50, [59, 117, 19, 17, 94], ⟨areaIndex (0,4,1), true, (126213/500000)⟩⟩, ⟨.polynomial 51, [60, 55, 20, 121, 95], ⟨areaIndex (0,1,6), true, (152577/1000000)⟩⟩, ⟨.polynomial 52, [61, 114, 21, 18, 96], ⟨areaIndex (0,1,7), true, (74507/500000)⟩⟩, ⟨.polynomial 53, [62, 3, 22, 18, 97], ⟨areaIndex (0,1,8), true, (51611/200000)⟩⟩, ⟨.polynomial 12, [16, 58, 136, 124, 98], ⟨areaIndex (2,1,6), true, (7353/62500)⟩⟩, ⟨.polynomial 54, [128, 11, 20, 122, 63], ⟨areaIndex (5,1,8), true, (355459/1000000)⟩⟩, ⟨.polynomial 55, [23, 146, 12, 17, 130, 4, 98], ⟨areaIndex (0,4,6), true, (29209/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,6), true, (29209/250000)⟩, ⟨areaIndex (5,1,8), true, (355459/1000000)⟩, ⟨areaIndex (2,1,6), true, (7353/62500)⟩, ⟨areaIndex (0,1,8), true, (51611/200000)⟩, ⟨areaIndex (0,1,7), true, (74507/500000)⟩, ⟨areaIndex (0,1,6), true, (152577/1000000)⟩, ⟨areaIndex (0,4,1), true, (126213/500000)⟩, ⟨areaIndex (5,1,8), true, (351961/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [142, 4, 124, 32, 141, 150, 105], ⟨areaIndex (0,4,7), true, (36803/200000)⟩⟩, ⟨.polynomial 57, [14, 30, 23, 0, 132, 5, 66], ⟨areaIndex (0,7,8), true, (21457/100000)⟩⟩, ⟨.polynomial 58, [4, 0, 137, 5, 27, 149, 111], ⟨areaIndex (1,6,7), true, (14009/100000)⟩⟩, ⟨.polynomial 59, [11, 6, 127, 31, 133, 17, 68], ⟨areaIndex (0,5,8), true, (85759/250000)⟩⟩, ⟨.polynomial 60, [10, 24, 9, 146, 4, 143, 115], ⟨areaIndex (4,1,6), true, (50957/250000)⟩⟩, ⟨.polynomial 61, [10, 14, 152, 144, 8, 25, 116], ⟨areaIndex (1,6,8), true, (2838/15625)⟩⟩, ⟨.polynomial 62, [19, 23, 28, 148, 137, 145, 71], ⟨areaIndex (2,5,8), true, (207779/1000000)⟩⟩, ⟨.polynomial 63, [8, 151, 29, 27, 23, 9, 108], ⟨areaIndex (2,6,8), true, (118739/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,6,8), true, (118739/1000000)⟩, ⟨areaIndex (2,5,8), true, (207779/1000000)⟩, ⟨areaIndex (1,6,8), true, (2838/15625)⟩, ⟨areaIndex (4,1,6), true, (50957/250000)⟩, ⟨areaIndex (0,5,8), true, (85759/250000)⟩, ⟨areaIndex (1,6,7), true, (14009/100000)⟩, ⟨areaIndex (0,7,8), true, (21457/100000)⟩, ⟨areaIndex (0,4,7), true, (36803/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [74, 143, 135, 40, 13, 44, 64], ⟨areaIndex (0,3,6), true, (123839/1000000)⟩⟩, ⟨.polynomial 65, [70, 140, 3, 17, 10, 58, 74], ⟨areaIndex (5,6,8), true, (157749/1000000)⟩⟩, ⟨.polynomial 66, [52, 76, 157, 34, 24, 137, 109], ⟨areaIndex (0,4,6), true, (24597/200000)⟩⟩, ⟨.polynomial 67, [1, 77, 158, 141, 7, 138, 110], ⟨areaIndex (0,5,6), true, (51921/250000)⟩⟩, ⟨.polynomial 68, [58, 31, 147, 36, 70, 139, 66], ⟨areaIndex (2,4,6), true, (24807/200000)⟩⟩, ⟨.polynomial 17, [73, 32, 148, 143, 24, 140, 67], ⟨areaIndex (2,5,6), true, (153749/1000000)⟩⟩, ⟨.polynomial 69, [27, 62, 36, 52, 145, 75, 79], ⟨areaIndex (5,6,8), true, (180853/1000000)⟩⟩, ⟨.polynomial 70, [28, 25, 37, 138, 146, 134, 80], ⟨areaIndex (5,7,8), true, (27589/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,7,8), true, (27589/250000)⟩, ⟨areaIndex (5,6,8), true, (180853/1000000)⟩, ⟨areaIndex (2,5,6), true, (153749/1000000)⟩, ⟨areaIndex (2,4,6), true, (24807/200000)⟩, ⟨areaIndex (0,5,6), true, (51921/250000)⟩, ⟨areaIndex (0,4,6), true, (24597/200000)⟩, ⟨areaIndex (5,6,8), true, (157749/1000000)⟩, ⟨areaIndex (0,3,6), true, (123839/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [138, 39, 32, 137, 147, 135, 80], ⟨areaIndex (1,7,8), true, (86589/500000)⟩⟩, ⟨.polynomial 18, [34, 14, 147, 152, 36, 77, 122], ⟨areaIndex (3,6,7), true, (54549/500000)⟩⟩, ⟨.polynomial 72, [148, 165, 44, 65, 84, 3, 126], ⟨areaIndex (1,6,8), true, (187373/1000000)⟩⟩, ⟨.polynomial 21, [58, 7, 5], ⟨areaIndex (0,2,5), true, (48387/100000)⟩⟩, ⟨.polynomial 73, [59, 167, 12], ⟨areaIndex (0,2,8), true, (10443/31250)⟩⟩, ⟨.polynomial 22, [12, 10, 70], ⟨areaIndex (0,3,4), true, (102407/250000)⟩⟩, ⟨.polynomial 74, [13, 10, 70], ⟨areaIndex (0,3,5), true, (270433/500000)⟩⟩, ⟨.polynomial 75, [50, 74, 150], ⟨areaIndex (0,3,1), false, (636189/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,1), false, (636189/1000000)⟩, ⟨areaIndex (0,3,5), true, (270433/500000)⟩, ⟨areaIndex (0,3,4), true, (102407/250000)⟩, ⟨areaIndex (0,2,8), true, (10443/31250)⟩, ⟨areaIndex (0,2,5), true, (48387/100000)⟩, ⟨areaIndex (1,6,8), true, (187373/1000000)⟩, ⟨areaIndex (3,6,7), true, (54549/500000)⟩, ⟨areaIndex (1,7,8), true, (86589/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [15, 171, 71], ⟨areaIndex (0,3,8), true, (360623/1000000)⟩⟩, ⟨.polynomial 23, [175, 29, 144], ⟨areaIndex (0,5,1), true, (167507/500000)⟩⟩, ⟨.polynomial 24, [28, 161, 23], ⟨areaIndex (2,1,7), true, (175369/500000)⟩⟩, ⟨.polynomial 77, [29, 19, 8], ⟨areaIndex (2,1,8), true, (5297/12500)⟩⟩, ⟨.polynomial 78, [77, 155, 23], ⟨areaIndex (3,4,1), true, (28727/62500)⟩⟩, ⟨.polynomial 25, [156, 11, 26], ⟨areaIndex (3,1,7), true, (85547/250000)⟩⟩, ⟨.polynomial 26, [157, 77, 11], ⟨areaIndex (3,1,8), true, (424157/1000000)⟩⟩, ⟨.polynomial 79, [150, 15, 14], ⟨areaIndex (5,1,8), true, (188267/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,1,8), true, (188267/500000)⟩, ⟨areaIndex (3,1,8), true, (424157/1000000)⟩, ⟨areaIndex (3,1,7), true, (85547/250000)⟩, ⟨areaIndex (3,4,1), true, (28727/62500)⟩, ⟨areaIndex (2,1,8), true, (5297/12500)⟩, ⟨areaIndex (2,1,7), true, (175369/500000)⟩, ⟨areaIndex (0,5,1), true, (167507/500000)⟩, ⟨areaIndex (0,3,8), true, (360623/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [6], ⟨areaIndex (0,3,1), true, (167507/500000)⟩⟩, ⟨.polynomial 28, [9], ⟨areaIndex (0,5,1), false, (636189/1000000)⟩⟩, ⟨.polynomial 29, [5], ⟨areaIndex (4,5,1), false, (33773/62500)⟩⟩, ⟨.polynomial 30, [43], ⟨areaIndex (3,5,1), false, (217921/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [147, 22, 24, 75, 11, 179, 52], ⟨areaIndex (3,6,8), true, (163579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [146, 29, 184, 76, 41, 10, 20], ⟨areaIndex (1,6,7), true, (186747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [145, 1, 185, 29, 44, 9, 51], ⟨areaIndex (4,1,6), true, (265903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [146, 2, 186, 30, 13, 169, 7], ⟨areaIndex (5,1,6), true, (8039/20000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,1,6), true, (8039/20000)⟩, ⟨areaIndex (4,1,6), true, (265903/1000000)⟩, ⟨areaIndex (1,6,7), true, (186747/1000000)⟩, ⟨areaIndex (3,6,8), true, (163579/1000000)⟩, ⟨areaIndex (3,5,1), false, (217921/250000)⟩, ⟨areaIndex (4,5,1), false, (33773/62500)⟩, ⟨areaIndex (0,5,1), false, (636189/1000000)⟩, ⟨areaIndex (0,3,1), true, (167507/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [147, 3, 187, 31, 190, 50, 24], ⟨areaIndex (5,6,7), true, (108247/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,1, false⟩, [7, 160, 45, 191, 7], ⟨areaIndex (0,1,7), false, (450189/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [8, 161, 46, 192, 22, 181], ⟨areaIndex (2,5,7), true, (21523/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [9, 162, 47, 193, 22, 36, 15], ⟨areaIndex (2,7,8), true, (64457/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [10, 163, 48, 194, 22, 52, 15], ⟨areaIndex (3,4,7), true, (217871/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [11, 164, 49, 195, 22, 175], ⟨areaIndex (3,5,7), true, (45129/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [12, 165, 50, 196, 13, 10], ⟨areaIndex (3,1,7), false, (28393/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [13, 166, 51, 197, 22, 63, 16], ⟨areaIndex (3,7,8), true, (28023/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,7,8), true, (28023/125000)⟩, ⟨areaIndex (3,1,7), false, (28393/50000)⟩, ⟨areaIndex (3,5,7), true, (45129/250000)⟩, ⟨areaIndex (3,4,7), true, (217871/1000000)⟩, ⟨areaIndex (2,7,8), true, (64457/250000)⟩, ⟨areaIndex (2,5,7), true, (21523/125000)⟩, ⟨areaIndex (0,1,7), false, (450189/1000000)⟩, ⟨areaIndex (5,6,7), true, (108247/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [153, 167, 21, 5, 153], ⟨areaIndex (2,1,7), false, (287073/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, false⟩, [0, 11, 184, 51, 160, 23, 199], ⟨areaIndex (0,5,6), false, (14541/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [1, 12, 185, 52, 160, 8], ⟨areaIndex (0,1,6), false, (371809/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 13, 186, 53, 197, 22, 6], ⟨areaIndex (3,4,6), true, (88987/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [3, 14, 187, 54, 69, 182, 6], ⟨areaIndex (3,5,6), true, (110021/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [4, 15, 188, 55, 196, 22, 5], ⟨areaIndex (3,6,8), true, (173521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 14, 181, 1, 214, 34, 212], ⟨areaIndex (0,2,6), true, (134701/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [19, 15, 182, 2, 32, 22], ⟨areaIndex (0,3,6), true, (142273/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,3,6), true, (142273/1000000)⟩, ⟨areaIndex (0,2,6), true, (134701/1000000)⟩, ⟨areaIndex (3,6,8), true, (173521/1000000)⟩, ⟨areaIndex (3,5,6), true, (110021/500000)⟩, ⟨areaIndex (3,4,6), true, (88987/500000)⟩, ⟨areaIndex (0,1,6), false, (371809/1000000)⟩, ⟨areaIndex (0,5,6), false, (14541/40000)⟩, ⟨areaIndex (2,1,7), false, (287073/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [20, 16, 183, 3, 23, 30], ⟨areaIndex (0,1,6), true, (190223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [21, 17, 184, 4, 76, 196], ⟨areaIndex (2,1,6), true, (124849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [22, 18, 185, 5, 22], ⟨areaIndex (3,5,6), false, (188367/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [23, 19, 186, 6, 124, 183], ⟨areaIndex (4,1,6), false, (216153/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [24, 20, 187, 7, 191, 182, 73], ⟨areaIndex (4,6,8), true, (62067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [25, 180, 31, 15, 28, 35], ⟨areaIndex (0,1,7), true, (33451/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [161, 43, 8, 189, 70, 186, 184], ⟨areaIndex (4,5,6), true, (29873/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 182, 184, 186, 52, 51, 6], ⟨areaIndex (0,6,7), true, (74567/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,6,7), true, (74567/500000)⟩, ⟨areaIndex (4,5,6), true, (29873/200000)⟩, ⟨areaIndex (0,1,7), true, (33451/200000)⟩, ⟨areaIndex (4,6,8), true, (62067/500000)⟩, ⟨areaIndex (4,1,6), false, (216153/500000)⟩, ⟨areaIndex (3,5,6), false, (188367/500000)⟩, ⟨areaIndex (2,1,6), true, (124849/1000000)⟩, ⟨areaIndex (0,1,6), true, (190223/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [9, 52, 50], ⟨areaIndex (0,2,5), true, (248067/500000)⟩⟩, ⟨.polynomial 33, [10, 1, 200], ⟨areaIndex (0,2,7), true, (75367/200000)⟩⟩, ⟨.polynomial 34, [10, 55, 14], ⟨areaIndex (0,3,4), true, (13851/31250)⟩⟩, ⟨.polynomial 35, [11, 55, 14], ⟨areaIndex (0,3,5), true, (569999/1000000)⟩⟩, ⟨.polynomial 36, [12, 4, 50], ⟨areaIndex (0,3,7), true, (80101/200000)⟩⟩, ⟨.polynomial 37, [13, 216, 15], ⟨areaIndex (0,3,8), true, (204397/500000)⟩⟩, ⟨.polynomial 37, [177, 217, 16], ⟨areaIndex (0,3,6), false, (309061/1000000)⟩⟩, ⟨.polynomial 0, [221, 9, 190], ⟨areaIndex (0,5,1), true, (70651/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,5,1), true, (70651/200000)⟩, ⟨areaIndex (0,3,6), false, (309061/1000000)⟩, ⟨areaIndex (0,3,8), true, (204397/500000)⟩, ⟨areaIndex (0,3,7), true, (80101/200000)⟩, ⟨areaIndex (0,3,5), true, (569999/1000000)⟩, ⟨areaIndex (0,3,4), true, (13851/31250)⟩, ⟨areaIndex (0,2,7), true, (75367/200000)⟩, ⟨areaIndex (0,2,5), true, (248067/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 80, [59, 14, 33], ⟨areaIndex (2,4,1), true, (514787/1000000)⟩⟩, ⟨.polynomial 38, [15, 208, 35], ⟨areaIndex (2,1,7), true, (101149/250000)⟩⟩, ⟨.polynomial 39, [22, 201, 35], ⟨areaIndex (3,4,1), true, (536877/1000000)⟩⟩, ⟨.polynomial 81, [22, 202, 35], ⟨areaIndex (3,5,1), true, (44687/62500)⟩⟩, ⟨.polynomial 40, [203, 58, 38], ⟨areaIndex (3,1,7), true, (77769/200000)⟩⟩, ⟨.polynomial 41, [204, 23, 58], ⟨areaIndex (3,1,8), true, (226947/500000)⟩⟩, ⟨.polynomial 42, [11, 6, 45, 90, 186], ⟨areaIndex (0,4,1), true, (126771/500000)⟩⟩, ⟨.polynomial 82, [239, 35, 13, 222, 188], ⟨areaIndex (2,3,7), true, (51273/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,7), true, (51273/500000)⟩, ⟨areaIndex (0,4,1), true, (126771/500000)⟩, ⟨areaIndex (3,1,8), true, (226947/500000)⟩, ⟨areaIndex (3,1,7), true, (77769/200000)⟩, ⟨areaIndex (3,5,1), true, (44687/62500)⟩, ⟨areaIndex (3,4,1), true, (536877/1000000)⟩, ⟨areaIndex (2,1,7), true, (101149/250000)⟩, ⟨areaIndex (2,4,1), true, (514787/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 83, [240, 207, 47, 224, 9], ⟨areaIndex (2,3,1), true, (64397/500000)⟩⟩, ⟨.polynomial 44, [13, 208, 48, 28, 45], ⟨areaIndex (0,3,6), true, (145381/1000000)⟩⟩, ⟨.polynomial 5, [1, 98, 225, 6, 181], ⟨areaIndex (2,3,5), true, (62621/500000)⟩⟩, ⟨.polynomial 6, [91, 5, 214, 7, 148], ⟨areaIndex (3,5,8), true, (43251/250000)⟩⟩, ⟨.polynomial 45, [17, 208, 5, 92, 149], ⟨areaIndex (0,4,5), true, (54159/250000)⟩⟩, ⟨.polynomial 46, [18, 207, 0, 216, 149], ⟨areaIndex (0,4,8), true, (50137/250000)⟩⟩, ⟨.polynomial 7, [11, 208, 217, 210, 150], ⟨areaIndex (4,1,8), true, (123981/500000)⟩⟩, ⟨.polynomial 8, [22, 206, 237, 226, 53], ⟨areaIndex (2,5,7), true, (173977/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,7), true, (173977/1000000)⟩, ⟨areaIndex (4,1,8), true, (123981/500000)⟩, ⟨areaIndex (0,4,8), true, (50137/250000)⟩, ⟨areaIndex (0,4,5), true, (54159/250000)⟩, ⟨areaIndex (3,5,8), true, (43251/250000)⟩, ⟨areaIndex (2,3,5), true, (62621/500000)⟩, ⟨areaIndex (0,3,6), true, (145381/1000000)⟩, ⟨areaIndex (2,3,1), true, (64397/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 10, [20, 207, 238, 12, 54], ⟨areaIndex (3,5,7), true, (187843/1000000)⟩⟩, ⟨.polynomial 49, [13, 211, 5, 213, 186], ⟨areaIndex (3,4,5), true, (136731/1000000)⟩⟩, ⟨.polynomial 50, [57, 214, 18, 15, 54], ⟨areaIndex (0,4,1), true, (203/625)⟩⟩, ⟨.polynomial 51, [58, 51, 19, 218, 55], ⟨areaIndex (0,1,6), true, (19217/100000)⟩⟩, ⟨.polynomial 52, [59, 211, 20, 15, 56], ⟨areaIndex (0,1,7), true, (48331/250000)⟩⟩, ⟨.polynomial 53, [60, 61, 21, 15, 57], ⟨areaIndex (0,1,8), true, (20541/62500)⟩⟩, ⟨.polynomial 54, [18, 7, 16, 218, 159], ⟨areaIndex (5,1,8), true, (84307/200000)⟩⟩, ⟨.polynomial 84, [18, 8, 17, 216, 160], ⟨areaIndex (1,7,8), true, (7691/40000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,7,8), true, (7691/40000)⟩, ⟨areaIndex (5,1,8), true, (84307/200000)⟩, ⟨areaIndex (0,1,8), true, (20541/62500)⟩, ⟨areaIndex (0,1,7), true, (48331/250000)⟩, ⟨areaIndex (0,1,6), true, (19217/100000)⟩, ⟨areaIndex (0,4,1), true, (203/625)⟩, ⟨areaIndex (3,4,5), true, (136731/1000000)⟩, ⟨areaIndex (3,5,7), true, (187843/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 85, [240, 56, 82, 223, 37], ⟨areaIndex (2,1,6), true, (137179/1000000)⟩⟩, ⟨.polynomial 55, [22, 244, 10, 15, 228, 5, 196], ⟨areaIndex (0,4,6), true, (150507/1000000)⟩⟩, ⟨.polynomial 86, [21, 245, 2, 16, 50, 6, 197], ⟨areaIndex (0,6,7), true, (77679/500000)⟩⟩, ⟨.polynomial 56, [241, 6, 223, 33, 26, 249, 204], ⟨areaIndex (0,4,7), true, (21931/100000)⟩⟩, ⟨.polynomial 57, [13, 31, 22, 0, 231, 7, 165], ⟨areaIndex (0,7,8), true, (150369/500000)⟩⟩, ⟨.polynomial 87, [245, 0, 236, 31, 21, 248, 210], ⟨areaIndex (3,6,7), true, (32803/250000)⟩⟩, ⟨.polynomial 58, [5, 1, 237, 8, 28, 249, 211], ⟨areaIndex (1,6,7), true, (3803/20000)⟩⟩, ⟨.polynomial 59, [13, 9, 227, 33, 27, 17, 168], ⟨areaIndex (0,5,8), true, (419391/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,8), true, (419391/1000000)⟩, ⟨areaIndex (1,6,7), true, (3803/20000)⟩, ⟨areaIndex (3,6,7), true, (32803/250000)⟩, ⟨areaIndex (0,7,8), true, (150369/500000)⟩, ⟨areaIndex (0,4,7), true, (21931/100000)⟩, ⟨areaIndex (0,6,7), true, (77679/500000)⟩, ⟨areaIndex (0,4,6), true, (150507/1000000)⟩, ⟨areaIndex (2,1,6), true, (137179/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 60, [13, 90, 12, 246, 6, 243, 215], ⟨areaIndex (4,1,6), true, (537/2000)⟩⟩, ⟨.polynomial 61, [13, 98, 252, 244, 11, 91, 216], ⟨areaIndex (1,6,8), true, (224639/1000000)⟩⟩, ⟨.polynomial 88, [10, 250, 58, 9, 28, 241, 59], ⟨areaIndex (2,6,8), true, (159981/1000000)⟩⟩, ⟨.polynomial 64, [74, 242, 234, 41, 15, 27, 58], ⟨areaIndex (0,3,6), true, (149627/1000000)⟩⟩, ⟨.polynomial 65, [68, 239, 2, 18, 13, 56, 173], ⟨areaIndex (5,6,8), true, (397/2000)⟩⟩, ⟨.polynomial 89, [244, 76, 10, 28, 43, 236, 62], ⟨areaIndex (0,2,6), true, (151817/1000000)⟩⟩, ⟨.polynomial 66, [49, 77, 257, 35, 24, 237, 209], ⟨areaIndex (0,4,6), true, (79831/500000)⟩⟩, ⟨.polynomial 67, [2, 78, 258, 35, 7, 238, 210], ⟨areaIndex (0,5,6), true, (31159/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,5,6), true, (31159/125000)⟩, ⟨areaIndex (0,4,6), true, (79831/500000)⟩, ⟨areaIndex (0,2,6), true, (151817/1000000)⟩, ⟨areaIndex (5,6,8), true, (397/2000)⟩, ⟨areaIndex (0,3,6), true, (149627/1000000)⟩, ⟨areaIndex (2,6,8), true, (159981/1000000)⟩, ⟨areaIndex (1,6,8), true, (224639/1000000)⟩, ⟨areaIndex (4,1,6), true, (537/2000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 67, [3, 79, 259, 36, 8, 239, 62], ⟨areaIndex (3,1,8), true, (473139/1000000)⟩⟩, ⟨.polynomial 67, [63, 212, 260, 37, 9, 240, 80], ⟨areaIndex (5,6,8), false, (433817/1000000)⟩⟩, ⟨.polynomial 17, [73, 33, 249, 38, 26, 241, 67], ⟨areaIndex (2,5,6), true, (170139/1000000)⟩⟩, ⟨.polynomial 90, [47, 28, 31, 24, 45, 239, 180], ⟨areaIndex (0,5,8), true, (216077/500000)⟩⟩, ⟨.polynomial 69, [29, 63, 3, 53, 247, 76, 181], ⟨areaIndex (5,6,8), true, (225539/1000000)⟩⟩, ⟨.polynomial 70, [30, 28, 4, 240, 248, 236, 182], ⟨areaIndex (5,7,8), true, (68813/500000)⟩⟩, ⟨.polynomial 91, [28, 12, 240, 245, 249, 78, 58], ⟨areaIndex (3,5,8), true, (7101/40000)⟩⟩, ⟨.polynomial 71, [241, 42, 0, 240, 250, 238, 183], ⟨areaIndex (1,7,8), true, (50099/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,7,8), true, (50099/250000)⟩, ⟨areaIndex (3,5,8), true, (7101/40000)⟩, ⟨areaIndex (5,7,8), true, (68813/500000)⟩, ⟨areaIndex (5,6,8), true, (225539/1000000)⟩, ⟨areaIndex (0,5,8), true, (216077/500000)⟩, ⟨areaIndex (2,5,6), true, (170139/1000000)⟩, ⟨areaIndex (5,6,8), false, (433817/1000000)⟩, ⟨areaIndex (3,1,8), true, (473139/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [44, 267, 48, 66, 87, 3, 228], ⟨areaIndex (1,6,8), true, (58001/250000)⟩⟩, ⟨.polynomial 92, [186, 7, 31, 0, 245, 67, 45], ⟨areaIndex (4,6,8), false, (65077/200000)⟩⟩, ⟨.polynomial 21, [12, 10, 7], ⟨areaIndex (0,2,5), true, (142807/250000)⟩⟩, ⟨.polynomial 22, [15, 12, 71], ⟨areaIndex (0,3,4), true, (487263/1000000)⟩⟩, ⟨.polynomial 74, [16, 12, 71], ⟨areaIndex (0,3,5), true, (618941/1000000)⟩⟩, ⟨.polynomial 75, [54, 74, 252], ⟨areaIndex (0,3,1), false, (58787/100000)⟩⟩, ⟨.polynomial 76, [18, 273, 72], ⟨areaIndex (0,3,8), true, (104037/250000)⟩⟩, ⟨.polynomial 23, [277, 34, 246], ⟨areaIndex (0,5,1), true, (94831/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,1), true, (94831/250000)⟩, ⟨areaIndex (0,3,8), true, (104037/250000)⟩, ⟨areaIndex (0,3,1), false, (58787/100000)⟩, ⟨areaIndex (0,3,5), true, (618941/1000000)⟩, ⟨areaIndex (0,3,4), true, (487263/1000000)⟩, ⟨areaIndex (0,2,5), true, (142807/250000)⟩, ⟨areaIndex (4,6,8), false, (65077/200000)⟩, ⟨areaIndex (1,6,8), true, (58001/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 93, [13, 31, 88], ⟨areaIndex (2,5,1), true, (177317/250000)⟩⟩, ⟨.polynomial 24, [32, 264, 26], ⟨areaIndex (2,1,7), true, (420329/1000000)⟩⟩, ⟨.polynomial 78, [78, 257, 25], ⟨areaIndex (3,4,1), true, (269737/500000)⟩⟩, ⟨.polynomial 25, [258, 29, 28], ⟨areaIndex (3,1,7), true, (207181/500000)⟩⟩, ⟨.polynomial 26, [259, 78, 11], ⟨areaIndex (3,1,8), true, (19941/40000)⟩⟩, ⟨.polynomial 94, [73, 11, 12], ⟨areaIndex (4,1,8), false, (525687/1000000)⟩⟩, ⟨.polynomial 79, [253, 16, 14], ⟨areaIndex (5,1,8), true, (215511/500000)⟩⟩, ⟨.polynomial 28, [7], ⟨areaIndex (0,3,1), true, (94831/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,1), true, (94831/250000)⟩, ⟨areaIndex (5,1,8), true, (215511/500000)⟩, ⟨areaIndex (4,1,8), false, (525687/1000000)⟩, ⟨areaIndex (3,1,8), true, (19941/40000)⟩, ⟨areaIndex (3,1,7), true, (207181/500000)⟩, ⟨areaIndex (3,4,1), true, (269737/500000)⟩, ⟨areaIndex (2,1,7), true, (420329/1000000)⟩, ⟨areaIndex (2,5,1), true, (177317/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [10], ⟨areaIndex (0,5,1), false, (58787/100000)⟩⟩, ⟨.polynomial 30, [47], ⟨areaIndex (3,5,1), false, (863269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [249, 23, 26, 28, 11, 281, 19], ⟨areaIndex (3,6,8), true, (95639/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [248, 32, 286, 29, 46, 9, 19], ⟨areaIndex (1,6,7), true, (231867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [247, 1, 287, 32, 49, 9, 53], ⟨areaIndex (4,1,6), true, (160299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [248, 2, 288, 33, 13, 65, 6], ⟨areaIndex (5,1,6), true, (446999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [249, 3, 289, 34, 292, 53, 24], ⟨areaIndex (5,6,7), true, (4797/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [6, 262, 50, 293, 20, 14], ⟨areaIndex (2,5,7), true, (50643/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,5,7), true, (50643/250000)⟩, ⟨areaIndex (5,6,7), true, (4797/40000)⟩, ⟨areaIndex (5,1,6), true, (446999/1000000)⟩, ⟨areaIndex (4,1,6), true, (160299/500000)⟩, ⟨areaIndex (1,6,7), true, (231867/1000000)⟩, ⟨areaIndex (3,6,8), true, (95639/500000)⟩, ⟨areaIndex (3,5,1), false, (863269/1000000)⟩, ⟨areaIndex (0,5,1), false, (58787/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [7, 263, 51, 294, 20, 54, 13], ⟨areaIndex (3,4,7), true, (255897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [8, 264, 52, 295, 20, 69], ⟨areaIndex (3,5,7), true, (8441/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [9, 265, 53, 296, 10, 8], ⟨areaIndex (3,1,7), false, (265063/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [10, 266, 54, 297, 20, 28, 14], ⟨areaIndex (3,7,8), true, (33257/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [11, 267, 55, 298, 62, 270, 61], ⟨areaIndex (4,7,8), true, (2102/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [254, 268, 19, 5, 254], ⟨areaIndex (2,1,7), false, (271879/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, false⟩, [0, 10, 285, 53, 261, 22, 300], ⟨areaIndex (0,5,6), false, (309577/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [1, 11, 286, 54, 22, 7], ⟨areaIndex (2,5,6), true, (43103/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,6), true, (43103/250000)⟩, ⟨areaIndex (0,5,6), false, (309577/1000000)⟩, ⟨areaIndex (2,1,7), false, (271879/500000)⟩, ⟨areaIndex (4,7,8), true, (2102/15625)⟩, ⟨areaIndex (3,7,8), true, (33257/125000)⟩, ⟨areaIndex (3,1,7), false, (265063/500000)⟩, ⟨areaIndex (3,5,7), true, (8441/40000)⟩, ⟨areaIndex (3,4,7), true, (255897/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [2, 12, 287, 55, 2], ⟨areaIndex (2,1,6), false, (218891/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 13, 288, 56, 299, 22, 8], ⟨areaIndex (3,4,6), true, (26307/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [4, 14, 289, 57, 71, 78, 8], ⟨areaIndex (3,5,6), true, (247749/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [5, 15, 290, 58, 298, 22, 7], ⟨areaIndex (3,6,8), true, (3219/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [18, 14, 283, 1, 31, 20], ⟨areaIndex (0,3,6), true, (8777/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [19, 15, 284, 2, 76, 28], ⟨areaIndex (2,1,6), true, (71549/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 16, 285, 3, 20], ⟨areaIndex (5,1,6), false, (13063/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [21, 278, 27, 13, 23, 31], ⟨areaIndex (0,1,7), true, (27867/125000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,1,7), true, (27867/125000)⟩, ⟨areaIndex (5,1,6), false, (13063/25000)⟩, ⟨areaIndex (2,1,6), true, (71549/500000)⟩, ⟨areaIndex (0,3,6), true, (8777/50000)⟩, ⟨areaIndex (3,6,8), true, (3219/15625)⟩, ⟨areaIndex (3,5,6), true, (247749/1000000)⟩, ⟨areaIndex (3,4,6), true, (26307/125000)⟩, ⟨areaIndex (2,1,6), false, (218891/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 20, 58, 287, 225, 281], ⟨areaIndex (4,1,6), false, (79949/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [14, 21, 59, 288, 292, 74, 12], ⟨areaIndex (4,6,8), true, (1733/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [15, 22, 60, 289, 261, 42], ⟨areaIndex (1,6,8), false, (45377/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [262, 42, 7, 290, 73, 287, 285], ⟨areaIndex (4,5,6), true, (81619/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, false⟩, [5, 24, 21, 283, 269, 11], ⟨areaIndex (2,1,7), false, (107253/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [6, 25, 22, 284, 289, 1], ⟨areaIndex (4,5,7), true, (93087/1000000)⟩⟩, ⟨.polynomial 35, [9, 54, 11], ⟨areaIndex (0,3,5), true, (672561/1000000)⟩⟩, ⟨.polynomial 0, [317, 7, 286], ⟨areaIndex (0,5,1), true, (51117/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,5,1), true, (51117/125000)⟩, ⟨areaIndex (0,3,5), true, (672561/1000000)⟩, ⟨areaIndex (4,5,7), true, (93087/1000000)⟩, ⟨areaIndex (2,1,7), false, (107253/200000)⟩, ⟨areaIndex (4,5,6), true, (81619/500000)⟩, ⟨areaIndex (1,6,8), false, (45377/125000)⟩, ⟨areaIndex (4,6,8), true, (1733/12500)⟩, ⟨areaIndex (4,1,6), false, (79949/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 95, [16, 10, 26], ⟨areaIndex (2,5,1), true, (762509/1000000)⟩⟩, ⟨.polynomial 39, [15, 296, 28], ⟨areaIndex (3,4,1), true, (312027/500000)⟩⟩, ⟨.polynomial 81, [15, 297, 28], ⟨areaIndex (3,5,1), true, (196937/250000)⟩⟩, ⟨.polynomial 41, [298, 15, 50], ⟨areaIndex (3,1,8), true, (26551/50000)⟩⟩, ⟨.polynomial 96, [6, 293, 291], ⟨areaIndex (4,5,1), true, (279087/1000000)⟩⟩, ⟨.polynomial 97, [280, 22, 6, 320, 57], ⟨areaIndex (0,3,6), false, (267587/1000000)⟩⟩, ⟨.polynomial 97, [281, 23, 7, 321, 17], ⟨areaIndex (0,5,8), false, (16469/25000)⟩⟩, ⟨.polynomial 4, [6, 310, 31, 17, 10], ⟨areaIndex (2,5,6), true, (18629/100000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,5,6), true, (18629/100000)⟩, ⟨areaIndex (0,5,8), false, (16469/25000)⟩, ⟨areaIndex (0,3,6), false, (267587/1000000)⟩, ⟨areaIndex (4,5,1), true, (279087/1000000)⟩, ⟨areaIndex (3,1,8), true, (26551/50000)⟩, ⟨areaIndex (3,5,1), true, (196937/250000)⟩, ⟨areaIndex (3,4,1), true, (312027/500000)⟩, ⟨areaIndex (2,5,1), true, (762509/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 83, [336, 303, 40, 320, 2], ⟨areaIndex (2,3,1), true, (41039/250000)⟩⟩, ⟨.polynomial 5, [0, 58, 320, 6, 276], ⟨areaIndex (2,3,5), true, (148409/1000000)⟩⟩, ⟨.polynomial 6, [88, 6, 309, 7, 243], ⟨areaIndex (3,5,8), true, (25289/125000)⟩⟩, ⟨.polynomial 7, [9, 301, 310, 6, 45], ⟨areaIndex (3,4,5), true, (6391/40000)⟩⟩, ⟨.polynomial 9, [13, 7, 12, 0, 42], ⟨areaIndex (0,4,5), true, (293119/1000000)⟩⟩, ⟨.polynomial 98, [14, 303, 0, 2, 6], ⟨areaIndex (3,4,5), true, (23121/125000)⟩⟩, ⟨.polynomial 99, [4, 40, 6, 11, 287], ⟨areaIndex (3,5,6), true, (253879/1000000)⟩⟩, ⟨.polynomial 100, [1, 41, 0, 10, 45], ⟨areaIndex (4,5,6), true, (44463/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,5,6), true, (44463/250000)⟩, ⟨areaIndex (3,5,6), true, (253879/1000000)⟩, ⟨areaIndex (3,4,5), true, (23121/125000)⟩, ⟨areaIndex (0,4,5), true, (293119/1000000)⟩, ⟨areaIndex (3,4,5), true, (6391/40000)⟩, ⟨areaIndex (3,5,8), true, (25289/125000)⟩, ⟨areaIndex (2,3,5), true, (148409/1000000)⟩, ⟨areaIndex (2,3,1), true, (41039/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 51, [48, 42, 16, 311, 46], ⟨areaIndex (0,1,6), true, (240467/1000000)⟩⟩, ⟨.polynomial 101, [74, 43, 0, 1, 34], ⟨areaIndex (4,1,6), true, (92171/250000)⟩⟩, ⟨.polynomial 101, [35, 25, 1, 2, 44], ⟨areaIndex (0,4,6), false, (90587/500000)⟩⟩, ⟨.polynomial 102, [2, 25, 334, 1, 24], ⟨areaIndex (0,4,6), true, (186289/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,6), true, (186289/1000000)⟩, ⟨areaIndex (0,4,6), false, (90587/500000)⟩, ⟨areaIndex (4,1,6), true, (92171/250000)⟩, ⟨areaIndex (0,1,6), true, (240467/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAEP hAPR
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
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 0) (u := 1) (low := (186289/1000000)) (high := (90587/500000))
    hstate35 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmmp
