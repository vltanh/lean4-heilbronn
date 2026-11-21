module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the RE/HA route rmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.RE_HA (base)

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (9,2,6) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,8)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (2,7,8) false
    exact h
  let tb2 := (Bracket.fact (2,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,5)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,2,5)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (2,7,5) false
    exact h
  let tb3 := (Bracket.fact (2,7,5) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 3) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,2,9)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (2,7,9) false
    exact h
  let tb4 := (Bracket.fact (2,7,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (6,0,3) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 0) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,5)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,8,5)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,8,5) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (0,8,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (7,8,9) true) :: tb7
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
  have hf10 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb11 := (Bracket.fact (3,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb12 := (Bracket.fact (7,2,1) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,4,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 4) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 4) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 4 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,7,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,4,0) false
    exact h
  let tb14 := (Bracket.fact (7,4,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,7,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,4,2) false
    exact h
  let tb15 := (Bracket.fact (7,4,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,0) true) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (9,2,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (9,3,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (279/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,9), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,9), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (279/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (279/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 9 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (0,6,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,5,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,0,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 3 1 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 4 6 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨0,4,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 42, 23], ⟨areaIndex (2,1,6), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [65, 56, 62, 60, 14], ⟨areaIndex (0,3,1), true, (11851/125000)⟩⟩, ⟨.polynomial 2, [61, 52, 0, 55, 11], ⟨areaIndex (0,3,9), true, (7711/40000)⟩⟩, ⟨.polynomial 3, [67, 46, 64, 51, 17], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [67, 41, 65, 45, 11], ⟨areaIndex (0,2,9), true, (29603/250000)⟩⟩, ⟨.polynomial 5, [1, 38, 51, 40, 6], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩, ⟨.polynomial 6, [63, 48, 62, 49, 20], ⟨areaIndex (4,1,6), true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [68, 29, 57, 50, 12], ⟨areaIndex (0,4,1), true, (351427/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,1), true, (351427/1000000)⟩, ⟨areaIndex (4,1,6), true, (131143/1000000)⟩, ⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (0,2,9), true, (29603/250000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (0,3,9), true, (7711/40000)⟩, ⟨areaIndex (0,3,1), true, (11851/125000)⟩, ⟨areaIndex (2,1,6), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 26, 45, 35, 14], ⟨areaIndex (4,1,9), true, (117951/1000000)⟩⟩, ⟨.polynomial 9, [52, 25, 47, 2, 8], ⟨areaIndex (4,1,7), true, (22227/200000)⟩⟩, ⟨.polynomial 10, [3, 74, 40, 73, 44, 71, 14], ⟨areaIndex (0,2,6), true, (7037/62500)⟩⟩, ⟨.polynomial 11, [2, 0, 48, 67, 52, 63, 18], ⟨areaIndex (0,6,9), true, (33391/250000)⟩⟩, ⟨.polynomial 12, [55, 61, 3, 72, 53, 63, 17], ⟨areaIndex (0,4,7), true, (176271/1000000)⟩⟩, ⟨.polynomial 13, [52, 62, 29, 8, 51, 1, 21], ⟨areaIndex (2,6,7), true, (7121/62500)⟩⟩, ⟨.polynomial 14, [44, 63, 30, 11, 43, 2, 22], ⟨areaIndex (3,6,7), true, (129893/1000000)⟩⟩, ⟨.polynomial 15, [78, 45, 7, 62, 76, 49, 22], ⟨areaIndex (0,3,6), true, (27193/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,6), true, (27193/200000)⟩, ⟨areaIndex (3,6,7), true, (129893/1000000)⟩, ⟨areaIndex (2,6,7), true, (7121/62500)⟩, ⟨areaIndex (0,4,7), true, (176271/1000000)⟩, ⟨areaIndex (0,6,9), true, (33391/250000)⟩, ⟨areaIndex (0,2,6), true, (7037/62500)⟩, ⟨areaIndex (4,1,7), true, (22227/200000)⟩, ⟨areaIndex (4,1,9), true, (117951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 7, 44, 59, 61, 9, 20], ⟨areaIndex (2,6,9), true, (50033/500000)⟩⟩, ⟨.polynomial 17, [80, 36, 60, 71, 78, 42, 27], ⟨areaIndex (2,5,7), true, (131659/1000000)⟩⟩, ⟨.polynomial 18, [81, 33, 61, 67, 79, 38, 28], ⟨areaIndex (2,7,9), true, (131659/1000000)⟩⟩, ⟨.polynomial 19, [8, 75, 61], ⟨areaIndex (0,2,4), true, (9331/31250)⟩⟩, ⟨.polynomial 20, [4, 76, 54], ⟨areaIndex (0,3,4), true, (64393/200000)⟩⟩, ⟨.polynomial 21, [8, 72, 11], ⟨areaIndex (0,4,1), true, (190203/500000)⟩⟩, ⟨.polynomial 22, [4, 60, 41], ⟨areaIndex (2,5,1), true, (317659/1000000)⟩⟩, ⟨.polynomial 23, [61, 9, 39], ⟨areaIndex (2,1,6), true, (9373/31250)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,1,6), true, (9373/31250)⟩, ⟨areaIndex (2,5,1), true, (317659/1000000)⟩, ⟨areaIndex (0,4,1), true, (190203/500000)⟩, ⟨areaIndex (0,3,4), true, (64393/200000)⟩, ⟨areaIndex (0,2,4), true, (9331/31250)⟩, ⟨areaIndex (2,7,9), true, (131659/1000000)⟩, ⟨areaIndex (2,5,7), true, (131659/1000000)⟩, ⟨areaIndex (2,6,9), true, (50033/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 5, 39], ⟨areaIndex (2,1,9), true, (317659/1000000)⟩⟩, ⟨.polynomial 25, [54, 10, 41], ⟨areaIndex (3,1,6), true, (315893/1000000)⟩⟩, ⟨.polynomial 26, [78, 34], ⟨areaIndex (0,6,9), true, (80399/500000)⟩⟩, ⟨.polynomial 27, [70, 32], ⟨areaIndex (2,4,9), true, (303527/1000000)⟩⟩, ⟨.polynomial 28, [22], ⟨areaIndex (2,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 29, [84], ⟨areaIndex (0,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 30, [65], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.polynomial 31, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,1), true, (21567/200000)⟩, ⟨areaIndex (2,4,9), true, (303527/1000000)⟩, ⟨areaIndex (0,6,9), true, (80399/500000)⟩, ⟨areaIndex (3,1,6), true, (315893/1000000)⟩, ⟨areaIndex (2,1,9), true, (317659/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [46, 74, 88, 21, 93, 39], ⟨areaIndex (2,1,6), false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [47, 75, 89, 22, 3, 4, 37], ⟨areaIndex (3,1,6), false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [48, 76, 90, 23, 12, 77], ⟨areaIndex (4,1,6), true, (144811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [49, 77, 91, 24, 85, 10, 26], ⟨areaIndex (1,6,9), true, (83287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 70, 92, 20, 91, 67, 63], ⟨areaIndex (5,1,6), true, (174077/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [45, 52, 86, 88, 99, 14, 77], ⟨areaIndex (2,5,7), true, (155727/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [46, 53, 87, 89, 27, 14, 21], ⟨areaIndex (2,6,7), true, (145641/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [47, 54, 88, 90, 18, 74, 71], ⟨areaIndex (3,4,7), true, (377269/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,7), true, (377269/1000000)⟩, ⟨areaIndex (2,6,7), true, (145641/1000000)⟩, ⟨areaIndex (2,5,7), true, (155727/1000000)⟩, ⟨areaIndex (5,1,6), true, (174077/1000000)⟩, ⟨areaIndex (1,6,9), true, (83287/500000)⟩, ⟨areaIndex (4,1,6), true, (144811/1000000)⟩, ⟨areaIndex (3,1,6), false, (147021/250000)⟩, ⟨areaIndex (2,1,6), false, (627687/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [48, 55, 89, 91, 24, 14, 68], ⟨areaIndex (3,6,7), true, (150047/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [49, 56, 90, 92, 99, 68, 65], ⟨areaIndex (4,5,7), true, (57033/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [50, 57, 91, 93, 98, 7, 63], ⟨areaIndex (4,6,7), true, (104117/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [10, 59, 4, 81, 86, 8], ⟨areaIndex (4,1,7), true, (3107/25000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [11, 60, 5, 82, 16, 35, 65], ⟨areaIndex (4,7,9), true, (129981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 10, 19, 79, 109, 25, 106], ⟨areaIndex (0,2,6), true, (20887/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [50, 11, 20, 80, 25, 16], ⟨areaIndex (0,3,6), true, (145641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [51, 3, 76, 7, 111, 27, 108], ⟨areaIndex (0,2,7), true, (57407/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,7), true, (57407/500000)⟩, ⟨areaIndex (0,3,6), true, (145641/1000000)⟩, ⟨areaIndex (0,2,6), true, (20887/125000)⟩, ⟨areaIndex (4,7,9), true, (129981/1000000)⟩, ⟨areaIndex (4,1,7), true, (3107/25000)⟩, ⟨areaIndex (4,6,7), true, (104117/1000000)⟩, ⟨areaIndex (4,5,7), true, (57033/500000)⟩, ⟨areaIndex (3,6,7), true, (150047/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,3, false⟩, [52, 4, 77, 8, 27, 18], ⟨areaIndex (0,3,7), true, (154251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,7, true⟩, [52, 70, 77, 83, 0, 36, 98], ⟨areaIndex (0,6,7), true, (109013/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 66, 9, 79, 85, 15], ⟨areaIndex (4,1,7), true, (2653/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 67, 10, 80, 82, 14], ⟨areaIndex (5,1,7), true, (47323/500000)⟩⟩, ⟨.polynomial 32, [6, 108, 94], ⟨areaIndex (0,2,4), true, (44137/125000)⟩⟩, ⟨.polynomial 33, [6, 109, 87], ⟨areaIndex (0,3,4), true, (331641/1000000)⟩⟩, ⟨.polynomial 34, [41, 105, 3], ⟨areaIndex (0,4,1), true, (401921/1000000)⟩⟩, ⟨.polynomial 35, [109, 106, 3], ⟨areaIndex (0,5,1), true, (140323/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,5,1), true, (140323/500000)⟩, ⟨areaIndex (0,4,1), true, (401921/1000000)⟩, ⟨areaIndex (0,3,4), true, (331641/1000000)⟩, ⟨areaIndex (0,2,4), true, (44137/125000)⟩, ⟨areaIndex (5,1,7), true, (47323/500000)⟩, ⟨areaIndex (4,1,7), true, (2653/20000)⟩, ⟨areaIndex (0,6,7), true, (109013/1000000)⟩, ⟨areaIndex (0,3,7), true, (154251/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [107, 6, 72], ⟨areaIndex (0,1,6), true, (295013/1000000)⟩⟩, ⟨.polynomial 37, [19, 95, 5], ⟨areaIndex (2,5,1), true, (343373/1000000)⟩⟩, ⟨.polynomial 38, [96, 19, 74], ⟨areaIndex (2,1,6), true, (331641/1000000)⟩⟩, ⟨.polynomial 39, [88, 18, 75], ⟨areaIndex (3,1,6), true, (336047/1000000)⟩⟩, ⟨.polynomial 40, [124, 95, 30, 54, 72], ⟨areaIndex (2,3,1), true, (56371/500000)⟩⟩, ⟨.polynomial 5, [0, 94, 107, 96, 62], ⟨areaIndex (2,3,4), true, (54367/500000)⟩⟩, ⟨.polynomial 6, [7, 104, 118, 105, 76], ⟨areaIndex (4,1,6), true, (147711/1000000)⟩⟩, ⟨.polynomial 41, [121, 81, 7, 87, 32], ⟨areaIndex (0,5,9), true, (1073/8000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,9), true, (1073/8000)⟩, ⟨areaIndex (4,1,6), true, (147711/1000000)⟩, ⟨areaIndex (2,3,4), true, (54367/500000)⟩, ⟨areaIndex (2,3,1), true, (56371/500000)⟩, ⟨areaIndex (3,1,6), true, (336047/1000000)⟩, ⟨areaIndex (2,1,6), true, (331641/1000000)⟩, ⟨areaIndex (2,5,1), true, (343373/1000000)⟩, ⟨areaIndex (0,1,6), true, (295013/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [108, 82, 6, 88, 33], ⟨areaIndex (2,5,9), true, (153189/1000000)⟩⟩, ⟨.polynomial 43, [101, 83, 96, 89, 34], ⟨areaIndex (3,5,9), true, (6661/40000)⟩⟩, ⟨.polynomial 8, [109, 84, 41, 93, 72], ⟨areaIndex (4,1,9), true, (3091/25000)⟩⟩, ⟨.polynomial 44, [102, 83, 96, 4, 33], ⟨areaIndex (4,1,7), true, (33277/250000)⟩⟩, ⟨.polynomial 45, [1, 132, 43, 14, 40, 38, 75], ⟨areaIndex (0,3,9), true, (28741/125000)⟩⟩, ⟨.polynomial 12, [112, 118, 2, 21, 41, 120, 74], ⟨areaIndex (0,4,7), true, (185839/1000000)⟩⟩, ⟨.polynomial 14, [10, 119, 86, 1, 99, 43, 78], ⟨areaIndex (3,6,7), true, (3119/20000)⟩⟩, ⟨.polynomial 46, [41, 113, 11, 18, 14, 9, 78], ⟨areaIndex (0,3,6), true, (201577/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,6), true, (201577/1000000)⟩, ⟨areaIndex (3,6,7), true, (3119/20000)⟩, ⟨areaIndex (0,4,7), true, (185839/1000000)⟩, ⟨areaIndex (0,3,9), true, (28741/125000)⟩, ⟨areaIndex (4,1,7), true, (33277/250000)⟩, ⟨areaIndex (4,1,9), true, (3091/25000)⟩, ⟨areaIndex (3,5,9), true, (6661/40000)⟩, ⟨areaIndex (2,5,9), true, (153189/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [19, 12, 114, 42, 128, 11, 76], ⟨areaIndex (0,2,6), true, (88471/500000)⟩⟩, ⟨.polynomial 48, [129, 102, 30, 43, 3, 13, 77], ⟨areaIndex (0,6,7), true, (5713/50000)⟩⟩, ⟨.polynomial 49, [91, 44, 123, 105, 10, 103, 74], ⟨areaIndex (0,5,7), true, (56443/500000)⟩⟩, ⟨.polynomial 17, [22, 23, 118, 0, 136, 33, 85], ⟨areaIndex (2,5,7), true, (10157/62500)⟩⟩, ⟨.polynomial 50, [14, 40, 119, 104, 15, 97, 80], ⟨areaIndex (2,6,9), true, (106263/1000000)⟩⟩, ⟨.polynomial 18, [24, 92, 120, 126, 138, 32, 87], ⟨areaIndex (2,7,9), true, (72689/500000)⟩⟩, ⟨.polynomial 51, [24, 93, 113, 127, 48, 33, 88], ⟨areaIndex (3,7,9), true, (34967/200000)⟩⟩, ⟨.polynomial 52, [143, 47, 49], ⟨areaIndex (2,3,1), true, (123/1000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,1), true, (123/1000)⟩, ⟨areaIndex (3,7,9), true, (34967/200000)⟩, ⟨areaIndex (2,7,9), true, (72689/500000)⟩, ⟨areaIndex (2,6,9), true, (106263/1000000)⟩, ⟨areaIndex (2,5,7), true, (10157/62500)⟩, ⟨areaIndex (0,5,7), true, (56443/500000)⟩, ⟨areaIndex (0,6,7), true, (5713/50000)⟩, ⟨areaIndex (0,2,6), true, (88471/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [7, 136, 122], ⟨areaIndex (0,2,4), true, (181471/500000)⟩⟩, ⟨.polynomial 20, [9, 137, 115], ⟨areaIndex (0,3,4), true, (387577/1000000)⟩⟩, ⟨.polynomial 21, [12, 133, 14], ⟨areaIndex (0,4,1), true, (411947/1000000)⟩⟩, ⟨.polynomial 53, [8, 134, 31], ⟨areaIndex (0,5,1), true, (75133/250000)⟩⟩, ⟨.polynomial 54, [135, 10, 100], ⟨areaIndex (0,1,6), true, (15013/50000)⟩⟩, ⟨.polynomial 22, [9, 123, 33], ⟨areaIndex (2,5,1), true, (175079/500000)⟩⟩, ⟨.polynomial 24, [124, 8, 101], ⟨areaIndex (2,1,9), true, (165689/500000)⟩⟩, ⟨.polynomial 25, [116, 16, 103], ⟨areaIndex (3,1,6), true, (6839/20000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,1,6), true, (6839/20000)⟩, ⟨areaIndex (2,1,9), true, (165689/500000)⟩, ⟨areaIndex (2,5,1), true, (175079/500000)⟩, ⟨areaIndex (0,1,6), true, (15013/50000)⟩, ⟨areaIndex (0,5,1), true, (75133/250000)⟩, ⟨areaIndex (0,4,1), true, (411947/1000000)⟩, ⟨areaIndex (0,3,4), true, (387577/1000000)⟩, ⟨areaIndex (0,2,4), true, (181471/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [117, 9, 103], ⟨areaIndex (3,1,9), true, (72167/200000)⟩⟩, ⟨.polynomial 26, [4, 97], ⟨areaIndex (0,6,9), true, (173051/1000000)⟩⟩, ⟨.polynomial 29, [6], ⟨areaIndex (0,3,1), true, (75133/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [105, 133, 147, 18, 0, 11, 95], ⟨areaIndex (3,1,6), false, (583137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [106, 134, 148, 19, 9, 135], ⟨areaIndex (4,1,6), true, (74531/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [107, 135, 149, 20, 9, 7, 120], ⟨areaIndex (5,1,6), true, (88957/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [108, 136, 150, 21, 30, 29, 118], ⟨areaIndex (5,6,9), true, (21331/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [109, 137, 151, 22, 145, 8, 28], ⟨areaIndex (1,6,9), true, (172579/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,9), true, (172579/1000000)⟩, ⟨areaIndex (5,6,9), true, (21331/200000)⟩, ⟨areaIndex (5,1,6), true, (88957/500000)⟩, ⟨areaIndex (4,1,6), true, (74531/500000)⟩, ⟨areaIndex (3,1,6), false, (583137/1000000)⟩, ⟨areaIndex (0,3,1), true, (75133/250000)⟩, ⟨areaIndex (0,6,9), true, (173051/1000000)⟩, ⟨areaIndex (3,1,9), true, (72167/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [104, 111, 145, 147, 158, 10, 31], ⟨areaIndex (2,5,7), true, (197059/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [105, 112, 146, 148, 24, 38, 20], ⟨areaIndex (2,6,7), true, (16979/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [106, 113, 147, 149, 16, 133, 130], ⟨areaIndex (3,4,7), true, (97837/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [107, 114, 148, 150, 158, 130, 33], ⟨areaIndex (3,5,7), true, (138601/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [108, 115, 149, 151, 28, 12, 128], ⟨areaIndex (3,6,7), true, (169717/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [109, 116, 150, 152, 157, 8, 122], ⟨areaIndex (4,6,7), true, (105029/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [69, 118, 4, 140, 74, 35, 123], ⟨areaIndex (4,7,9), true, (414/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [107, 10, 15, 137, 167, 22, 164], ⟨areaIndex (0,2,6), true, (198313/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,6), true, (198313/1000000)⟩, ⟨areaIndex (4,7,9), true, (414/3125)⟩, ⟨areaIndex (4,6,7), true, (105029/1000000)⟩, ⟨areaIndex (3,6,7), true, (169717/1000000)⟩, ⟨areaIndex (3,5,7), true, (138601/500000)⟩, ⟨areaIndex (3,4,7), true, (97837/250000)⟩, ⟨areaIndex (2,6,7), true, (16979/100000)⟩, ⟨areaIndex (2,5,7), true, (197059/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [108, 36, 133, 5, 168, 23, 165], ⟨areaIndex (0,2,7), true, (60821/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 121, 4, 134, 14, 20], ⟨areaIndex (0,1,7), true, (19163/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 122, 5, 135, 141, 13], ⟨areaIndex (4,1,7), true, (134453/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 123, 6, 136, 138, 13], ⟨areaIndex (5,1,7), true, (96061/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 124, 7, 137, 42, 126, 13], ⟨areaIndex (5,7,9), true, (106903/1000000)⟩⟩, ⟨.polynomial 32, [5, 165, 151], ⟨areaIndex (0,2,4), true, (384313/1000000)⟩⟩, ⟨.polynomial 34, [40, 4, 3], ⟨areaIndex (0,4,1), true, (416107/1000000)⟩⟩, ⟨.polynomial 35, [36, 5, 3], ⟨areaIndex (0,5,1), true, (152381/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,1), true, (152381/500000)⟩, ⟨areaIndex (0,4,1), true, (416107/1000000)⟩, ⟨areaIndex (0,2,4), true, (384313/1000000)⟩, ⟨areaIndex (5,7,9), true, (106903/1000000)⟩, ⟨areaIndex (5,1,7), true, (96061/1000000)⟩, ⟨areaIndex (4,1,7), true, (134453/1000000)⟩, ⟨areaIndex (0,1,7), true, (19163/200000)⟩, ⟨areaIndex (0,2,7), true, (60821/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [6, 38, 128], ⟨areaIndex (0,1,6), true, (12123/40000)⟩⟩, ⟨.polynomial 56, [7, 162, 128], ⟨areaIndex (0,1,9), true, (56363/200000)⟩⟩, ⟨.polynomial 37, [17, 152, 6], ⟨areaIndex (2,5,1), true, (9653/25000)⟩⟩, ⟨.polynomial 38, [153, 17, 131], ⟨areaIndex (2,1,6), true, (35579/100000)⟩⟩, ⟨.polynomial 57, [16, 145, 8], ⟨areaIndex (3,5,1), true, (466263/1000000)⟩⟩, ⟨.polynomial 39, [146, 16, 133], ⟨areaIndex (3,1,6), true, (355717/1000000)⟩⟩, ⟨.polynomial 58, [8, 3, 179, 162, 125], ⟨areaIndex (0,2,5), true, (46587/250000)⟩⟩, ⟨.polynomial 5, [39, 152, 165, 154, 120], ⟨areaIndex (2,3,4), true, (110117/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,4), true, (110117/1000000)⟩, ⟨areaIndex (0,2,5), true, (46587/250000)⟩, ⟨areaIndex (3,1,6), true, (355717/1000000)⟩, ⟨areaIndex (3,5,1), true, (466263/1000000)⟩, ⟨areaIndex (2,1,6), true, (35579/100000)⟩, ⟨areaIndex (2,5,1), true, (9653/25000)⟩, ⟨areaIndex (0,1,9), true, (56363/200000)⟩, ⟨areaIndex (0,1,6), true, (12123/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [9, 162, 176, 163, 134], ⟨areaIndex (4,1,6), true, (149623/1000000)⟩⟩, ⟨.polynomial 41, [179, 139, 9, 145, 90], ⟨areaIndex (0,5,9), true, (70727/500000)⟩⟩, ⟨.polynomial 42, [166, 140, 7, 146, 91], ⟨areaIndex (2,5,9), true, (166181/1000000)⟩⟩, ⟨.polynomial 43, [159, 141, 6, 147, 92], ⟨areaIndex (3,5,9), true, (179243/1000000)⟩⟩, ⟨.polynomial 59, [33, 140, 11, 153, 32], ⟨areaIndex (0,1,7), true, (12033/125000)⟩⟩, ⟨.polynomial 8, [168, 143, 38, 152, 131], ⟨areaIndex (4,1,9), true, (62829/500000)⟩⟩, ⟨.polynomial 44, [161, 142, 155, 5, 34], ⟨areaIndex (4,1,7), true, (67271/500000)⟩⟩, ⟨.polynomial 60, [10, 143, 156, 33, 35], ⟨areaIndex (5,1,7), true, (51367/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,1,7), true, (51367/500000)⟩, ⟨areaIndex (4,1,7), true, (67271/500000)⟩, ⟨areaIndex (4,1,9), true, (62829/500000)⟩, ⟨areaIndex (0,1,7), true, (12033/125000)⟩, ⟨areaIndex (3,5,9), true, (179243/1000000)⟩, ⟨areaIndex (2,5,9), true, (166181/1000000)⟩, ⟨areaIndex (0,5,9), true, (70727/500000)⟩, ⟨areaIndex (4,1,6), true, (149623/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [2, 192, 41, 46, 100, 37, 135], ⟨areaIndex (0,3,9), true, (131969/500000)⟩⟩, ⟨.polynomial 12, [172, 178, 3, 24, 101, 4, 134], ⟨areaIndex (0,4,7), true, (189453/1000000)⟩⟩, ⟨.polynomial 14, [12, 179, 146, 1, 159, 40, 138], ⟨areaIndex (3,6,7), true, (85049/500000)⟩⟩, ⟨.polynomial 46, [40, 173, 13, 21, 18, 11, 138], ⟨areaIndex (0,3,6), true, (112967/500000)⟩⟩, ⟨.polynomial 61, [41, 104, 43, 22, 18, 12, 139], ⟨areaIndex (0,3,9), true, (74423/250000)⟩⟩, ⟨.polynomial 47, [23, 15, 175, 42, 189, 53, 137], ⟨areaIndex (0,2,6), true, (50227/250000)⟩⟩, ⟨.polynomial 48, [190, 163, 32, 43, 4, 16, 138], ⟨areaIndex (0,6,7), true, (122767/1000000)⟩⟩, ⟨.polynomial 49, [26, 44, 184, 18, 13, 164, 135], ⟨areaIndex (0,5,7), true, (128471/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,7), true, (128471/1000000)⟩, ⟨areaIndex (0,6,7), true, (122767/1000000)⟩, ⟨areaIndex (0,2,6), true, (50227/250000)⟩, ⟨areaIndex (0,3,9), true, (74423/250000)⟩, ⟨areaIndex (0,3,6), true, (112967/500000)⟩, ⟨areaIndex (3,6,7), true, (85049/500000)⟩, ⟨areaIndex (0,4,7), true, (189453/1000000)⟩, ⟨areaIndex (0,3,9), true, (131969/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [16, 40, 179, 164, 56, 157, 140], ⟨areaIndex (2,6,9), true, (108369/1000000)⟩⟩, ⟨.polynomial 18, [27, 152, 180, 186, 198, 34, 147], ⟨areaIndex (2,7,9), true, (74771/500000)⟩⟩, ⟨.polynomial 51, [56, 153, 173, 187, 47, 35, 148], ⟨areaIndex (3,7,9), true, (93229/500000)⟩⟩, ⟨.polynomial 52, [203, 107, 48], ⟨areaIndex (2,3,1), true, (36133/250000)⟩⟩, ⟨.polynomial 62, [30, 108, 147], ⟨areaIndex (0,4,1), false, (370591/500000)⟩⟩, ⟨.polynomial 19, [7, 197, 183], ⟨areaIndex (0,2,4), true, (96727/250000)⟩⟩, ⟨.polynomial 20, [10, 198, 176], ⟨areaIndex (0,3,4), true, (205967/500000)⟩⟩, ⟨.polynomial 21, [13, 18, 16], ⟨areaIndex (0,4,1), true, (420259/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,1), true, (420259/1000000)⟩, ⟨areaIndex (0,3,4), true, (205967/500000)⟩, ⟨areaIndex (0,2,4), true, (96727/250000)⟩, ⟨areaIndex (0,4,1), false, (370591/500000)⟩, ⟨areaIndex (2,3,1), true, (36133/250000)⟩, ⟨areaIndex (3,7,9), true, (93229/500000)⟩, ⟨areaIndex (2,7,9), true, (74771/500000)⟩, ⟨areaIndex (2,6,9), true, (108369/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [8, 19, 16], ⟨areaIndex (0,5,1), true, (327469/1000000)⟩⟩, ⟨.polynomial 54, [20, 10, 161], ⟨areaIndex (0,1,6), true, (312031/1000000)⟩⟩, ⟨.polynomial 63, [21, 195, 161], ⟨areaIndex (0,1,9), true, (35283/125000)⟩⟩, ⟨.polynomial 22, [50, 185, 19], ⟨areaIndex (2,5,1), true, (392793/1000000)⟩⟩, ⟨.polynomial 24, [186, 10, 163], ⟨areaIndex (2,1,9), true, (167771/500000)⟩⟩, ⟨.polynomial 64, [49, 178, 21], ⟨areaIndex (3,5,1), true, (59117/125000)⟩⟩, ⟨.polynomial 25, [179, 19, 166], ⟨areaIndex (3,1,6), true, (178049/500000)⟩⟩, ⟨.polynomial 55, [180, 12, 166], ⟨areaIndex (3,1,9), true, (186229/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,1,9), true, (186229/500000)⟩, ⟨areaIndex (3,1,6), true, (178049/500000)⟩, ⟨areaIndex (3,5,1), true, (59117/125000)⟩, ⟨areaIndex (2,1,9), true, (167771/500000)⟩, ⟨areaIndex (2,5,1), true, (392793/1000000)⟩, ⟨areaIndex (0,1,9), true, (35283/125000)⟩, ⟨areaIndex (0,1,6), true, (312031/1000000)⟩, ⟨areaIndex (0,5,1), true, (327469/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [6, 160], ⟨areaIndex (0,6,9), true, (35967/200000)⟩⟩, ⟨.polynomial 29, [8], ⟨areaIndex (0,3,1), true, (327469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [168, 196, 210, 20, 0, 14, 158], ⟨areaIndex (3,1,6), false, (115321/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [169, 197, 211, 21, 11, 198], ⟨areaIndex (4,1,6), true, (75091/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [170, 198, 212, 22, 11, 8, 183], ⟨areaIndex (5,1,6), true, (187291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [171, 199, 213, 23, 35, 34, 181], ⟨areaIndex (5,6,9), true, (54697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [172, 200, 214, 24, 11, 9, 32], ⟨areaIndex (1,6,9), true, (87527/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [167, 174, 208, 34, 40, 11, 36], ⟨areaIndex (2,5,7), true, (109567/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,5,7), true, (109567/500000)⟩, ⟨areaIndex (1,6,9), true, (87527/500000)⟩, ⟨areaIndex (5,6,9), true, (54697/500000)⟩, ⟨areaIndex (5,1,6), true, (187291/1000000)⟩, ⟨areaIndex (4,1,6), true, (75091/500000)⟩, ⟨areaIndex (3,1,6), false, (115321/200000)⟩, ⟨areaIndex (0,3,1), true, (327469/1000000)⟩, ⟨areaIndex (0,6,9), true, (35967/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [168, 175, 209, 35, 26, 44, 23], ⟨areaIndex (2,6,7), true, (181317/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [169, 176, 210, 36, 18, 196, 193], ⟨areaIndex (3,4,7), true, (15863/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [170, 177, 211, 37, 221, 12, 38], ⟨areaIndex (3,5,7), true, (36859/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [171, 178, 212, 38, 31, 12, 191], ⟨areaIndex (3,6,7), true, (8899/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [172, 179, 213, 39, 220, 8, 185], ⟨areaIndex (4,6,7), true, (10527/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [132, 181, 4, 203, 137, 39, 186], ⟨areaIndex (4,7,9), true, (66813/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [170, 10, 15, 200, 230, 24, 227], ⟨areaIndex (0,2,6), true, (212407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [171, 40, 196, 5, 231, 25, 228], ⟨areaIndex (0,2,7), true, (15523/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,2,7), true, (15523/125000)⟩, ⟨areaIndex (0,2,6), true, (212407/1000000)⟩, ⟨areaIndex (4,7,9), true, (66813/500000)⟩, ⟨areaIndex (4,6,7), true, (10527/100000)⟩, ⟨areaIndex (3,6,7), true, (8899/50000)⟩, ⟨areaIndex (3,5,7), true, (36859/125000)⟩, ⟨areaIndex (3,4,7), true, (15863/40000)⟩, ⟨areaIndex (2,6,7), true, (181317/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [172, 41, 197, 6, 28, 211], ⟨areaIndex (2,1,7), true, (47911/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 185, 5, 198, 15, 23], ⟨areaIndex (0,1,7), true, (12893/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 186, 6, 199, 205, 14], ⟨areaIndex (4,1,7), true, (136157/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 187, 7, 200, 21, 14], ⟨areaIndex (5,1,7), true, (106487/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 188, 8, 201, 48, 190, 14], ⟨areaIndex (5,7,9), true, (54777/500000)⟩⟩, ⟨.polynomial 32, [6, 229, 215], ⟨areaIndex (0,2,4), true, (398407/1000000)⟩⟩, ⟨.polynomial 34, [44, 4, 3], ⟨areaIndex (0,4,1), true, (214377/500000)⟩⟩, ⟨.polynomial 35, [39, 5, 3], ⟨areaIndex (0,5,1), true, (169051/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,1), true, (169051/500000)⟩, ⟨areaIndex (0,4,1), true, (214377/500000)⟩, ⟨areaIndex (0,2,4), true, (398407/1000000)⟩, ⟨areaIndex (5,7,9), true, (54777/500000)⟩, ⟨areaIndex (5,1,7), true, (106487/1000000)⟩, ⟨areaIndex (4,1,7), true, (136157/1000000)⟩, ⟨areaIndex (0,1,7), true, (12893/125000)⟩, ⟨areaIndex (2,1,7), true, (47911/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [6, 41, 192], ⟨areaIndex (0,1,6), true, (318911/1000000)⟩⟩, ⟨.polynomial 56, [7, 226, 192], ⟨areaIndex (0,1,9), true, (36143/125000)⟩⟩, ⟨.polynomial 37, [18, 9, 6], ⟨areaIndex (2,5,1), true, (421443/1000000)⟩⟩, ⟨.polynomial 65, [10, 41, 194], ⟨areaIndex (2,1,9), true, (84591/250000)⟩⟩, ⟨.polynomial 57, [17, 209, 8], ⟨areaIndex (3,5,1), true, (494359/1000000)⟩⟩, ⟨.polynomial 39, [210, 17, 197], ⟨areaIndex (3,1,6), true, (18199/50000)⟩⟩, ⟨.polynomial 58, [8, 3, 243, 226, 189], ⟨areaIndex (0,2,5), true, (208613/1000000)⟩⟩, ⟨.polynomial 5, [43, 216, 229, 218, 184], ⟨areaIndex (2,3,4), true, (113019/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,4), true, (113019/1000000)⟩, ⟨areaIndex (0,2,5), true, (208613/1000000)⟩, ⟨areaIndex (3,1,6), true, (18199/50000)⟩, ⟨areaIndex (3,5,1), true, (494359/1000000)⟩, ⟨areaIndex (2,1,9), true, (84591/250000)⟩, ⟨areaIndex (2,5,1), true, (421443/1000000)⟩, ⟨areaIndex (0,1,9), true, (36143/125000)⟩, ⟨areaIndex (0,1,6), true, (318911/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [9, 226, 240, 227, 198], ⟨areaIndex (4,1,6), true, (151327/1000000)⟩⟩, ⟨.polynomial 66, [1, 0, 227, 220, 192], ⟨areaIndex (3,4,6), true, (93149/1000000)⟩⟩, ⟨.polynomial 41, [244, 204, 10, 210, 155], ⟨areaIndex (0,5,9), true, (151587/1000000)⟩⟩, ⟨.polynomial 42, [231, 205, 8, 211, 156], ⟨areaIndex (2,5,9), true, (44229/250000)⟩⟩, ⟨.polynomial 43, [224, 206, 7, 212, 157], ⟨areaIndex (3,5,9), true, (93891/500000)⟩⟩, ⟨.polynomial 59, [35, 205, 12, 218, 34], ⟨areaIndex (0,1,7), true, (104253/1000000)⟩⟩, ⟨.polynomial 67, [50, 19, 233, 219, 194], ⟨areaIndex (2,1,7), true, (12011/125000)⟩⟩, ⟨.polynomial 8, [234, 209, 11, 218, 197], ⟨areaIndex (4,1,9), true, (63343/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,1,9), true, (63343/500000)⟩, ⟨areaIndex (2,1,7), true, (12011/125000)⟩, ⟨areaIndex (0,1,7), true, (104253/1000000)⟩, ⟨areaIndex (3,5,9), true, (93891/500000)⟩, ⟨areaIndex (2,5,9), true, (44229/250000)⟩, ⟨areaIndex (0,5,9), true, (151587/1000000)⟩, ⟨areaIndex (3,4,6), true, (93149/1000000)⟩, ⟨areaIndex (4,1,6), true, (151327/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [227, 208, 221, 7, 37], ⟨areaIndex (4,1,7), true, (136341/1000000)⟩⟩, ⟨.polynomial 60, [12, 209, 222, 36, 38], ⟨areaIndex (5,1,7), true, (54971/500000)⟩⟩, ⟨.polynomial 12, [237, 243, 2, 26, 166, 4, 199], ⟨areaIndex (0,4,7), true, (194443/1000000)⟩⟩, ⟨.polynomial 14, [13, 244, 211, 62, 224, 42, 203], ⟨areaIndex (3,6,7), true, (180569/1000000)⟩⟩, ⟨.polynomial 46, [42, 238, 14, 22, 19, 12, 203], ⟨areaIndex (0,3,6), true, (241313/1000000)⟩⟩, ⟨.polynomial 61, [43, 169, 45, 23, 19, 13, 204], ⟨areaIndex (0,3,9), true, (19999/62500)⟩⟩, ⟨.polynomial 47, [24, 16, 240, 44, 254, 58, 202], ⟨areaIndex (0,2,6), true, (215527/1000000)⟩⟩, ⟨.polynomial 48, [255, 228, 34, 45, 4, 17, 203], ⟨areaIndex (0,6,7), true, (129943/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,6,7), true, (129943/1000000)⟩, ⟨areaIndex (0,2,6), true, (215527/1000000)⟩, ⟨areaIndex (0,3,9), true, (19999/62500)⟩, ⟨areaIndex (0,3,6), true, (241313/1000000)⟩, ⟨areaIndex (3,6,7), true, (180569/1000000)⟩, ⟨areaIndex (0,4,7), true, (194443/1000000)⟩, ⟨areaIndex (5,1,7), true, (54971/500000)⟩, ⟨areaIndex (4,1,7), true, (136341/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [27, 46, 249, 19, 13, 229, 200], ⟨areaIndex (0,5,7), true, (27811/200000)⟩⟩, ⟨.polynomial 50, [17, 42, 244, 229, 61, 222, 205], ⟨areaIndex (2,6,9), true, (13943/125000)⟩⟩, ⟨.polynomial 18, [28, 217, 245, 251, 263, 36, 61], ⟨areaIndex (2,7,9), true, (38459/250000)⟩⟩, ⟨.polynomial 51, [60, 218, 238, 252, 49, 37, 62], ⟨areaIndex (3,7,9), true, (39561/200000)⟩⟩, ⟨.polynomial 52, [268, 172, 50], ⟨areaIndex (2,3,1), true, (171469/1000000)⟩⟩, ⟨.polynomial 62, [31, 173, 212], ⟨areaIndex (0,4,1), false, (45443/62500)⟩⟩, ⟨.polynomial 19, [7, 262, 248], ⟨areaIndex (0,2,4), true, (401527/1000000)⟩⟩, ⟨.polynomial 20, [10, 263, 21], ⟨areaIndex (0,3,4), true, (213731/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,4), true, (213731/500000)⟩, ⟨areaIndex (0,2,4), true, (401527/1000000)⟩, ⟨areaIndex (0,4,1), false, (45443/62500)⟩, ⟨areaIndex (2,3,1), true, (171469/1000000)⟩, ⟨areaIndex (3,7,9), true, (39561/200000)⟩, ⟨areaIndex (2,7,9), true, (38459/250000)⟩, ⟨areaIndex (2,6,9), true, (13943/125000)⟩, ⟨areaIndex (0,5,7), true, (27811/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [13, 18, 15], ⟨areaIndex (0,4,1), true, (435037/1000000)⟩⟩, ⟨.polynomial 53, [8, 19, 15], ⟨areaIndex (0,5,1), true, (1413/4000)⟩⟩, ⟨.polynomial 54, [20, 10, 226], ⟨areaIndex (0,1,6), true, (81799/250000)⟩⟩, ⟨.polynomial 63, [21, 260, 226], ⟨areaIndex (0,1,9), true, (290253/1000000)⟩⟩, ⟨.polynomial 22, [52, 21, 18], ⟨areaIndex (2,5,1), true, (106291/250000)⟩⟩, ⟨.polynomial 23, [22, 52, 229], ⟨areaIndex (2,1,6), true, (74081/200000)⟩⟩, ⟨.polynomial 24, [23, 11, 229], ⟨areaIndex (2,1,9), true, (85731/250000)⟩⟩, ⟨.polynomial 68, [29, 243, 236], ⟨areaIndex (3,4,9), true, (279149/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,4,9), true, (279149/1000000)⟩, ⟨areaIndex (2,1,9), true, (85731/250000)⟩, ⟨areaIndex (2,1,6), true, (74081/200000)⟩, ⟨areaIndex (2,5,1), true, (106291/250000)⟩, ⟨areaIndex (0,1,9), true, (290253/1000000)⟩, ⟨areaIndex (0,1,6), true, (81799/250000)⟩, ⟨areaIndex (0,5,1), true, (1413/4000)⟩, ⟨areaIndex (0,4,1), true, (435037/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 64, [53, 245, 22], ⟨areaIndex (3,5,1), true, (248907/500000)⟩⟩, ⟨.polynomial 25, [246, 21, 233], ⟨areaIndex (3,1,6), true, (366569/1000000)⟩⟩, ⟨.polynomial 55, [247, 14, 233], ⟨areaIndex (3,1,9), true, (76761/200000)⟩⟩, ⟨.polynomial 26, [8, 227], ⟨areaIndex (0,6,9), true, (7543/40000)⟩⟩, ⟨.polynomial 29, [10], ⟨areaIndex (0,3,1), true, (1413/4000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [235, 263, 277, 22, 0, 16, 225], ⟨areaIndex (3,1,6), false, (569499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [236, 264, 278, 23, 13, 265], ⟨areaIndex (4,1,6), true, (76087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [237, 265, 279, 24, 13, 10, 250], ⟨areaIndex (5,1,6), true, (195129/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (5,1,6), true, (195129/1000000)⟩, ⟨areaIndex (4,1,6), true, (76087/500000)⟩, ⟨areaIndex (3,1,6), false, (569499/1000000)⟩, ⟨areaIndex (0,3,1), true, (1413/4000)⟩, ⟨areaIndex (0,6,9), true, (7543/40000)⟩, ⟨areaIndex (3,1,9), true, (76761/200000)⟩, ⟨areaIndex (3,1,6), true, (366569/1000000)⟩, ⟨areaIndex (3,5,1), true, (248907/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [238, 266, 280, 25, 37, 36, 248], ⟨areaIndex (5,6,9), true, (56103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [239, 267, 281, 26, 13, 10, 33], ⟨areaIndex (1,6,9), true, (177877/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [234, 241, 275, 36, 43, 13, 38], ⟨areaIndex (2,5,7), true, (118493/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [235, 242, 276, 37, 28, 13, 25], ⟨areaIndex (2,6,7), true, (94701/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [236, 243, 277, 38, 20, 263, 12], ⟨areaIndex (3,4,7), true, (49999/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [237, 244, 278, 39, 288, 12, 40], ⟨areaIndex (3,5,7), true, (61017/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [238, 245, 279, 40, 33, 12, 258], ⟨areaIndex (3,6,7), true, (183527/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [239, 246, 280, 41, 287, 8, 252], ⟨areaIndex (4,6,7), true, (105697/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,6,7), true, (105697/1000000)⟩, ⟨areaIndex (3,6,7), true, (183527/1000000)⟩, ⟨areaIndex (3,5,7), true, (61017/200000)⟩, ⟨areaIndex (3,4,7), true, (49999/125000)⟩, ⟨areaIndex (2,6,7), true, (94701/500000)⟩, ⟨areaIndex (2,5,7), true, (118493/500000)⟩, ⟨areaIndex (1,6,9), true, (177877/1000000)⟩, ⟨areaIndex (5,6,9), true, (56103/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [239, 9, 18, 274, 48, 267], ⟨areaIndex (3,4,6), true, (46629/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [200, 249, 5, 42, 205, 41, 254], ⟨areaIndex (4,7,9), true, (33589/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [238, 11, 16, 1, 298, 27, 295], ⟨areaIndex (0,2,6), true, (13877/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [239, 42, 264, 6, 299, 28, 296], ⟨areaIndex (0,2,7), true, (15717/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [240, 43, 265, 7, 31, 279], ⟨areaIndex (2,1,7), true, (100309/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 253, 6, 266, 16, 26], ⟨areaIndex (0,1,7), true, (111117/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 254, 7, 267, 273, 15], ⟨areaIndex (4,1,7), true, (138181/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 255, 8, 268, 22, 15], ⟨areaIndex (5,1,7), true, (56579/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (5,1,7), true, (56579/500000)⟩, ⟨areaIndex (4,1,7), true, (138181/1000000)⟩, ⟨areaIndex (0,1,7), true, (111117/1000000)⟩, ⟨areaIndex (2,1,7), true, (100309/1000000)⟩, ⟨areaIndex (0,2,7), true, (15717/125000)⟩, ⟨areaIndex (0,2,6), true, (13877/62500)⟩, ⟨areaIndex (4,7,9), true, (33589/250000)⟩, ⟨areaIndex (3,4,6), true, (46629/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 256, 9, 269, 51, 258, 15], ⟨areaIndex (5,7,9), true, (55807/500000)⟩⟩, ⟨.polynomial 32, [6, 297, 283], ⟨areaIndex (0,2,4), true, (12751/31250)⟩⟩, ⟨.polynomial 33, [45, 298, 9], ⟨areaIndex (0,3,4), true, (427571/1000000)⟩⟩, ⟨.polynomial 34, [48, 5, 4], ⟨areaIndex (0,4,1), true, (443741/1000000)⟩⟩, ⟨.polynomial 35, [43, 6, 4], ⟨areaIndex (0,5,1), true, (36333/100000)⟩⟩, ⟨.polynomial 36, [7, 45, 261], ⟨areaIndex (0,1,6), true, (16703/50000)⟩⟩, ⟨.polynomial 56, [8, 295, 261], ⟨areaIndex (0,1,9), true, (297117/1000000)⟩⟩, ⟨.polynomial 37, [20, 10, 7], ⟨areaIndex (2,5,1), true, (450453/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,1), true, (450453/1000000)⟩, ⟨areaIndex (0,1,9), true, (297117/1000000)⟩, ⟨areaIndex (0,1,6), true, (16703/50000)⟩, ⟨areaIndex (0,5,1), true, (36333/100000)⟩, ⟨areaIndex (0,4,1), true, (443741/1000000)⟩, ⟨areaIndex (0,3,4), true, (427571/1000000)⟩, ⟨areaIndex (0,2,4), true, (12751/31250)⟩, ⟨areaIndex (5,7,9), true, (55807/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [11, 45, 263], ⟨areaIndex (2,1,9), true, (69429/200000)⟩⟩, ⟨.polynomial 57, [19, 278, 9], ⟨areaIndex (3,5,1), true, (511243/1000000)⟩⟩, ⟨.polynomial 39, [279, 19, 266], ⟨areaIndex (3,1,6), true, (369527/1000000)⟩⟩, ⟨.polynomial 58, [9, 3, 312, 295, 258], ⟨areaIndex (0,2,5), true, (113373/500000)⟩⟩, ⟨.polynomial 5, [47, 285, 298, 287, 253], ⟨areaIndex (2,3,4), true, (2333/20000)⟩⟩, ⟨.polynomial 6, [9, 295, 309, 296, 267], ⟨areaIndex (4,1,6), true, (153347/1000000)⟩⟩, ⟨.polynomial 66, [1, 0, 296, 289, 261], ⟨areaIndex (3,4,6), true, (18809/200000)⟩⟩, ⟨.polynomial 41, [313, 273, 10, 279, 224], ⟨areaIndex (0,5,9), true, (31851/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,9), true, (31851/200000)⟩, ⟨areaIndex (3,4,6), true, (18809/200000)⟩, ⟨areaIndex (4,1,6), true, (153347/1000000)⟩, ⟨areaIndex (2,3,4), true, (2333/20000)⟩, ⟨areaIndex (0,2,5), true, (113373/500000)⟩, ⟨areaIndex (3,1,6), true, (369527/1000000)⟩, ⟨areaIndex (3,5,1), true, (511243/1000000)⟩, ⟨areaIndex (2,1,9), true, (69429/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [300, 274, 8, 280, 225], ⟨areaIndex (2,5,9), true, (185733/1000000)⟩⟩, ⟨.polynomial 43, [293, 275, 7, 281, 226], ⟨areaIndex (3,5,9), true, (192913/1000000)⟩⟩, ⟨.polynomial 59, [37, 274, 12, 287, 36], ⟨areaIndex (0,1,7), true, (56119/500000)⟩⟩, ⟨.polynomial 67, [54, 20, 302, 288, 263], ⟨areaIndex (2,1,7), true, (25167/250000)⟩⟩, ⟨.polynomial 8, [303, 278, 11, 287, 266], ⟨areaIndex (4,1,9), true, (63989/500000)⟩⟩, ⟨.polynomial 44, [296, 277, 290, 7, 39], ⟨areaIndex (4,1,7), true, (34593/250000)⟩⟩, ⟨.polynomial 60, [12, 278, 291, 38, 40], ⟨areaIndex (5,1,7), true, (115351/1000000)⟩⟩, ⟨.polynomial 12, [306, 312, 2, 27, 235, 4, 268], ⟨areaIndex (0,4,7), true, (199277/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,7), true, (199277/1000000)⟩, ⟨areaIndex (5,1,7), true, (115351/1000000)⟩, ⟨areaIndex (4,1,7), true, (34593/250000)⟩, ⟨areaIndex (4,1,9), true, (63989/500000)⟩, ⟨areaIndex (2,1,7), true, (25167/250000)⟩, ⟨areaIndex (0,1,7), true, (56119/500000)⟩, ⟨areaIndex (3,5,9), true, (192913/1000000)⟩, ⟨areaIndex (2,5,9), true, (185733/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [13, 313, 280, 66, 293, 44, 272], ⟨areaIndex (3,6,7), true, (188419/1000000)⟩⟩, ⟨.polynomial 46, [44, 307, 14, 23, 19, 12, 272], ⟨areaIndex (0,3,6), true, (50793/200000)⟩⟩, ⟨.polynomial 61, [45, 238, 47, 24, 19, 13, 273], ⟨areaIndex (0,3,9), true, (340543/1000000)⟩⟩, ⟨.polynomial 47, [25, 16, 309, 46, 323, 62, 271], ⟨areaIndex (0,2,6), true, (2277/10000)⟩⟩, ⟨.polynomial 48, [324, 297, 36, 47, 4, 17, 272], ⟨areaIndex (0,6,7), true, (853/6250)⟩⟩, ⟨.polynomial 49, [28, 48, 318, 19, 13, 298, 269], ⟨areaIndex (0,5,7), true, (18439/125000)⟩⟩, ⟨.polynomial 50, [17, 44, 313, 298, 65, 291, 274], ⟨areaIndex (2,6,9), true, (115503/1000000)⟩⟩, ⟨.polynomial 18, [29, 286, 314, 320, 332, 37, 65], ⟨areaIndex (2,7,9), true, (158143/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,7,9), true, (158143/1000000)⟩, ⟨areaIndex (2,6,9), true, (115503/1000000)⟩, ⟨areaIndex (0,5,7), true, (18439/125000)⟩, ⟨areaIndex (0,6,7), true, (853/6250)⟩, ⟨areaIndex (0,2,6), true, (2277/10000)⟩, ⟨areaIndex (0,3,9), true, (340543/1000000)⟩, ⟨areaIndex (0,3,6), true, (50793/200000)⟩, ⟨areaIndex (3,6,7), true, (188419/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 51, [29, 287, 307, 321, 51, 38, 66], ⟨areaIndex (3,7,9), true, (208733/1000000)⟩⟩, ⟨.polynomial 52, [337, 241, 52], ⟨areaIndex (2,3,1), true, (789/4000)⟩⟩, ⟨.polynomial 62, [242, 30, 281], ⟨areaIndex (0,2,4), false, (340877/500000)⟩⟩, ⟨.polynomial 62, [33, 243, 282], ⟨areaIndex (0,4,1), false, (717463/1000000)⟩⟩, ⟨.polynomial 19, [8, 332, 318], ⟨areaIndex (0,2,4), true, (4137/10000)⟩⟩, ⟨.polynomial 20, [11, 333, 22], ⟨areaIndex (0,3,4), true, (44101/100000)⟩⟩, ⟨.polynomial 21, [14, 19, 16], ⟨areaIndex (0,4,1), true, (449887/1000000)⟩⟩, ⟨.polynomial 53, [9, 20, 16], ⟨areaIndex (0,5,1), true, (375101/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,5,1), true, (375101/1000000)⟩, ⟨areaIndex (0,4,1), true, (449887/1000000)⟩, ⟨areaIndex (0,3,4), true, (44101/100000)⟩, ⟨areaIndex (0,2,4), true, (4137/10000)⟩, ⟨areaIndex (0,4,1), false, (717463/1000000)⟩, ⟨areaIndex (0,2,4), false, (340877/500000)⟩, ⟨areaIndex (2,3,1), true, (789/4000)⟩, ⟨areaIndex (3,7,9), true, (208733/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [21, 11, 296], ⟨areaIndex (0,1,6), true, (170859/500000)⟩⟩, ⟨.polynomial 63, [22, 330, 296], ⟨areaIndex (0,1,9), true, (149119/500000)⟩⟩, ⟨.polynomial 22, [55, 22, 19], ⟨areaIndex (2,5,1), true, (90601/200000)⟩⟩, ⟨.polynomial 23, [23, 55, 299], ⟨areaIndex (2,1,6), true, (38307/100000)⟩⟩, ⟨.polynomial 24, [24, 12, 299], ⟨areaIndex (2,1,9), true, (351811/1000000)⟩⟩, ⟨.polynomial 68, [30, 313, 306], ⟨areaIndex (3,4,9), true, (56009/200000)⟩⟩, ⟨.polynomial 64, [56, 315, 23], ⟨areaIndex (3,5,1), true, (128359/250000)⟩⟩, ⟨.polynomial 25, [316, 22, 303], ⟨areaIndex (3,1,6), true, (374419/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,1,6), true, (374419/1000000)⟩, ⟨areaIndex (3,5,1), true, (128359/250000)⟩, ⟨areaIndex (3,4,9), true, (56009/200000)⟩, ⟨areaIndex (2,1,9), true, (351811/1000000)⟩, ⟨areaIndex (2,1,6), true, (38307/100000)⟩, ⟨areaIndex (2,5,1), true, (90601/200000)⟩, ⟨areaIndex (0,1,9), true, (149119/500000)⟩, ⟨areaIndex (0,1,6), true, (170859/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [317, 15, 303], ⟨areaIndex (3,1,9), true, (394733/1000000)⟩⟩, ⟨.polynomial 26, [8, 297], ⟨areaIndex (0,6,9), true, (39389/200000)⟩⟩, ⟨.polynomial 29, [10], ⟨areaIndex (0,3,1), true, (375101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [16, 333, 347, 23, 0, 17, 295], ⟨areaIndex (3,1,6), false, (69911/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [17, 334, 348, 24, 13, 335], ⟨areaIndex (4,1,6), true, (3901/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [18, 335, 349, 25, 13, 10, 320], ⟨areaIndex (5,1,6), true, (101387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [19, 336, 350, 26, 38, 37, 318], ⟨areaIndex (5,6,9), true, (1792/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [20, 337, 351, 27, 13, 10, 34], ⟨areaIndex (1,6,9), true, (181737/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,6,9), true, (181737/1000000)⟩, ⟨areaIndex (5,6,9), true, (1792/15625)⟩, ⟨areaIndex (5,1,6), true, (101387/500000)⟩, ⟨areaIndex (4,1,6), true, (3901/25000)⟩, ⟨areaIndex (3,1,6), false, (69911/125000)⟩, ⟨areaIndex (0,3,1), true, (375101/1000000)⟩, ⟨areaIndex (0,6,9), true, (39389/200000)⟩, ⟨areaIndex (3,1,9), true, (394733/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [305, 33, 37, 26, 352, 322, 3], ⟨areaIndex (4,6,7), true, (107089/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [305, 312, 346, 38, 45, 14, 40], ⟨areaIndex (2,5,7), true, (62971/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [306, 313, 347, 39, 30, 14, 27], ⟨areaIndex (2,6,7), true, (3078/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [307, 314, 348, 40, 21, 334, 13], ⟨areaIndex (3,4,7), true, (40341/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [308, 315, 349, 41, 359, 13, 42], ⟨areaIndex (3,5,7), true, (155683/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [308, 8, 17, 343, 48, 336], ⟨areaIndex (3,4,6), true, (94403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [306, 9, 14, 0, 366, 25, 363], ⟨areaIndex (0,2,6), true, (45999/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [307, 41, 332, 3, 367, 26, 364], ⟨areaIndex (0,2,7), true, (127027/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,2,7), true, (127027/1000000)⟩, ⟨areaIndex (0,2,6), true, (45999/200000)⟩, ⟨areaIndex (3,4,6), true, (94403/1000000)⟩, ⟨areaIndex (3,5,7), true, (155683/500000)⟩, ⟨areaIndex (3,4,7), true, (40341/100000)⟩, ⟨areaIndex (2,6,7), true, (3078/15625)⟩, ⟨areaIndex (2,5,7), true, (62971/250000)⟩, ⟨areaIndex (4,6,7), true, (107089/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [308, 42, 333, 4, 30, 347], ⟨areaIndex (2,1,7), true, (13097/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 321, 40, 334, 14, 24], ⟨areaIndex (0,1,7), true, (59597/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 322, 41, 335, 341, 13], ⟨areaIndex (4,1,7), true, (141347/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 323, 42, 336, 21, 46, 328], ⟨areaIndex (4,7,9), true, (67943/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 324, 43, 337, 21, 14], ⟨areaIndex (5,1,7), true, (119093/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 325, 44, 338, 51, 327, 14], ⟨areaIndex (5,7,9), true, (5661/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [18, 326, 45, 339, 21, 14], ⟨areaIndex (1,7,9), true, (95857/1000000)⟩⟩, ⟨.polynomial 32, [8, 367, 353], ⟨areaIndex (0,2,4), true, (83199/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,2,4), true, (83199/200000)⟩, ⟨areaIndex (1,7,9), true, (95857/1000000)⟩, ⟨areaIndex (5,7,9), true, (5661/50000)⟩, ⟨areaIndex (5,1,7), true, (119093/1000000)⟩, ⟨areaIndex (4,7,9), true, (67943/500000)⟩, ⟨areaIndex (4,1,7), true, (141347/1000000)⟩, ⟨areaIndex (0,1,7), true, (59597/500000)⟩, ⟨areaIndex (2,1,7), true, (13097/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [46, 368, 10], ⟨areaIndex (0,3,4), true, (55171/125000)⟩⟩, ⟨.polynomial 34, [49, 7, 6], ⟨areaIndex (0,4,1), true, (229909/500000)⟩⟩, ⟨.polynomial 35, [44, 8, 5], ⟨areaIndex (0,5,1), true, (385799/1000000)⟩⟩, ⟨.polynomial 36, [9, 46, 331], ⟨areaIndex (0,1,6), true, (174337/500000)⟩⟩, ⟨.polynomial 56, [10, 365, 5], ⟨areaIndex (0,1,9), true, (308051/1000000)⟩⟩, ⟨.polynomial 37, [19, 12, 8], ⟨areaIndex (2,5,1), true, (475753/1000000)⟩⟩, ⟨.polynomial 65, [13, 46, 7], ⟨areaIndex (2,1,9), true, (44847/125000)⟩⟩, ⟨.polynomial 57, [18, 348, 10], ⟨areaIndex (3,5,1), true, (523459/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,5,1), true, (523459/1000000)⟩, ⟨areaIndex (2,1,9), true, (44847/125000)⟩, ⟨areaIndex (2,5,1), true, (475753/1000000)⟩, ⟨areaIndex (0,1,9), true, (308051/1000000)⟩, ⟨areaIndex (0,1,6), true, (174337/500000)⟩, ⟨areaIndex (0,5,1), true, (385799/1000000)⟩, ⟨areaIndex (0,4,1), true, (229909/500000)⟩, ⟨areaIndex (0,3,4), true, (55171/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 69, [349, 47, 9], ⟨areaIndex (3,1,9), true, (39759/100000)⟩⟩, ⟨.polynomial 70, [9, 6, 382, 379, 45], ⟨areaIndex (0,2,5), true, (122259/500000)⟩⟩, ⟨.polynomial 5, [48, 355, 368, 357, 323], ⟨areaIndex (2,3,4), true, (961/8000)⟩⟩, ⟨.polynomial 6, [9, 365, 379, 366, 48], ⟨areaIndex (4,1,6), true, (31479/200000)⟩⟩, ⟨.polynomial 66, [1, 0, 366, 359, 331], ⟨areaIndex (3,4,6), true, (95207/1000000)⟩⟩, ⟨.polynomial 41, [383, 343, 10, 349, 294], ⟨areaIndex (0,5,9), true, (166083/1000000)⟩⟩, ⟨.polynomial 42, [370, 344, 8, 350, 295], ⟨areaIndex (2,5,9), true, (96711/500000)⟩⟩, ⟨.polynomial 43, [363, 345, 7, 351, 296], ⟨areaIndex (3,5,9), true, (98313/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,5,9), true, (98313/500000)⟩, ⟨areaIndex (2,5,9), true, (96711/500000)⟩, ⟨areaIndex (0,5,9), true, (166083/1000000)⟩, ⟨areaIndex (3,4,6), true, (95207/1000000)⟩, ⟨areaIndex (4,1,6), true, (31479/200000)⟩, ⟨areaIndex (2,3,4), true, (961/8000)⟩, ⟨areaIndex (0,2,5), true, (122259/500000)⟩, ⟨areaIndex (3,1,9), true, (39759/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [37, 344, 12, 357, 36], ⟨areaIndex (0,1,7), true, (120351/1000000)⟩⟩, ⟨.polynomial 67, [55, 22, 372, 358, 333], ⟨areaIndex (2,1,7), true, (21089/200000)⟩⟩, ⟨.polynomial 8, [373, 348, 11, 357, 336], ⟨areaIndex (4,1,9), true, (12969/100000)⟩⟩, ⟨.polynomial 44, [366, 347, 360, 7, 39], ⟨areaIndex (4,1,7), true, (35393/250000)⟩⟩, ⟨.polynomial 60, [12, 348, 361, 38, 40], ⟨areaIndex (5,1,7), true, (3019/25000)⟩⟩, ⟨.polynomial 71, [362, 37, 12, 349, 41], ⟨areaIndex (1,7,9), true, (24083/250000)⟩⟩, ⟨.polynomial 12, [377, 383, 3, 30, 306, 5, 339], ⟨areaIndex (0,4,7), true, (204221/1000000)⟩⟩, ⟨.polynomial 14, [47, 384, 351, 68, 364, 45, 343], ⟨areaIndex (3,6,7), true, (48919/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,6,7), true, (48919/250000)⟩, ⟨areaIndex (0,4,7), true, (204221/1000000)⟩, ⟨areaIndex (1,7,9), true, (24083/250000)⟩, ⟨areaIndex (5,1,7), true, (3019/25000)⟩, ⟨areaIndex (4,1,7), true, (35393/250000)⟩, ⟨areaIndex (4,1,9), true, (12969/100000)⟩, ⟨areaIndex (2,1,7), true, (21089/200000)⟩, ⟨areaIndex (0,1,7), true, (120351/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [45, 378, 48, 24, 20, 13, 343], ⟨areaIndex (0,3,6), true, (26529/100000)⟩⟩, ⟨.polynomial 61, [46, 309, 16, 25, 20, 14, 344], ⟨areaIndex (0,3,9), true, (22551/62500)⟩⟩, ⟨.polynomial 47, [26, 50, 380, 47, 394, 64, 342], ⟨areaIndex (0,2,6), true, (7451/31250)⟩⟩, ⟨.polynomial 72, [397, 51, 365, 48, 395, 19, 343], ⟨areaIndex (0,5,6), true, (20497/125000)⟩⟩, ⟨.polynomial 48, [396, 369, 43, 49, 5, 52, 344], ⟨areaIndex (0,6,7), true, (28587/200000)⟩⟩, ⟨.polynomial 49, [31, 50, 390, 21, 15, 370, 341], ⟨areaIndex (0,5,7), true, (154487/1000000)⟩⟩, ⟨.polynomial 50, [19, 46, 385, 370, 68, 363, 346], ⟨areaIndex (2,6,9), true, (119473/1000000)⟩⟩, ⟨.polynomial 18, [31, 9, 386, 392, 404, 35, 67], ⟨areaIndex (2,7,9), true, (163427/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,7,9), true, (163427/1000000)⟩, ⟨areaIndex (2,6,9), true, (119473/1000000)⟩, ⟨areaIndex (0,5,7), true, (154487/1000000)⟩, ⟨areaIndex (0,6,7), true, (28587/200000)⟩, ⟨areaIndex (0,5,6), true, (20497/125000)⟩, ⟨areaIndex (0,2,6), true, (7451/31250)⟩, ⟨areaIndex (0,3,9), true, (22551/62500)⟩, ⟨areaIndex (0,3,6), true, (26529/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [31, 10, 379, 393, 53, 36, 68], ⟨areaIndex (3,7,9), true, (220263/1000000)⟩⟩, ⟨.polynomial 52, [409, 313, 54], ⟨areaIndex (2,3,1), true, (219101/1000000)⟩⟩, ⟨.polynomial 62, [314, 32, 353], ⟨areaIndex (0,2,4), false, (665677/1000000)⟩⟩, ⟨.polynomial 62, [35, 315, 354], ⟨areaIndex (0,4,1), false, (1419/2000)⟩⟩, ⟨.polynomial 19, [9, 404, 390], ⟨areaIndex (0,2,4), true, (26527/62500)⟩⟩, ⟨.polynomial 20, [12, 405, 24], ⟨areaIndex (0,3,4), true, (453497/1000000)⟩⟩, ⟨.polynomial 21, [15, 21, 18], ⟨areaIndex (0,4,1), true, (14567/31250)⟩⟩, ⟨.polynomial 53, [9, 22, 18], ⟨areaIndex (0,5,1), true, (197799/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,5,1), true, (197799/500000)⟩, ⟨areaIndex (0,4,1), true, (14567/31250)⟩, ⟨areaIndex (0,3,4), true, (453497/1000000)⟩, ⟨areaIndex (0,2,4), true, (26527/62500)⟩, ⟨areaIndex (0,4,1), false, (1419/2000)⟩, ⟨areaIndex (0,2,4), false, (665677/1000000)⟩, ⟨areaIndex (2,3,1), true, (219101/1000000)⟩, ⟨areaIndex (3,7,9), true, (220263/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [23, 11, 368], ⟨areaIndex (0,1,6), true, (178143/500000)⟩⟩, ⟨.polynomial 63, [24, 402, 19], ⟨areaIndex (0,1,9), true, (309683/1000000)⟩⟩, ⟨.polynomial 73, [396, 11, 375], ⟨areaIndex (2,4,9), true, (305473/1000000)⟩⟩, ⟨.polynomial 22, [57, 25, 22], ⟨areaIndex (2,5,1), true, (478089/1000000)⟩⟩, ⟨.polynomial 23, [26, 57, 372], ⟨areaIndex (2,1,6), true, (395437/1000000)⟩⟩, ⟨.polynomial 24, [27, 13, 23], ⟨areaIndex (2,1,9), true, (91301/250000)⟩⟩, ⟨.polynomial 68, [33, 386, 379], ⟨areaIndex (3,4,9), true, (281207/1000000)⟩⟩, ⟨.polynomial 64, [58, 388, 26], ⟨areaIndex (3,5,1), true, (262563/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,5,1), true, (262563/500000)⟩, ⟨areaIndex (3,4,9), true, (281207/1000000)⟩, ⟨areaIndex (2,1,9), true, (91301/250000)⟩, ⟨areaIndex (2,1,6), true, (395437/1000000)⟩, ⟨areaIndex (2,5,1), true, (478089/1000000)⟩, ⟨areaIndex (2,4,9), true, (305473/1000000)⟩, ⟨areaIndex (0,1,9), true, (309683/1000000)⟩, ⟨areaIndex (0,1,6), true, (178143/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 25, [389, 24, 376], ⟨areaIndex (3,1,6), true, (95419/250000)⟩⟩, ⟨.polynomial 55, [390, 16, 27], ⟨areaIndex (3,1,9), true, (81919/200000)⟩⟩, ⟨.polynomial 26, [9, 370], ⟨areaIndex (0,6,9), true, (205341/1000000)⟩⟩, ⟨.polynomial 29, [11], ⟨areaIndex (0,3,1), true, (197799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [17, 406, 420, 25, 0, 18, 368], ⟨areaIndex (3,1,6), false, (545711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [18, 407, 421, 26, 14, 408], ⟨areaIndex (4,1,6), true, (1013/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [19, 408, 422, 27, 14, 10, 393], ⟨areaIndex (5,1,6), true, (211057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [20, 409, 423, 28, 41, 40, 391], ⟨areaIndex (5,6,9), true, (117239/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,6,9), true, (117239/1000000)⟩, ⟨areaIndex (5,1,6), true, (211057/1000000)⟩, ⟨areaIndex (4,1,6), true, (1013/6250)⟩, ⟨areaIndex (3,1,6), false, (545711/1000000)⟩, ⟨areaIndex (0,3,1), true, (197799/500000)⟩, ⟨areaIndex (0,6,9), true, (205341/1000000)⟩, ⟨areaIndex (3,1,9), true, (81919/200000)⟩, ⟨areaIndex (3,1,6), true, (95419/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [21, 410, 424, 29, 14, 10, 37], ⟨areaIndex (1,6,9), true, (187739/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [377, 35, 418, 40, 47, 13, 42], ⟨areaIndex (2,5,7), true, (132931/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [378, 36, 419, 41, 31, 13, 27], ⟨areaIndex (2,6,7), true, (205129/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [379, 37, 420, 42, 21, 406, 12], ⟨areaIndex (3,4,7), true, (204039/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [380, 38, 421, 43, 431, 12, 44], ⟨areaIndex (3,5,7), true, (158873/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [381, 39, 422, 44, 33, 6, 5], ⟨areaIndex (5,6,7), true, (73879/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [381, 8, 17, 416, 51, 409], ⟨areaIndex (3,4,6), true, (95849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [379, 43, 404, 3, 439, 26, 436], ⟨areaIndex (0,2,7), true, (64083/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,2,7), true, (64083/500000)⟩, ⟨areaIndex (3,4,6), true, (95849/1000000)⟩, ⟨areaIndex (5,6,7), true, (73879/500000)⟩, ⟨areaIndex (3,5,7), true, (158873/500000)⟩, ⟨areaIndex (3,4,7), true, (204039/500000)⟩, ⟨areaIndex (2,6,7), true, (205129/1000000)⟩, ⟨areaIndex (2,5,7), true, (132931/500000)⟩, ⟨areaIndex (1,6,9), true, (187739/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [380, 44, 405, 4, 30, 419], ⟨areaIndex (2,1,7), true, (4361/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 393, 41, 406, 13, 24], ⟨areaIndex (0,1,7), true, (25627/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 394, 42, 407, 413, 12], ⟨areaIndex (4,1,7), true, (145893/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [14, 395, 43, 408, 20, 48, 400], ⟨areaIndex (4,7,9), true, (13823/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 396, 44, 409, 20, 13], ⟨areaIndex (5,1,7), true, (6273/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 397, 45, 410, 53, 399, 13], ⟨areaIndex (5,7,9), true, (11479/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [17, 398, 46, 411, 20, 13], ⟨areaIndex (1,7,9), true, (101797/1000000)⟩⟩, ⟨.polynomial 33, [46, 439, 8], ⟨areaIndex (0,3,4), true, (454139/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,3,4), true, (454139/1000000)⟩, ⟨areaIndex (1,7,9), true, (101797/1000000)⟩, ⟨areaIndex (5,7,9), true, (11479/100000)⟩, ⟨areaIndex (5,1,7), true, (6273/50000)⟩, ⟨areaIndex (4,7,9), true, (13823/100000)⟩, ⟨areaIndex (4,1,7), true, (145893/1000000)⟩, ⟨areaIndex (0,1,7), true, (25627/200000)⟩, ⟨areaIndex (2,1,7), true, (4361/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [49, 6, 5], ⟨areaIndex (0,4,1), true, (478249/1000000)⟩⟩, ⟨.polynomial 35, [43, 7, 4], ⟨areaIndex (0,5,1), true, (204041/500000)⟩⟩, ⟨.polynomial 36, [8, 45, 402], ⟨areaIndex (0,1,6), true, (36407/100000)⟩⟩, ⟨.polynomial 37, [17, 10, 6], ⟨areaIndex (2,5,1), true, (500347/1000000)⟩⟩, ⟨.polynomial 57, [15, 417, 7], ⟨areaIndex (3,5,1), true, (268103/500000)⟩⟩, ⟨.polynomial 69, [418, 44, 6], ⟨areaIndex (3,1,9), true, (20753/50000)⟩⟩, ⟨.polynomial 70, [41, 4, 451, 448, 42], ⟨areaIndex (0,2,5), true, (13259/50000)⟩⟩, ⟨.polynomial 5, [45, 424, 437, 426, 392], ⟨areaIndex (2,3,4), true, (12307/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,3,4), true, (12307/100000)⟩, ⟨areaIndex (0,2,5), true, (13259/50000)⟩, ⟨areaIndex (3,1,9), true, (20753/50000)⟩, ⟨areaIndex (3,5,1), true, (268103/500000)⟩, ⟨areaIndex (2,5,1), true, (500347/1000000)⟩, ⟨areaIndex (0,1,6), true, (36407/100000)⟩, ⟨areaIndex (0,5,1), true, (204041/500000)⟩, ⟨areaIndex (0,4,1), true, (478249/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 6, [7, 434, 448, 435, 45], ⟨areaIndex (4,1,6), true, (163771/1000000)⟩⟩, ⟨.polynomial 66, [1, 0, 435, 428, 400], ⟨areaIndex (3,4,6), true, (96631/1000000)⟩⟩, ⟨.polynomial 41, [452, 412, 8, 418, 363], ⟨areaIndex (0,5,9), true, (21607/125000)⟩⟩, ⟨.polynomial 42, [439, 413, 7, 419, 364], ⟨areaIndex (2,5,9), true, (200897/1000000)⟩⟩, ⟨.polynomial 43, [432, 414, 7, 420, 365], ⟨areaIndex (3,5,9), true, (401/2000)⟩⟩, ⟨.polynomial 59, [33, 413, 10, 426, 32], ⟨areaIndex (0,1,7), true, (64731/500000)⟩⟩, ⟨.polynomial 67, [52, 19, 441, 427, 402], ⟨areaIndex (2,1,7), true, (55053/500000)⟩⟩, ⟨.polynomial 74, [434, 417, 9, 426, 401], ⟨areaIndex (4,1,9), true, (66061/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (4,1,9), true, (66061/500000)⟩, ⟨areaIndex (2,1,7), true, (55053/500000)⟩, ⟨areaIndex (0,1,7), true, (64731/500000)⟩, ⟨areaIndex (3,5,9), true, (401/2000)⟩, ⟨areaIndex (2,5,9), true, (200897/1000000)⟩, ⟨areaIndex (0,5,9), true, (21607/125000)⟩, ⟨areaIndex (3,4,6), true, (96631/1000000)⟩, ⟨areaIndex (4,1,6), true, (163771/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 44, [435, 416, 429, 7, 35], ⟨areaIndex (4,1,7), true, (146181/1000000)⟩⟩, ⟨.polynomial 60, [12, 417, 430, 34, 36], ⟨areaIndex (5,1,7), true, (31837/250000)⟩⟩, ⟨.polynomial 71, [431, 33, 12, 418, 37], ⟨areaIndex (1,7,9), true, (12841/125000)⟩⟩, ⟨.polynomial 12, [446, 452, 3, 27, 48, 5, 408], ⟨areaIndex (0,4,7), true, (210261/1000000)⟩⟩, ⟨.polynomial 14, [43, 453, 420, 66, 433, 41, 412], ⟨areaIndex (3,6,7), true, (40677/200000)⟩⟩, ⟨.polynomial 46, [41, 447, 44, 56, 18, 13, 412], ⟨areaIndex (0,3,6), true, (69479/250000)⟩⟩, ⟨.polynomial 47, [57, 45, 448, 42, 462, 60, 410], ⟨areaIndex (0,2,6), true, (62511/250000)⟩⟩, ⟨.polynomial 72, [465, 46, 433, 43, 463, 18, 411], ⟨areaIndex (0,5,6), true, (168833/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,5,6), true, (168833/1000000)⟩, ⟨areaIndex (0,2,6), true, (62511/250000)⟩, ⟨areaIndex (0,3,6), true, (69479/250000)⟩, ⟨areaIndex (3,6,7), true, (40677/200000)⟩, ⟨areaIndex (0,4,7), true, (210261/1000000)⟩, ⟨areaIndex (1,7,9), true, (12841/125000)⟩, ⟨areaIndex (5,1,7), true, (31837/250000)⟩, ⟨areaIndex (4,1,7), true, (146181/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 75, [0, 437, 34, 44, 66, 47, 410], ⟨areaIndex (0,6,7), true, (243/1600)⟩⟩, ⟨.polynomial 49, [27, 45, 458, 20, 14, 438, 409], ⟨areaIndex (0,5,7), true, (161381/1000000)⟩⟩, ⟨.polynomial 50, [18, 41, 453, 438, 64, 431, 414], ⟨areaIndex (2,6,9), true, (30811/250000)⟩⟩, ⟨.polynomial 18, [62, 8, 454, 460, 472, 31, 63], ⟨areaIndex (2,7,9), true, (8527/50000)⟩⟩, ⟨.polynomial 51, [28, 9, 447, 461, 48, 32, 64], ⟨areaIndex (3,7,9), true, (58449/250000)⟩⟩, ⟨.polynomial 52, [477, 381, 49], ⟨areaIndex (2,3,1), true, (119799/500000)⟩⟩, ⟨.polynomial 62, [382, 29, 421], ⟨areaIndex (0,2,4), false, (323623/500000)⟩⟩, ⟨.polynomial 62, [66, 383, 422], ⟨areaIndex (0,4,1), false, (701063/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,4,1), false, (701063/1000000)⟩, ⟨areaIndex (0,2,4), false, (323623/500000)⟩, ⟨areaIndex (2,3,1), true, (119799/500000)⟩, ⟨areaIndex (3,7,9), true, (58449/250000)⟩, ⟨areaIndex (2,7,9), true, (8527/50000)⟩, ⟨areaIndex (2,6,9), true, (30811/250000)⟩, ⟨areaIndex (0,5,7), true, (161381/1000000)⟩, ⟨areaIndex (0,6,7), true, (243/1600)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 19, [9, 472, 458], ⟨areaIndex (0,2,4), true, (109011/250000)⟩⟩, ⟨.polynomial 20, [11, 473, 23], ⟨areaIndex (0,3,4), true, (467547/1000000)⟩⟩, ⟨.polynomial 21, [14, 20, 17], ⟨areaIndex (0,4,1), true, (30369/62500)⟩⟩, ⟨.polynomial 53, [9, 21, 17], ⟨areaIndex (0,5,1), true, (418191/1000000)⟩⟩, ⟨.polynomial 54, [22, 11, 436], ⟨areaIndex (0,1,6), true, (374337/1000000)⟩⟩, ⟨.polynomial 63, [23, 470, 18], ⟨areaIndex (0,1,9), true, (32519/100000)⟩⟩, ⟨.polynomial 73, [464, 11, 443], ⟨areaIndex (2,4,9), true, (77311/250000)⟩⟩, ⟨.polynomial 22, [53, 24, 21], ⟨areaIndex (2,5,1), true, (125829/250000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,5,1), true, (125829/250000)⟩, ⟨areaIndex (2,4,9), true, (77311/250000)⟩, ⟨areaIndex (0,1,9), true, (32519/100000)⟩, ⟨areaIndex (0,1,6), true, (374337/1000000)⟩, ⟨areaIndex (0,5,1), true, (418191/1000000)⟩, ⟨areaIndex (0,4,1), true, (30369/62500)⟩, ⟨areaIndex (0,3,4), true, (467547/1000000)⟩, ⟨areaIndex (0,2,4), true, (109011/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 23, [25, 53, 440], ⟨areaIndex (2,1,6), true, (81647/200000)⟩⟩, ⟨.polynomial 24, [26, 13, 22], ⟨areaIndex (2,1,9), true, (191687/500000)⟩⟩, ⟨.polynomial 68, [32, 454, 447], ⟨areaIndex (3,4,9), true, (282631/1000000)⟩⟩, ⟨.polynomial 64, [54, 456, 25], ⟨areaIndex (3,5,1), true, (269047/500000)⟩⟩, ⟨.polynomial 25, [457, 23, 444], ⟨areaIndex (3,1,6), true, (77877/200000)⟩⟩, ⟨.polynomial 55, [458, 16, 26], ⟨areaIndex (3,1,9), true, (107381/250000)⟩⟩, ⟨.polynomial 76, [11, 438], ⟨areaIndex (0,4,9), true, (70011/250000)⟩⟩, ⟨.polynomial 29, [11], ⟨areaIndex (0,3,1), true, (418191/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,3,1), true, (418191/1000000)⟩, ⟨areaIndex (0,4,9), true, (70011/250000)⟩, ⟨areaIndex (3,1,9), true, (107381/250000)⟩, ⟨areaIndex (3,1,6), true, (77877/200000)⟩, ⟨areaIndex (3,5,1), true, (269047/500000)⟩, ⟨areaIndex (3,4,9), true, (282631/1000000)⟩, ⟨areaIndex (2,1,9), true, (191687/500000)⟩, ⟨areaIndex (2,1,6), true, (81647/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [17, 474, 488, 25, 400, 16], ⟨areaIndex (0,1,6), false, (33461/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [18, 475, 489, 26, 1, 19, 437], ⟨areaIndex (3,1,6), false, (5301/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [19, 476, 490, 27, 15, 477], ⟨areaIndex (4,1,6), true, (33907/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [20, 477, 491, 28, 15, 11, 462], ⟨areaIndex (5,1,6), true, (220421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [21, 478, 492, 29, 41, 40, 460], ⟨areaIndex (5,6,9), true, (119977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [22, 479, 493, 30, 15, 11, 37], ⟨areaIndex (1,6,9), true, (48991/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 1,9, true⟩, [5, 454, 29, 40, 16, 0], ⟨areaIndex (1,7,9), true, (831/8000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [447, 0, 488, 41, 48, 15, 43], ⟨areaIndex (2,5,7), true, (70299/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,5,7), true, (70299/250000)⟩, ⟨areaIndex (1,7,9), true, (831/8000)⟩, ⟨areaIndex (1,6,9), true, (48991/250000)⟩, ⟨areaIndex (5,6,9), true, (119977/1000000)⟩, ⟨areaIndex (5,1,6), true, (220421/1000000)⟩, ⟨areaIndex (4,1,6), true, (33907/200000)⟩, ⟨areaIndex (3,1,6), false, (5301/10000)⟩, ⟨areaIndex (0,1,6), false, (33461/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [448, 1, 489, 42, 33, 15, 29], ⟨areaIndex (2,6,7), true, (214787/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [449, 2, 490, 43, 23, 476, 14], ⟨areaIndex (3,4,7), true, (415221/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [450, 3, 491, 44, 501, 14, 45], ⟨areaIndex (3,5,7), true, (326607/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [451, 4, 492, 45, 501, 470, 467], ⟨areaIndex (4,5,7), true, (28941/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [452, 5, 493, 46, 36, 8, 7], ⟨areaIndex (5,6,7), true, (153239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [452, 10, 20, 487, 53, 480], ⟨areaIndex (3,4,6), true, (97441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [450, 45, 475, 4, 510, 29, 507], ⟨areaIndex (0,2,7), true, (64699/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,5, true⟩, [13, 463, 42, 476, 506, 456, 39], ⟨areaIndex (0,5,7), false, (20271/62500)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,5,7), false, (20271/62500)⟩, ⟨areaIndex (0,2,7), true, (64699/500000)⟩, ⟨areaIndex (3,4,6), true, (97441/1000000)⟩, ⟨areaIndex (5,6,7), true, (153239/1000000)⟩, ⟨areaIndex (4,5,7), true, (28941/250000)⟩, ⟨areaIndex (3,5,7), true, (326607/1000000)⟩, ⟨areaIndex (3,4,7), true, (415221/1000000)⟩, ⟨areaIndex (2,6,7), true, (214787/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 464, 43, 477, 16, 27], ⟨areaIndex (0,1,7), true, (869/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [15, 465, 44, 478, 35, 24], ⟨areaIndex (2,1,7), true, (56827/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 466, 45, 479, 485, 15], ⟨areaIndex (4,1,7), true, (151497/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [17, 467, 46, 480, 24, 51, 472], ⟨areaIndex (4,7,9), true, (70639/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 468, 47, 481, 24, 16], ⟨areaIndex (5,1,7), true, (8317/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [19, 469, 48, 482, 56, 471, 16], ⟨areaIndex (5,7,9), true, (7287/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [20, 470, 49, 483, 24, 16], ⟨areaIndex (1,7,9), true, (54867/500000)⟩⟩, ⟨.polynomial 33, [49, 511, 9], ⟨areaIndex (0,3,4), true, (468357/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,3,4), true, (468357/1000000)⟩, ⟨areaIndex (1,7,9), true, (54867/500000)⟩, ⟨areaIndex (5,7,9), true, (7287/62500)⟩, ⟨areaIndex (5,1,7), true, (8317/62500)⟩, ⟨areaIndex (4,7,9), true, (70639/500000)⟩, ⟨areaIndex (4,1,7), true, (151497/1000000)⟩, ⟨areaIndex (2,1,7), true, (56827/500000)⟩, ⟨areaIndex (0,1,7), true, (869/6250)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 34, [52, 7, 5], ⟨areaIndex (0,4,1), true, (250399/500000)⟩⟩, ⟨.polynomial 35, [47, 8, 4], ⟨areaIndex (0,5,1), true, (433493/1000000)⟩⟩, ⟨.polynomial 36, [9, 49, 474], ⟨areaIndex (0,1,6), true, (76783/200000)⟩⟩, ⟨.polynomial 56, [10, 508, 4], ⟨areaIndex (0,1,9), true, (170887/500000)⟩⟩, ⟨.polynomial 37, [20, 10, 7], ⟨areaIndex (2,5,1), true, (263961/500000)⟩⟩, ⟨.polynomial 38, [11, 20, 477], ⟨areaIndex (2,1,6), true, (421441/1000000)⟩⟩, ⟨.polynomial 65, [12, 50, 7], ⟨areaIndex (2,1,9), true, (49241/125000)⟩⟩, ⟨.polynomial 57, [20, 492, 10], ⟨areaIndex (3,5,1), true, (552679/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,5,1), true, (552679/1000000)⟩, ⟨areaIndex (2,1,9), true, (49241/125000)⟩, ⟨areaIndex (2,1,6), true, (421441/1000000)⟩, ⟨areaIndex (2,5,1), true, (263961/500000)⟩, ⟨areaIndex (0,1,9), true, (170887/500000)⟩, ⟨areaIndex (0,1,6), true, (76783/200000)⟩, ⟨areaIndex (0,5,1), true, (433493/1000000)⟩, ⟨areaIndex (0,4,1), true, (250399/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [493, 51, 9], ⟨areaIndex (3,1,9), true, (43653/100000)⟩⟩, ⟨.polynomial 70, [48, 7, 526, 523, 49], ⟨areaIndex (0,2,5), true, (58187/200000)⟩⟩, ⟨.polynomial 77, [10, 6, 34, 35, 50], ⟨areaIndex (0,3,9), true, (24711/62500)⟩⟩, ⟨.polynomial 5, [53, 500, 513, 502, 468], ⟨areaIndex (2,3,4), true, (15729/125000)⟩⟩, ⟨.polynomial 6, [11, 510, 524, 511, 53], ⟨areaIndex (4,1,6), true, (6867/40000)⟩⟩, ⟨.polynomial 66, [1, 0, 511, 504, 476], ⟨areaIndex (3,4,6), true, (49141/500000)⟩⟩, ⟨.polynomial 41, [528, 488, 12, 494, 439], ⟨areaIndex (0,5,9), true, (180579/1000000)⟩⟩, ⟨.polynomial 42, [515, 489, 10, 495, 440], ⟨areaIndex (2,5,9), true, (104639/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,9), true, (104639/500000)⟩, ⟨areaIndex (0,5,9), true, (180579/1000000)⟩, ⟨areaIndex (3,4,6), true, (49141/500000)⟩, ⟨areaIndex (4,1,6), true, (6867/40000)⟩, ⟨areaIndex (2,3,4), true, (15729/125000)⟩, ⟨areaIndex (0,3,9), true, (24711/62500)⟩, ⟨areaIndex (0,2,5), true, (58187/200000)⟩, ⟨areaIndex (3,1,9), true, (43653/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [508, 490, 8, 496, 441], ⟨areaIndex (3,5,9), true, (205507/1000000)⟩⟩, ⟨.polynomial 59, [41, 489, 14, 502, 39], ⟨areaIndex (0,1,7), true, (1759/12500)⟩⟩, ⟨.polynomial 78, [60, 490, 12, 503, 40], ⟨areaIndex (2,1,7), true, (115971/1000000)⟩⟩, ⟨.polynomial 74, [510, 493, 10, 502, 477], ⟨areaIndex (4,1,9), true, (135147/1000000)⟩⟩, ⟨.polynomial 44, [511, 492, 505, 7, 42], ⟨areaIndex (4,1,7), true, (2373/15625)⟩⟩, ⟨.polynomial 60, [13, 493, 506, 41, 43], ⟨areaIndex (5,1,7), true, (135631/1000000)⟩⟩, ⟨.polynomial 71, [507, 40, 13, 494, 44], ⟨areaIndex (1,7,9), true, (110963/1000000)⟩⟩, ⟨.polynomial 11, [3, 72, 16, 535, 56, 20, 486], ⟨areaIndex (0,6,9), true, (53951/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,6,9), true, (53951/250000)⟩, ⟨areaIndex (1,7,9), true, (110963/1000000)⟩, ⟨areaIndex (5,1,7), true, (135631/1000000)⟩, ⟨areaIndex (4,1,7), true, (2373/15625)⟩, ⟨areaIndex (4,1,9), true, (135147/1000000)⟩, ⟨areaIndex (2,1,7), true, (115971/1000000)⟩, ⟨areaIndex (0,1,7), true, (1759/12500)⟩, ⟨areaIndex (3,5,9), true, (205507/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 12, [523, 529, 4, 33, 57, 6, 485], ⟨areaIndex (0,4,7), true, (218121/1000000)⟩⟩, ⟨.polynomial 79, [508, 530, 499, 0, 505, 7, 33], ⟨areaIndex (4,1,9), true, (34577/250000)⟩⟩, ⟨.polynomial 14, [53, 531, 498, 15, 511, 2, 490], ⟨areaIndex (3,6,7), true, (2147/10000)⟩⟩, ⟨.polynomial 46, [51, 525, 54, 66, 24, 15, 490], ⟨areaIndex (0,3,6), true, (293201/1000000)⟩⟩, ⟨.polynomial 47, [67, 55, 526, 52, 540, 70, 488], ⟨areaIndex (0,2,6), true, (65877/250000)⟩⟩, ⟨.polynomial 72, [543, 56, 511, 53, 541, 21, 489], ⟨areaIndex (0,5,6), true, (21799/125000)⟩⟩, ⟨.polynomial 75, [0, 515, 41, 54, 76, 57, 488], ⟨areaIndex (0,6,7), true, (16331/100000)⟩⟩, ⟨.polynomial 49, [33, 55, 536, 23, 16, 516, 487], ⟨areaIndex (0,5,7), true, (169493/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,5,7), true, (169493/1000000)⟩, ⟨areaIndex (0,6,7), true, (16331/100000)⟩, ⟨areaIndex (0,5,6), true, (21799/125000)⟩, ⟨areaIndex (0,2,6), true, (65877/250000)⟩, ⟨areaIndex (0,3,6), true, (293201/1000000)⟩, ⟨areaIndex (3,6,7), true, (2147/10000)⟩, ⟨areaIndex (4,1,9), true, (34577/250000)⟩, ⟨areaIndex (0,4,7), true, (218121/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 80, [506, 18, 23, 514, 15, 19, 490], ⟨areaIndex (4,6,9), true, (96997/1000000)⟩⟩, ⟨.polynomial 81, [33, 11, 524, 1, 57, 45, 73], ⟨areaIndex (3,5,7), true, (6549/20000)⟩⟩, ⟨.polynomial 50, [22, 52, 533, 518, 76, 1, 494], ⟨areaIndex (2,6,9), true, (32071/250000)⟩⟩, ⟨.polynomial 18, [74, 12, 534, 540, 552, 39, 75], ⟨areaIndex (2,7,9), true, (8991/50000)⟩⟩, ⟨.polynomial 51, [36, 13, 527, 541, 60, 40, 76], ⟨areaIndex (3,7,9), true, (250467/1000000)⟩⟩, ⟨.polynomial 52, [557, 461, 61], ⟨areaIndex (2,3,1), true, (262191/1000000)⟩⟩, ⟨.polynomial 62, [462, 37, 501], ⟨areaIndex (0,2,4), false, (624697/1000000)⟩⟩, ⟨.polynomial 62, [78, 463, 502], ⟨areaIndex (0,4,1), false, (689451/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,4,1), false, (689451/1000000)⟩, ⟨areaIndex (0,2,4), false, (624697/1000000)⟩, ⟨areaIndex (2,3,1), true, (262191/1000000)⟩, ⟨areaIndex (3,7,9), true, (250467/1000000)⟩, ⟨areaIndex (2,7,9), true, (8991/50000)⟩, ⟨areaIndex (2,6,9), true, (32071/250000)⟩, ⟨areaIndex (3,5,7), true, (6549/20000)⟩, ⟨areaIndex (4,6,9), true, (96997/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 19, [11, 552, 538], ⟨areaIndex (0,2,4), true, (112377/250000)⟩⟩, ⟨.polynomial 20, [13, 553, 27], ⟨areaIndex (0,3,4), true, (484483/1000000)⟩⟩, ⟨.polynomial 21, [17, 24, 21], ⟨areaIndex (0,4,1), true, (510713/1000000)⟩⟩, ⟨.polynomial 53, [11, 25, 21], ⟨areaIndex (0,5,1), true, (111461/250000)⟩⟩, ⟨.polynomial 54, [26, 13, 516], ⟨areaIndex (0,1,6), true, (39703/100000)⟩⟩, ⟨.polynomial 63, [27, 550, 22], ⟨areaIndex (0,1,9), true, (344683/1000000)⟩⟩, ⟨.polynomial 73, [544, 11, 13], ⟨areaIndex (2,4,9), true, (318281/1000000)⟩⟩, ⟨.polynomial 22, [63, 28, 25], ⟨areaIndex (2,5,1), true, (266399/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,5,1), true, (266399/500000)⟩, ⟨areaIndex (2,4,9), true, (318281/1000000)⟩, ⟨areaIndex (0,1,9), true, (344683/1000000)⟩, ⟨areaIndex (0,1,6), true, (39703/100000)⟩, ⟨areaIndex (0,5,1), true, (111461/250000)⟩, ⟨areaIndex (0,4,1), true, (510713/1000000)⟩, ⟨areaIndex (0,3,4), true, (484483/1000000)⟩, ⟨areaIndex (0,2,4), true, (112377/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 23, [29, 63, 520], ⟨areaIndex (2,1,6), true, (211879/500000)⟩⟩, ⟨.polynomial 24, [30, 13, 26], ⟨areaIndex (2,1,9), true, (203377/500000)⟩⟩, ⟨.polynomial 68, [36, 534, 17], ⟨areaIndex (3,4,9), true, (288279/1000000)⟩⟩, ⟨.polynomial 64, [17, 536, 29], ⟨areaIndex (3,5,1), true, (556081/1000000)⟩⟩, ⟨.polynomial 25, [537, 25, 524], ⟨areaIndex (3,1,6), true, (4007/10000)⟩⟩, ⟨.polynomial 55, [538, 16, 30], ⟨areaIndex (3,1,9), true, (45443/100000)⟩⟩, ⟨.polynomial 76, [11, 518], ⟨areaIndex (0,4,9), true, (294343/1000000)⟩⟩, ⟨.polynomial 29, [11], ⟨areaIndex (0,3,1), true, (111461/250000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,3,1), true, (111461/250000)⟩, ⟨areaIndex (0,4,9), true, (294343/1000000)⟩, ⟨areaIndex (3,1,9), true, (45443/100000)⟩, ⟨areaIndex (3,1,6), true, (4007/10000)⟩, ⟨areaIndex (3,5,1), true, (556081/1000000)⟩, ⟨areaIndex (3,4,9), true, (288279/1000000)⟩, ⟨areaIndex (2,1,9), true, (203377/500000)⟩, ⟨areaIndex (2,1,6), true, (211879/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,3, true⟩, [17, 554, 568, 27, 576, 524], ⟨areaIndex (0,3,6), false, (575579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [18, 555, 569, 28, 481, 17], ⟨areaIndex (0,1,6), false, (521241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [19, 556, 570, 29, 2, 20, 518], ⟨areaIndex (3,1,6), false, (510117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [20, 557, 571, 30, 16, 558], ⟨areaIndex (4,1,6), true, (44837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [21, 558, 572, 31, 16, 12, 543], ⟨areaIndex (5,1,6), true, (9297/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [22, 559, 573, 32, 46, 45, 541], ⟨areaIndex (5,6,9), true, (30837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [23, 560, 574, 33, 16, 12, 36], ⟨areaIndex (1,6,9), true, (41799/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [528, 41, 45, 31, 575, 545, 3], ⟨areaIndex (4,6,7), true, (4607/40000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,6,7), true, (4607/40000)⟩, ⟨areaIndex (1,6,9), true, (41799/200000)⟩, ⟨areaIndex (5,6,9), true, (30837/250000)⟩, ⟨areaIndex (5,1,6), true, (9297/40000)⟩, ⟨areaIndex (4,1,6), true, (44837/250000)⟩, ⟨areaIndex (3,1,6), false, (510117/1000000)⟩, ⟨areaIndex (0,1,6), false, (521241/1000000)⟩, ⟨areaIndex (0,3,6), false, (575579/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 0,3, true⟩, [6, 536, 33, 46, 531, 7], ⟨areaIndex (0,3,7), false, (259723/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 1,9, true⟩, [7, 537, 34, 47, 19, 2], ⟨areaIndex (1,7,9), true, (117921/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [530, 0, 571, 48, 25, 565, 19], ⟨areaIndex (2,4,7), true, (217303/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [531, 1, 572, 49, 57, 19, 51], ⟨areaIndex (2,5,7), true, (60183/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [532, 2, 573, 50, 39, 19, 33], ⟨areaIndex (2,6,7), true, (114239/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [533, 3, 574, 51, 27, 560, 18], ⟨areaIndex (3,4,7), true, (428721/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [534, 4, 575, 52, 585, 18, 53], ⟨areaIndex (3,5,7), true, (170147/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [535, 5, 576, 53, 585, 554, 551], ⟨areaIndex (4,5,7), true, (117957/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,5,7), true, (117957/1000000)⟩, ⟨areaIndex (3,5,7), true, (170147/500000)⟩, ⟨areaIndex (3,4,7), true, (428721/1000000)⟩, ⟨areaIndex (2,6,7), true, (114239/500000)⟩, ⟨areaIndex (2,5,7), true, (60183/200000)⟩, ⟨areaIndex (2,4,7), true, (217303/500000)⟩, ⟨areaIndex (1,7,9), true, (117921/1000000)⟩, ⟨areaIndex (0,3,7), false, (259723/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [536, 6, 577, 54, 42, 11, 10], ⟨areaIndex (5,6,7), true, (160641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [536, 13, 24, 571, 61, 564], ⟨areaIndex (3,4,6), true, (12423/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [537, 14, 25, 572, 537], ⟨areaIndex (4,1,6), false, (359737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [535, 54, 560, 5, 595, 34, 592], ⟨areaIndex (0,2,7), true, (130827/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [17, 548, 49, 561, 34, 36, 588], ⟨areaIndex (0,4,7), false, (332781/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,5, true⟩, [18, 549, 50, 562, 592, 542, 47], ⟨areaIndex (0,5,7), false, (310173/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [19, 550, 51, 563, 22, 33], ⟨areaIndex (0,1,7), true, (30733/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [20, 551, 52, 564, 41, 30], ⟨areaIndex (2,1,7), true, (1954/15625)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,1,7), true, (1954/15625)⟩, ⟨areaIndex (0,1,7), true, (30733/200000)⟩, ⟨areaIndex (0,5,7), false, (310173/1000000)⟩, ⟨areaIndex (0,4,7), false, (332781/1000000)⟩, ⟨areaIndex (0,2,7), true, (130827/1000000)⟩, ⟨areaIndex (4,1,6), false, (359737/1000000)⟩, ⟨areaIndex (3,4,6), true, (12423/125000)⟩, ⟨areaIndex (5,6,7), true, (160641/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 552, 53, 565, 571, 20], ⟨areaIndex (4,1,7), true, (159221/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [22, 553, 54, 566, 30, 55, 48], ⟨areaIndex (4,7,9), true, (18657/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [23, 554, 55, 567, 30, 21], ⟨areaIndex (5,1,7), true, (143753/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [24, 555, 56, 568, 66, 557, 21], ⟨areaIndex (5,7,9), true, (29761/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [25, 556, 57, 569, 30, 21], ⟨areaIndex (1,7,9), true, (120949/1000000)⟩⟩, ⟨.polynomial 33, [57, 597, 11], ⟨areaIndex (0,3,4), true, (97117/200000)⟩⟩, ⟨.polynomial 34, [61, 7, 5], ⟨areaIndex (0,4,1), true, (531007/1000000)⟩⟩, ⟨.polynomial 35, [55, 8, 4], ⟨areaIndex (0,5,1), true, (466911/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,5,1), true, (466911/1000000)⟩, ⟨areaIndex (0,4,1), true, (531007/1000000)⟩, ⟨areaIndex (0,3,4), true, (97117/200000)⟩, ⟨areaIndex (1,7,9), true, (120949/1000000)⟩, ⟨areaIndex (5,7,9), true, (29761/250000)⟩, ⟨areaIndex (5,1,7), true, (143753/1000000)⟩, ⟨areaIndex (4,7,9), true, (18657/125000)⟩, ⟨areaIndex (4,1,7), true, (159221/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 36, [9, 57, 560], ⟨areaIndex (0,1,6), true, (16399/40000)⟩⟩, ⟨.polynomial 36, [31, 10, 561], ⟨areaIndex (0,6,7), false, (17161/62500)⟩⟩, ⟨.polynomial 56, [11, 595, 5], ⟨areaIndex (0,1,9), true, (183807/500000)⟩⟩, ⟨.polynomial 56, [555, 596, 6], ⟨areaIndex (0,1,7), false, (109729/500000)⟩⟩, ⟨.polynomial 56, [556, 13, 597], ⟨areaIndex (1,7,9), false, (93371/500000)⟩⟩, ⟨.polynomial 82, [26, 13, 12], ⟨areaIndex (2,4,1), true, (718883/1000000)⟩⟩, ⟨.polynomial 83, [592, 25, 30], ⟨areaIndex (2,4,7), true, (436653/1000000)⟩⟩, ⟨.polynomial 37, [27, 15, 12], ⟨areaIndex (2,5,1), true, (142431/250000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,5,1), true, (142431/250000)⟩, ⟨areaIndex (2,4,7), true, (436653/1000000)⟩, ⟨areaIndex (2,4,1), true, (718883/1000000)⟩, ⟨areaIndex (1,7,9), false, (93371/500000)⟩, ⟨areaIndex (0,1,7), false, (109729/500000)⟩, ⟨areaIndex (0,1,9), true, (183807/500000)⟩, ⟨areaIndex (0,6,7), false, (17161/62500)⟩, ⟨areaIndex (0,1,6), true, (16399/40000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 38, [16, 27, 568], ⟨areaIndex (2,1,6), true, (223267/500000)⟩⟩, ⟨.polynomial 65, [17, 61, 12], ⟨areaIndex (2,1,9), true, (17033/40000)⟩⟩, ⟨.polynomial 57, [27, 583, 15], ⟨areaIndex (3,5,1), true, (577047/1000000)⟩⟩, ⟨.polynomial 77, [13, 8, 43, 44, 59], ⟨areaIndex (0,3,9), true, (224627/500000)⟩⟩, ⟨.polynomial 5, [62, 589, 602, 591, 557], ⟨areaIndex (2,3,4), true, (128877/1000000)⟩⟩, ⟨.polynomial 6, [14, 599, 613, 7, 62], ⟨areaIndex (4,1,6), true, (186073/1000000)⟩⟩, ⟨.polynomial 84, [15, 584, 614, 585, 27], ⟨areaIndex (0,4,5), true, (84603/500000)⟩⟩, ⟨.polynomial 66, [2, 1, 601, 594, 566], ⟨areaIndex (3,4,6), true, (25249/250000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,4,6), true, (25249/250000)⟩, ⟨areaIndex (0,4,5), true, (84603/500000)⟩, ⟨areaIndex (4,1,6), true, (186073/1000000)⟩, ⟨areaIndex (2,3,4), true, (128877/1000000)⟩, ⟨areaIndex (0,3,9), true, (224627/500000)⟩, ⟨areaIndex (3,5,1), true, (577047/1000000)⟩, ⟨areaIndex (2,1,9), true, (17033/40000)⟩, ⟨areaIndex (2,1,6), true, (223267/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 41, [1, 578, 16, 584, 529], ⟨areaIndex (0,5,9), true, (193329/1000000)⟩⟩, ⟨.polynomial 42, [605, 579, 9, 585, 530], ⟨areaIndex (2,5,9), true, (110991/500000)⟩⟩, ⟨.polynomial 59, [50, 578, 17, 591, 47], ⟨areaIndex (0,1,7), true, (6241/40000)⟩⟩, ⟨.polynomial 85, [20, 581, 16, 590, 572], ⟨areaIndex (4,1,9), true, (143617/1000000)⟩⟩, ⟨.polynomial 86, [20, 580, 1, 47, 50], ⟨areaIndex (5,1,7), true, (152879/1000000)⟩⟩, ⟨.polynomial 87, [2, 46, 18, 581, 51], ⟨areaIndex (1,7,9), true, (128149/1000000)⟩⟩, ⟨.polynomial 78, [72, 582, 13, 595, 51], ⟨areaIndex (2,1,7), true, (16151/125000)⟩⟩, ⟨.polynomial 44, [602, 583, 596, 9, 52], ⟨areaIndex (4,1,7), true, (160447/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,1,7), true, (160447/1000000)⟩, ⟨areaIndex (2,1,7), true, (16151/125000)⟩, ⟨areaIndex (1,7,9), true, (128149/1000000)⟩, ⟨areaIndex (5,1,7), true, (152879/1000000)⟩, ⟨areaIndex (4,1,9), true, (143617/1000000)⟩, ⟨areaIndex (0,1,7), true, (6241/40000)⟩, ⟨areaIndex (2,5,9), true, (110991/500000)⟩, ⟨areaIndex (0,5,9), true, (193329/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 88, [5, 28, 617, 3, 19], ⟨areaIndex (0,5,7), true, (87799/500000)⟩⟩, ⟨.polynomial 11, [5, 84, 15, 625, 66, 24, 576], ⟨areaIndex (0,6,9), true, (14827/62500)⟩⟩, ⟨.polynomial 12, [20, 619, 6, 38, 67, 7, 575], ⟨areaIndex (0,4,7), true, (117537/500000)⟩⟩, ⟨.polynomial 79, [598, 620, 589, 0, 595, 8, 37], ⟨areaIndex (4,1,9), true, (30859/200000)⟩⟩, ⟨.polynomial 14, [63, 621, 588, 16, 601, 2, 580], ⟨areaIndex (3,6,7), true, (233287/1000000)⟩⟩, ⟨.polynomial 46, [61, 615, 64, 76, 28, 16, 580], ⟨areaIndex (0,3,6), true, (62617/200000)⟩⟩, ⟨.polynomial 47, [77, 65, 616, 62, 630, 80, 578], ⟨areaIndex (0,2,6), true, (280623/1000000)⟩⟩, ⟨.polynomial 72, [16, 66, 601, 63, 631, 20, 579], ⟨areaIndex (0,5,6), true, (185887/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,5,6), true, (185887/1000000)⟩, ⟨areaIndex (0,2,6), true, (280623/1000000)⟩, ⟨areaIndex (0,3,6), true, (62617/200000)⟩, ⟨areaIndex (3,6,7), true, (233287/1000000)⟩, ⟨areaIndex (4,1,9), true, (30859/200000)⟩, ⟨areaIndex (0,4,7), true, (117537/500000)⟩, ⟨areaIndex (0,6,9), true, (14827/62500)⟩, ⟨areaIndex (0,5,7), true, (87799/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 89, [38, 64, 625, 611, 65, 605, 43], ⟨areaIndex (3,1,9), true, (476171/1000000)⟩⟩, ⟨.polynomial 75, [1, 606, 48, 65, 8, 68, 579], ⟨areaIndex (0,6,7), true, (181713/1000000)⟩⟩, ⟨.polynomial 75, [2, 607, 49, 66, 9, 69, 32], ⟨areaIndex (3,5,1), true, (580059/1000000)⟩⟩, ⟨.polynomial 90, [3, 2, 61, 67, 18, 70, 581], ⟨areaIndex (0,6,9), true, (15757/62500)⟩⟩, ⟨.polynomial 49, [40, 68, 629, 1, 19, 609, 580], ⟨areaIndex (0,5,7), true, (181159/1000000)⟩⟩, ⟨.polynomial 91, [599, 623, 27, 607, 19, 23, 587], ⟨areaIndex (4,6,9), true, (53349/500000)⟩⟩, ⟨.polynomial 92, [600, 31, 28, 54, 20, 14, 588], ⟨areaIndex (4,7,9), true, (7533/50000)⟩⟩, ⟨.polynomial 50, [26, 64, 33, 611, 89, 1, 587], ⟨areaIndex (2,6,9), true, (138923/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,6,9), true, (138923/1000000)⟩, ⟨areaIndex (4,7,9), true, (7533/50000)⟩, ⟨areaIndex (4,6,9), true, (53349/500000)⟩, ⟨areaIndex (0,5,7), true, (181159/1000000)⟩, ⟨areaIndex (0,6,9), true, (15757/62500)⟩, ⟨areaIndex (3,5,1), true, (580059/1000000)⟩, ⟨areaIndex (0,6,7), true, (181713/1000000)⟩, ⟨areaIndex (3,1,9), true, (476171/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 18, [87, 18, 34, 633, 645, 1, 88], ⟨areaIndex (2,7,9), true, (200843/1000000)⟩⟩, ⟨.polynomial 51, [43, 19, 620, 634, 73, 2, 89], ⟨areaIndex (3,7,9), true, (17581/62500)⟩⟩, ⟨.polynomial 52, [650, 554, 74], ⟨areaIndex (2,3,1), true, (72461/250000)⟩⟩, ⟨.polynomial 62, [555, 44, 594], ⟨areaIndex (0,2,4), false, (74311/125000)⟩⟩, ⟨.polynomial 62, [91, 556, 595], ⟨areaIndex (0,4,1), false, (675987/1000000)⟩⟩, ⟨.polynomial 62, [92, 46, 596], ⟨areaIndex (0,2,1), true, (5201/50000)⟩⟩, ⟨.polynomial 62, [93, 558, 47], ⟨areaIndex (2,4,1), true, (146303/200000)⟩⟩, ⟨.polynomial 19, [16, 647, 633], ⟨areaIndex (0,2,4), true, (466623/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,2,4), true, (466623/1000000)⟩, ⟨areaIndex (2,4,1), true, (146303/200000)⟩, ⟨areaIndex (0,2,1), true, (5201/50000)⟩, ⟨areaIndex (0,4,1), false, (675987/1000000)⟩, ⟨areaIndex (0,2,4), false, (74311/125000)⟩, ⟨areaIndex (2,3,1), true, (72461/250000)⟩, ⟨areaIndex (3,7,9), true, (17581/62500)⟩, ⟨areaIndex (2,7,9), true, (200843/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 20, [18, 648, 32], ⟨areaIndex (0,3,4), true, (507081/1000000)⟩⟩, ⟨.polynomial 93, [81, 79, 84], ⟨areaIndex (0,3,6), true, (325303/1000000)⟩⟩, ⟨.polynomial 94, [73, 46, 623], ⟨areaIndex (0,3,1), false, (40369/62500)⟩⟩, ⟨.polynomial 21, [24, 32, 27], ⟨areaIndex (0,4,1), true, (275773/500000)⟩⟩, ⟨.polynomial 53, [15, 33, 31], ⟨areaIndex (0,5,1), true, (490063/1000000)⟩⟩, ⟨.polynomial 54, [34, 19, 613], ⟨areaIndex (0,1,6), true, (215369/500000)⟩⟩, ⟨.polynomial 63, [35, 647, 32], ⟨areaIndex (0,1,9), true, (188587/500000)⟩⟩, ⟨.polynomial 73, [641, 15, 17], ⟨areaIndex (2,4,9), true, (338621/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,4,9), true, (338621/1000000)⟩, ⟨areaIndex (0,1,9), true, (188587/500000)⟩, ⟨areaIndex (0,1,6), true, (215369/500000)⟩, ⟨areaIndex (0,5,1), true, (490063/1000000)⟩, ⟨areaIndex (0,4,1), true, (275773/500000)⟩, ⟨areaIndex (0,3,1), false, (40369/62500)⟩, ⟨areaIndex (0,3,6), true, (325303/1000000)⟩, ⟨areaIndex (0,3,4), true, (507081/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 23, [33, 75, 616], ⟨areaIndex (2,1,6), true, (225343/500000)⟩⟩, ⟨.polynomial 24, [34, 16, 35], ⟨areaIndex (2,1,9), true, (2291/5000)⟩⟩, ⟨.polynomial 25, [631, 29, 618], ⟨areaIndex (3,1,6), true, (419287/1000000)⟩⟩, ⟨.polynomial 55, [632, 17, 37], ⟨areaIndex (3,1,9), true, (100489/200000)⟩⟩, ⟨.polynomial 29, [7], ⟨areaIndex (0,3,1), true, (490063/1000000)⟩⟩, ⟨.polynomial 29, [10], ⟨areaIndex (0,5,1), false, (40369/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [18, 648, 662, 31, 574, 17], ⟨areaIndex (0,1,6), false, (503441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [19, 649, 663, 32, 2, 20, 611], ⟨areaIndex (3,1,6), false, (7504/15625)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,1,6), false, (7504/15625)⟩, ⟨areaIndex (0,1,6), false, (503441/1000000)⟩, ⟨areaIndex (0,5,1), false, (40369/62500)⟩, ⟨areaIndex (0,3,1), true, (490063/1000000)⟩, ⟨areaIndex (3,1,9), true, (100489/200000)⟩, ⟨areaIndex (3,1,6), true, (419287/1000000)⟩, ⟨areaIndex (2,1,9), true, (2291/5000)⟩, ⟨areaIndex (2,1,6), true, (225343/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [20, 650, 664, 33, 12, 17], ⟨areaIndex (4,1,6), true, (100359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [21, 651, 665, 34, 10, 7, 37], ⟨areaIndex (1,6,9), true, (236703/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 1,9, true⟩, [3, 626, 32, 47, 11, 0], ⟨areaIndex (1,7,9), true, (143033/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,6, false⟩, [619, 0, 660, 48, 13, 31], ⟨areaIndex (0,6,7), true, (183187/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [620, 1, 661, 49, 20, 21, 12], ⟨areaIndex (2,4,7), true, (465171/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [621, 2, 662, 50, 19, 10, 641], ⟨areaIndex (3,6,7), true, (239679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [621, 5, 13, 656, 621], ⟨areaIndex (4,1,6), false, (332809/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [7, 631, 1, 644, 22, 26, 671], ⟨areaIndex (0,4,7), false, (148989/500000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,4,7), false, (148989/500000)⟩, ⟨areaIndex (4,1,6), false, (332809/1000000)⟩, ⟨areaIndex (3,6,7), true, (239679/1000000)⟩, ⟨areaIndex (2,4,7), true, (465171/1000000)⟩, ⟨areaIndex (0,6,7), true, (183187/1000000)⟩, ⟨areaIndex (1,7,9), true, (143033/1000000)⟩, ⟨areaIndex (1,6,9), true, (236703/1000000)⟩, ⟨areaIndex (4,1,6), true, (100359/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 632, 2, 645, 11, 18], ⟨areaIndex (0,1,7), true, (17831/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 633, 3, 646, 30, 16], ⟨areaIndex (2,1,7), true, (143401/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 634, 4, 647, 653, 9], ⟨areaIndex (4,1,7), true, (173259/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [11, 635, 5, 648, 15, 9], ⟨areaIndex (1,7,9), true, (143133/1000000)⟩⟩, ⟨.polynomial 34, [49, 3, 1], ⟨areaIndex (0,4,1), true, (586643/1000000)⟩⟩, ⟨.polynomial 36, [4, 9, 637], ⟨areaIndex (0,1,6), true, (454497/1000000)⟩⟩, ⟨.polynomial 56, [5, 671, 2], ⟨areaIndex (0,1,9), true, (414443/1000000)⟩⟩, ⟨.polynomial 56, [631, 6, 672], ⟨areaIndex (1,7,9), false, (162097/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (1,7,9), false, (162097/1000000)⟩, ⟨areaIndex (0,1,9), true, (414443/1000000)⟩, ⟨areaIndex (0,1,6), true, (454497/1000000)⟩, ⟨areaIndex (0,4,1), true, (586643/1000000)⟩, ⟨areaIndex (1,7,9), true, (143133/1000000)⟩, ⟨areaIndex (4,1,7), true, (173259/1000000)⟩, ⟨areaIndex (2,1,7), true, (143401/1000000)⟩, ⟨areaIndex (0,1,7), true, (17831/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 82, [11, 6, 5], ⟨areaIndex (2,4,1), true, (781831/1000000)⟩⟩, ⟨.polynomial 95, [9, 633, 4, 674, 8], ⟨areaIndex (0,4,9), false, (6536/15625)⟩⟩, ⟨.polynomial 6, [5, 668, 682, 1, 38], ⟨areaIndex (4,1,6), true, (669/3125)⟩⟩, ⟨.polynomial 84, [6, 653, 683, 654, 12], ⟨areaIndex (0,4,5), true, (198443/1000000)⟩⟩, ⟨.polynomial 96, [0, 56, 7, 652, 2], ⟨areaIndex (4,5,1), true, (203623/1000000)⟩⟩, ⟨.polynomial 7, [39, 57, 6, 4, 634], ⟨areaIndex (0,4,1), true, (118167/200000)⟩⟩, ⟨.polynomial 59, [25, 646, 8, 659, 22], ⟨areaIndex (0,1,7), true, (18291/100000)⟩⟩, ⟨.polynomial 85, [1, 649, 8, 2, 25], ⟨areaIndex (4,1,9), true, (8629/40000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (4,1,9), true, (8629/40000)⟩, ⟨areaIndex (0,1,7), true, (18291/100000)⟩, ⟨areaIndex (0,4,1), true, (118167/200000)⟩, ⟨areaIndex (4,5,1), true, (203623/1000000)⟩, ⟨areaIndex (0,4,5), true, (198443/1000000)⟩, ⟨areaIndex (4,1,6), true, (669/3125)⟩, ⟨areaIndex (0,4,9), false, (6536/15625)⟩, ⟨areaIndex (2,4,1), true, (781831/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 97, [2, 648, 1, 5, 25], ⟨areaIndex (4,1,7), true, (186923/1000000)⟩⟩, ⟨.polynomial 98, [2, 1, 10, 0, 9], ⟨areaIndex (0,4,1), true, (36067/50000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,4,1), true, (36067/50000)⟩, ⟨areaIndex (4,1,7), true, (186923/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hAFP hAFQ hAEP hAQS hBEP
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact false_of_endpoints (index := areaIndex (0,4,1))
    (l := 0) (u := 45) (low := (36067/50000)) (high := (675987/1000000))
    hstate79 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmmp
