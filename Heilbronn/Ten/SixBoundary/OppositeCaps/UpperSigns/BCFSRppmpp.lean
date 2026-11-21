module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the BC/FS route rppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpp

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

open UpperSigns.BC_FS (base)

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb2 := (Bracket.fact (6,0,9) false) :: tb1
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
  have hf3 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,7,9)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb4 := (Bracket.fact (7,0,9) false) :: tb3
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
  have hf8 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,5) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,4,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 4) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 4) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 4 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,7,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,4,0) false
    exact h
  let tb11 := (Bracket.fact (7,4,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,7,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,4,2) false
    exact h
  let tb12 := (Bracket.fact (7,4,2) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb13 := (Bracket.fact (6,8,0) false) :: tb12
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
  have hf14 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb15 := (Bracket.fact (7,8,0) false) :: tb14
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
  have hf17 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (347/500)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 9 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 2 7 0 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 6 7 0 2 3 1
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 2 7 0 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C84

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    signed_clause hs C82.terms (by
      have h := p.upper_area.1
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 43, 16], ⟨areaIndex (0,1,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [8, 45, 37], ⟨areaIndex (4,6,9), false, (65333/100000)⟩⟩, ⟨.polynomial 2, [6, 31, 18], ⟨areaIndex (2,4,7), false, (138099/200000)⟩⟩, ⟨.polynomial 3, [5, 24, 19], ⟨areaIndex (3,4,7), false, (100899/200000)⟩⟩, ⟨.polynomial 4, [54, 42, 53, 46, 12], ⟨areaIndex (0,2,9), true, (52779/500000)⟩⟩, ⟨.polynomial 5, [56, 37, 54, 40, 14], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [37, 33, 36, 34, 3], ⟨areaIndex (2,6,9), true, (105997/1000000)⟩⟩, ⟨.polynomial 7, [1, 31, 40, 32, 7], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (2,6,9), true, (105997/1000000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (0,2,9), true, (52779/500000)⟩, ⟨areaIndex (3,4,7), false, (100899/200000)⟩, ⟨areaIndex (2,4,7), false, (138099/200000)⟩, ⟨areaIndex (4,6,9), false, (65333/100000)⟩, ⟨areaIndex (0,1,7), false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 25, 52, 40, 16], ⟨areaIndex (2,4,6), true, (72623/500000)⟩⟩, ⟨.polynomial 9, [56, 26, 53, 34, 17], ⟨areaIndex (3,4,6), true, (44699/250000)⟩⟩, ⟨.polynomial 10, [18, 6, 57, 26, 35], ⟨areaIndex (0,4,7), false, (513711/1000000)⟩⟩, ⟨.polynomial 11, [54, 26, 53, 27, 19], ⟨areaIndex (4,7,9), true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [61, 37, 57, 6, 16], ⟨areaIndex (0,3,1), true, (19703/125000)⟩⟩, ⟨.polynomial 13, [62, 28, 51, 45, 21], ⟨areaIndex (2,1,9), true, (243/2500)⟩⟩, ⟨.polynomial 14, [1, 30, 59, 35, 16], ⟨areaIndex (0,1,7), true, (118817/500000)⟩⟩, ⟨.polynomial 15, [60, 28, 53, 34, 21], ⟨areaIndex (4,1,9), true, (23039/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,9), true, (23039/200000)⟩, ⟨areaIndex (0,1,7), true, (118817/500000)⟩, ⟨areaIndex (2,1,9), true, (243/2500)⟩, ⟨areaIndex (0,3,1), true, (19703/125000)⟩, ⟨areaIndex (4,7,9), true, (120173/1000000)⟩, ⟨areaIndex (0,4,7), false, (513711/1000000)⟩, ⟨areaIndex (3,4,6), true, (44699/250000)⟩, ⟨areaIndex (2,4,6), true, (72623/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 32, 48, 37, 18], ⟨areaIndex (2,1,7), true, (58041/250000)⟩⟩, ⟨.polynomial 17, [40, 33, 38, 36, 19], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 18, [48, 28, 11, 6, 16], ⟨areaIndex (2,7,9), true, (59143/500000)⟩⟩, ⟨.polynomial 19, [39, 69, 47, 66, 53, 63, 8], ⟨areaIndex (2,3,6), true, (5003/40000)⟩⟩, ⟨.polynomial 20, [48, 62, 30, 70, 1, 64, 9], ⟨areaIndex (2,6,9), true, (176139/1000000)⟩⟩, ⟨.polynomial 21, [31, 67, 9, 62, 35, 61, 26], ⟨areaIndex (4,6,7), true, (47781/500000)⟩⟩, ⟨.polynomial 22, [13, 60, 36, 71, 1, 67, 25], ⟨areaIndex (0,1,6), true, (184479/1000000)⟩⟩, ⟨.polynomial 23, [15, 0, 48, 71, 17, 67, 27], ⟨areaIndex (0,3,6), true, (107587/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,6), true, (107587/1000000)⟩, ⟨areaIndex (0,1,6), true, (184479/1000000)⟩, ⟨areaIndex (4,6,7), true, (47781/500000)⟩, ⟨areaIndex (2,6,9), true, (176139/1000000)⟩, ⟨areaIndex (2,3,6), true, (5003/40000)⟩, ⟨areaIndex (2,7,9), true, (59143/500000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩, ⟨areaIndex (2,1,7), true, (58041/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [49, 61, 40, 0, 45, 68, 20], ⟨areaIndex (0,1,6), true, (99599/500000)⟩⟩, ⟨.polynomial 25, [75, 47, 70, 5, 74, 15, 29], ⟨areaIndex (0,3,6), true, (33763/250000)⟩⟩, ⟨.polynomial 26, [71, 46, 42, 0, 69, 48, 25], ⟨areaIndex (3,4,6), true, (270477/1000000)⟩⟩, ⟨.polynomial 27, [43, 66, 12, 45, 70, 40, 35], ⟨areaIndex (5,7,9), true, (98267/1000000)⟩⟩, ⟨.polynomial 28, [78, 38, 70, 56, 23, 6, 31], ⟨areaIndex (0,6,7), true, (102193/1000000)⟩⟩, ⟨.polynomial 29, [74, 39, 13, 0, 67, 7, 36], ⟨areaIndex (1,6,7), true, (101511/1000000)⟩⟩, ⟨.polynomial 30, [56, 0, 49, 50, 55, 42, 31], ⟨areaIndex (4,6,7), true, (25261/250000)⟩⟩, ⟨.polynomial 31, [5, 2, 51], ⟨areaIndex (0,3,7), true, (66049/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,7), true, (66049/200000)⟩, ⟨areaIndex (4,6,7), true, (25261/250000)⟩, ⟨areaIndex (1,6,7), true, (101511/1000000)⟩, ⟨areaIndex (0,6,7), true, (102193/1000000)⟩, ⟨areaIndex (5,7,9), true, (98267/1000000)⟩, ⟨areaIndex (3,4,6), true, (270477/1000000)⟩, ⟨areaIndex (0,3,6), true, (33763/250000)⟩, ⟨areaIndex (0,1,6), true, (99599/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [40, 17, 48], ⟨areaIndex (0,4,7), false, (84471/200000)⟩⟩, ⟨.polynomial 33, [77, 4, 2], ⟨areaIndex (0,4,7), true, (296237/1000000)⟩⟩, ⟨.polynomial 34, [74, 19, 16], ⟨areaIndex (0,5,1), true, (6931/15625)⟩⟩, ⟨.polynomial 35, [15, 63, 55], ⟨areaIndex (2,3,7), true, (12443/40000)⟩⟩, ⟨.polynomial 36, [40, 19, 52], ⟨areaIndex (2,4,7), false, (551331/1000000)⟩⟩, ⟨.polynomial 37, [59, 57, 7], ⟨areaIndex (3,1,7), true, (287511/1000000)⟩⟩, ⟨.polynomial 38, [54, 7, 8], ⟨areaIndex (4,1,6), true, (59111/200000)⟩⟩, ⟨.polynomial 39, [51, 11, 49], ⟨areaIndex (5,6,9), true, (284267/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,6,9), true, (284267/1000000)⟩, ⟨areaIndex (4,1,6), true, (59111/200000)⟩, ⟨areaIndex (3,1,7), true, (287511/1000000)⟩, ⟨areaIndex (2,4,7), false, (551331/1000000)⟩, ⟨areaIndex (2,3,7), true, (12443/40000)⟩, ⟨areaIndex (0,5,1), true, (6931/15625)⟩, ⟨areaIndex (0,4,7), true, (296237/1000000)⟩, ⟨areaIndex (0,4,7), false, (84471/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [4, 3], ⟨areaIndex (2,3,4), true, (5737/40000)⟩⟩, ⟨.polynomial 41, [6], ⟨areaIndex (0,3,1), true, (6931/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [50, 3, 17, 86, 50], ⟨areaIndex (0,1,6), false, (182217/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [51, 4, 18, 87, 93, 75], ⟨areaIndex (2,4,6), true, (148779/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,9, false⟩, [52, 5, 19, 88, 39, 47, 30], ⟨areaIndex (2,6,9), false, (370771/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [53, 61, 30, 11, 53], ⟨areaIndex (0,1,7), false, (45469/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [54, 62, 31, 12, 93, 71], ⟨areaIndex (3,4,7), true, (304057/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [55, 63, 32, 13, 5, 49], ⟨areaIndex (3,1,7), false, (92157/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,1,7), false, (92157/250000)⟩, ⟨areaIndex (3,4,7), true, (304057/1000000)⟩, ⟨areaIndex (0,1,7), false, (45469/125000)⟩, ⟨areaIndex (2,6,9), false, (370771/1000000)⟩, ⟨areaIndex (2,4,6), true, (148779/1000000)⟩, ⟨areaIndex (0,1,6), false, (182217/500000)⟩, ⟨areaIndex (0,3,1), true, (6931/15625)⟩, ⟨areaIndex (2,3,4), true, (5737/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,1, true⟩, [56, 64, 33, 14, 56], ⟨areaIndex (4,1,7), false, (109559/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [57, 65, 34, 15, 91, 33], ⟨areaIndex (4,7,9), true, (131033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [17, 19, 21, 94, 101, 9, 14], ⟨areaIndex (2,3,6), true, (153219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,1, true⟩, [18, 20, 22, 95, 59, 2], ⟨areaIndex (4,1,6), false, (453241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [15, 21, 80, 8, 101, 97, 37], ⟨areaIndex (0,1,6), true, (3647/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 14, 75, 26, 104, 103, 102], ⟨areaIndex (0,2,6), true, (5009/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [56, 15, 76, 27, 101, 12], ⟨areaIndex (0,3,6), true, (8177/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [57, 71, 17, 8, 106, 105, 104], ⟨areaIndex (0,2,7), true, (115197/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,7), true, (115197/1000000)⟩, ⟨areaIndex (0,3,6), true, (8177/50000)⟩, ⟨areaIndex (0,2,6), true, (5009/50000)⟩, ⟨areaIndex (0,1,6), true, (3647/15625)⟩, ⟨areaIndex (4,1,6), false, (453241/1000000)⟩, ⟨areaIndex (2,3,6), true, (153219/1000000)⟩, ⟨areaIndex (4,7,9), true, (131033/1000000)⟩, ⟨areaIndex (4,1,7), false, (109559/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [58, 72, 18, 9, 14, 101], ⟨areaIndex (0,1,7), true, (137357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, true⟩, [59, 73, 19, 10, 2, 101, 14], ⟨areaIndex (0,6,7), false, (31673/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [60, 74, 20, 11, 17, 62], ⟨areaIndex (2,4,7), false, (96153/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [61, 75, 21, 12, 61], ⟨areaIndex (3,4,7), false, (30999/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [62, 76, 22, 13, 83, 79], ⟨areaIndex (5,1,7), true, (114149/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [13, 31, 81, 83, 19, 29], ⟨areaIndex (0,3,6), true, (97613/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 32, 31, 78, 80, 75, 22], ⟨areaIndex (5,7,9), true, (26449/200000)⟩⟩, ⟨.polynomial 42, [1, 34, 83], ⟨areaIndex (0,3,7), true, (390419/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,7), true, (390419/1000000)⟩, ⟨areaIndex (5,7,9), true, (26449/200000)⟩, ⟨areaIndex (0,3,6), true, (97613/500000)⟩, ⟨areaIndex (5,1,7), true, (114149/1000000)⟩, ⟨areaIndex (3,4,7), false, (30999/62500)⟩, ⟨areaIndex (2,4,7), false, (96153/200000)⟩, ⟨areaIndex (0,6,7), false, (31673/200000)⟩, ⟨areaIndex (0,1,7), true, (137357/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [72, 108, 11], ⟨areaIndex (4,1,6), false, (426581/1000000)⟩⟩, ⟨.polynomial 0, [73, 8, 81], ⟨areaIndex (0,4,7), false, (15411/40000)⟩⟩, ⟨.polynomial 44, [0, 110, 37], ⟨areaIndex (4,6,7), false, (95041/500000)⟩⟩, ⟨.polynomial 45, [107, 10, 6], ⟨areaIndex (0,5,1), true, (481863/1000000)⟩⟩, ⟨.polynomial 46, [17, 96, 88], ⟨areaIndex (2,3,7), true, (339219/1000000)⟩⟩, ⟨.polynomial 47, [25, 97, 38], ⟨areaIndex (2,4,7), true, (342823/1000000)⟩⟩, ⟨.polynomial 47, [11, 98, 39], ⟨areaIndex (2,4,6), false, (286721/1000000)⟩⟩, ⟨.polynomial 48, [40, 21, 81], ⟨areaIndex (4,6,9), true, (325077/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,6,9), true, (325077/1000000)⟩, ⟨areaIndex (2,4,6), false, (286721/1000000)⟩, ⟨areaIndex (2,4,7), true, (342823/1000000)⟩, ⟨areaIndex (2,3,7), true, (339219/1000000)⟩, ⟨areaIndex (0,5,1), true, (481863/1000000)⟩, ⟨areaIndex (4,6,7), false, (95041/500000)⟩, ⟨areaIndex (0,4,7), false, (15411/40000)⟩, ⟨areaIndex (4,1,6), false, (426581/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [11, 84, 42], ⟨areaIndex (5,1,6), true, (15433/50000)⟩⟩, ⟨.polynomial 50, [85, 10, 83], ⟨areaIndex (5,6,9), true, (63649/200000)⟩⟩, ⟨.polynomial 51, [32, 94, 10, 96, 26], ⟨areaIndex (0,3,6), true, (210407/1000000)⟩⟩, ⟨.polynomial 13, [124, 59, 113, 107, 83], ⟨areaIndex (2,1,9), true, (49971/500000)⟩⟩, ⟨.polynomial 52, [120, 3, 117, 37, 33], ⟨areaIndex (4,5,6), true, (154189/1000000)⟩⟩, ⟨.polynomial 53, [33, 97, 105, 50, 10], ⟨areaIndex (2,3,6), true, (102563/500000)⟩⟩, ⟨.polynomial 54, [34, 88, 106, 6, 33], ⟨areaIndex (4,6,7), true, (14857/125000)⟩⟩, ⟨.polynomial 55, [15, 95, 45, 41, 33], ⟨areaIndex (3,4,7), true, (83491/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,7), true, (83491/250000)⟩, ⟨areaIndex (4,6,7), true, (14857/125000)⟩, ⟨areaIndex (2,3,6), true, (102563/500000)⟩, ⟨areaIndex (4,5,6), true, (154189/1000000)⟩, ⟨areaIndex (2,1,9), true, (49971/500000)⟩, ⟨areaIndex (0,3,6), true, (210407/1000000)⟩, ⟨areaIndex (5,6,9), true, (63649/200000)⟩, ⟨areaIndex (5,1,6), true, (15433/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [11, 96, 10, 42, 20], ⟨areaIndex (2,1,7), true, (65583/250000)⟩⟩, ⟨.polynomial 57, [11, 91, 109, 31, 14], ⟨areaIndex (2,7,9), true, (231839/1000000)⟩⟩, ⟨.polynomial 58, [52, 132, 110, 127, 1, 126, 16], ⟨areaIndex (2,1,6), true, (136589/500000)⟩⟩, ⟨.polynomial 20, [111, 125, 93, 133, 1, 127, 17], ⟨areaIndex (2,6,9), true, (65567/250000)⟩⟩, ⟨.polynomial 22, [40, 122, 12, 133, 0, 129, 87], ⟨areaIndex (0,1,6), true, (257939/1000000)⟩⟩, ⟨.polynomial 59, [129, 3, 13, 29, 127, 113, 26], ⟨areaIndex (0,6,9), true, (64247/250000)⟩⟩, ⟨.polynomial 26, [131, 106, 102, 11, 52, 108, 40], ⟨areaIndex (3,4,6), true, (306967/1000000)⟩⟩, ⟨.polynomial 60, [58, 71, 97, 132, 1, 103, 22], ⟨areaIndex (0,7,9), true, (234923/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,7,9), true, (234923/1000000)⟩, ⟨areaIndex (3,4,6), true, (306967/1000000)⟩, ⟨areaIndex (0,6,9), true, (64247/250000)⟩, ⟨areaIndex (0,1,6), true, (257939/1000000)⟩, ⟨areaIndex (2,6,9), true, (65567/250000)⟩, ⟨areaIndex (2,1,6), true, (136589/500000)⟩, ⟨areaIndex (2,7,9), true, (231839/1000000)⟩, ⟨areaIndex (2,1,7), true, (65583/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [139, 58, 46, 116, 137, 108, 30], ⟨areaIndex (2,3,1), true, (374721/1000000)⟩⟩, ⟨.polynomial 28, [139, 99, 131, 117, 84, 10, 92], ⟨areaIndex (0,6,7), true, (52499/500000)⟩⟩, ⟨.polynomial 29, [135, 100, 74, 0, 128, 11, 97], ⟨areaIndex (1,6,7), true, (104477/1000000)⟩⟩, ⟨.polynomial 62, [49, 99, 116], ⟨areaIndex (0,3,4), true, (76919/200000)⟩⟩, ⟨.polynomial 31, [17, 2, 112], ⟨areaIndex (0,3,7), true, (81681/200000)⟩⟩, ⟨.polynomial 63, [137, 134, 16], ⟨areaIndex (0,4,5), true, (340189/1000000)⟩⟩, ⟨.polynomial 64, [102, 138, 9], ⟨areaIndex (4,1,6), false, (8041/20000)⟩⟩, ⟨.polynomial 33, [139, 5, 16], ⟨areaIndex (0,4,7), true, (158427/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,7), true, (158427/500000)⟩, ⟨areaIndex (4,1,6), false, (8041/20000)⟩, ⟨areaIndex (0,4,5), true, (340189/1000000)⟩, ⟨areaIndex (0,3,7), true, (81681/200000)⟩, ⟨areaIndex (0,3,4), true, (76919/200000)⟩, ⟨areaIndex (1,6,7), true, (104477/1000000)⟩, ⟨areaIndex (0,6,7), true, (52499/500000)⟩, ⟨areaIndex (2,3,1), true, (374721/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [18, 25, 9], ⟨areaIndex (2,3,4), true, (56343/250000)⟩⟩, ⟨.polynomial 35, [19, 125, 117], ⟨areaIndex (2,3,7), true, (195563/500000)⟩⟩, ⟨.polynomial 66, [54, 15, 59], ⟨areaIndex (2,4,1), true, (89689/125000)⟩⟩, ⟨.polynomial 67, [19, 61, 115], ⟨areaIndex (3,4,1), true, (28579/40000)⟩⟩, ⟨.polynomial 37, [122, 120, 9], ⟨areaIndex (3,1,7), true, (290477/1000000)⟩⟩, ⟨.polynomial 38, [117, 22, 10], ⟨areaIndex (4,1,6), true, (316333/1000000)⟩⟩, ⟨.polynomial 68, [23, 52, 112], ⟨areaIndex (4,6,9), true, (342889/1000000)⟩⟩, ⟨.polynomial 41, [35], ⟨areaIndex (0,3,1), true, (481863/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,1), true, (481863/1000000)⟩, ⟨areaIndex (4,6,9), true, (342889/1000000)⟩, ⟨areaIndex (4,1,6), true, (316333/1000000)⟩, ⟨areaIndex (3,1,7), true, (290477/1000000)⟩, ⟨areaIndex (3,4,1), true, (28579/40000)⟩, ⟨areaIndex (2,4,1), true, (89689/125000)⟩, ⟨areaIndex (2,3,7), true, (195563/500000)⟩, ⟨areaIndex (2,3,4), true, (56343/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [112, 2, 19, 148, 112], ⟨areaIndex (0,1,6), false, (42957/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [113, 3, 20, 149, 155, 6], ⟨areaIndex (2,4,6), true, (39029/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [114, 4, 21, 150, 12, 125], ⟨areaIndex (4,5,6), true, (19771/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [115, 123, 50, 11, 115], ⟨areaIndex (0,1,7), false, (68627/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [116, 124, 51, 12, 115, 146], ⟨areaIndex (0,7,9), false, (171673/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [117, 125, 52, 13, 104, 112, 33], ⟨areaIndex (2,7,9), false, (344323/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [118, 126, 53, 14, 18, 10], ⟨areaIndex (3,4,7), true, (87037/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [119, 127, 54, 15, 7, 113], ⟨areaIndex (3,1,7), false, (169951/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,1,7), false, (169951/500000)⟩, ⟨areaIndex (3,4,7), true, (87037/250000)⟩, ⟨areaIndex (2,7,9), false, (344323/1000000)⟩, ⟨areaIndex (0,7,9), false, (171673/500000)⟩, ⟨areaIndex (0,1,7), false, (68627/200000)⟩, ⟨areaIndex (4,5,6), true, (19771/125000)⟩, ⟨areaIndex (2,4,6), true, (39029/250000)⟩, ⟨areaIndex (0,1,6), false, (42957/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 1,7, false⟩, [46, 33, 22, 156, 4, 128], ⟨areaIndex (1,6,7), false, (141449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [54, 34, 141, 7, 108, 155, 25], ⟨areaIndex (0,6,9), true, (52279/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [117, 11, 30, 8, 117], ⟨areaIndex (4,6,9), false, (458111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [117, 131, 14, 4, 166, 165, 164], ⟨areaIndex (0,2,7), true, (57713/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [118, 132, 15, 5, 12, 161], ⟨areaIndex (0,1,7), true, (70281/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [119, 133, 16, 6, 20, 121], ⟨areaIndex (2,4,7), false, (93821/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [120, 134, 17, 7, 120], ⟨areaIndex (3,4,7), false, (246509/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [121, 135, 18, 8, 142, 138], ⟨areaIndex (5,1,7), true, (114567/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,1,7), true, (114567/1000000)⟩, ⟨areaIndex (3,4,7), false, (246509/500000)⟩, ⟨areaIndex (2,4,7), false, (93821/200000)⟩, ⟨areaIndex (0,1,7), true, (70281/250000)⟩, ⟨areaIndex (0,2,7), true, (57713/500000)⟩, ⟨areaIndex (4,6,9), false, (458111/1000000)⟩, ⟨areaIndex (0,6,9), true, (52279/200000)⟩, ⟨areaIndex (1,6,7), false, (141449/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 29, 140, 142, 16, 27], ⟨areaIndex (0,3,6), true, (3806/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 30, 141, 143, 32, 23], ⟨areaIndex (2,3,6), true, (104771/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 31, 43, 138, 140, 135, 48], ⟨areaIndex (5,7,9), true, (72551/500000)⟩⟩, ⟨.polynomial 42, [2, 33, 143], ⟨areaIndex (0,3,7), true, (220791/500000)⟩⟩, ⟨.polynomial 69, [168, 165, 17], ⟨areaIndex (0,4,5), true, (43021/125000)⟩⟩, ⟨.polynomial 0, [133, 8, 141], ⟨areaIndex (0,4,7), false, (75773/200000)⟩⟩, ⟨.polynomial 44, [0, 170, 36], ⟨areaIndex (4,6,7), false, (180867/1000000)⟩⟩, ⟨.polynomial 1, [171, 13, 24], ⟨areaIndex (0,4,9), true, (174321/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,4,9), true, (174321/250000)⟩, ⟨areaIndex (4,6,7), false, (180867/1000000)⟩, ⟨areaIndex (0,4,7), false, (75773/200000)⟩, ⟨areaIndex (0,4,5), true, (43021/125000)⟩, ⟨areaIndex (0,3,7), true, (220791/500000)⟩, ⟨areaIndex (5,7,9), true, (72551/500000)⟩, ⟨areaIndex (2,3,6), true, (104771/500000)⟩, ⟨areaIndex (0,3,6), true, (3806/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [168, 11, 8], ⟨areaIndex (0,5,1), true, (488691/1000000)⟩⟩, ⟨.polynomial 46, [7, 157, 149], ⟨areaIndex (2,3,7), true, (197771/500000)⟩⟩, ⟨.polynomial 70, [24, 47, 28], ⟨areaIndex (2,4,1), true, (745627/1000000)⟩⟩, ⟨.polynomial 47, [25, 159, 52], ⟨areaIndex (2,4,7), true, (91993/250000)⟩⟩, ⟨.polynomial 3, [21, 31, 148], ⟨areaIndex (3,4,1), true, (5853/8000)⟩⟩, ⟨.polynomial 49, [13, 145, 42], ⟨areaIndex (5,1,6), true, (78011/250000)⟩⟩, ⟨.polynomial 50, [146, 11, 144], ⟨areaIndex (5,6,9), true, (165551/500000)⟩⟩, ⟨.polynomial 4, [185, 173, 184, 7, 143], ⟨areaIndex (0,2,9), true, (26491/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,2,9), true, (26491/250000)⟩, ⟨areaIndex (5,6,9), true, (165551/500000)⟩, ⟨areaIndex (5,1,6), true, (78011/250000)⟩, ⟨areaIndex (3,4,1), true, (5853/8000)⟩, ⟨areaIndex (2,4,7), true, (91993/250000)⟩, ⟨areaIndex (2,4,1), true, (745627/1000000)⟩, ⟨areaIndex (2,3,7), true, (197771/500000)⟩, ⟨areaIndex (0,5,1), true, (488691/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 71, [185, 177, 82, 7, 31], ⟨areaIndex (0,2,5), true, (167627/1000000)⟩⟩, ⟨.polynomial 51, [33, 157, 13, 159, 25], ⟨areaIndex (0,3,6), true, (126331/500000)⟩⟩, ⟨.polynomial 72, [13, 122, 183, 156, 145], ⟨areaIndex (4,5,1), true, (31033/250000)⟩⟩, ⟨.polynomial 13, [188, 123, 177, 8, 147], ⟨areaIndex (2,1,9), true, (53159/500000)⟩⟩, ⟨.polynomial 15, [185, 153, 178, 1, 146], ⟨areaIndex (4,1,9), true, (28821/250000)⟩⟩, ⟨.polynomial 73, [87, 39, 185, 58, 36], ⟨areaIndex (2,4,6), true, (83071/500000)⟩⟩, ⟨.polynomial 52, [186, 8, 183, 40, 37], ⟨areaIndex (4,5,6), true, (170051/1000000)⟩⟩, ⟨.polynomial 74, [165, 155, 163, 9, 30], ⟨areaIndex (3,5,6), true, (66577/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,5,6), true, (66577/250000)⟩, ⟨areaIndex (4,5,6), true, (170051/1000000)⟩, ⟨areaIndex (2,4,6), true, (83071/500000)⟩, ⟨areaIndex (4,1,9), true, (28821/250000)⟩, ⟨areaIndex (2,1,9), true, (53159/500000)⟩, ⟨areaIndex (4,5,1), true, (31033/250000)⟩, ⟨areaIndex (0,3,6), true, (126331/500000)⟩, ⟨areaIndex (0,2,5), true, (167627/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [20, 160, 48, 43, 36], ⟨areaIndex (3,4,7), true, (387911/1000000)⟩⟩, ⟨.polynomial 75, [49, 156, 57, 161, 37], ⟨areaIndex (4,7,9), true, (37387/250000)⟩⟩, ⟨.polynomial 76, [29, 156, 56, 157, 37], ⟨areaIndex (1,6,7), true, (52293/500000)⟩⟩, ⟨.polynomial 56, [17, 163, 15, 46, 28], ⟨areaIndex (2,1,7), true, (145707/500000)⟩⟩, ⟨.polynomial 57, [16, 158, 176, 2, 21], ⟨areaIndex (2,7,9), true, (266103/1000000)⟩⟩, ⟨.polynomial 57, [17, 159, 177, 3, 39], ⟨areaIndex (4,6,7), true, (139779/1000000)⟩⟩, ⟨.polynomial 77, [166, 160, 0, 161, 37], ⟨areaIndex (4,7,9), true, (153047/1000000)⟩⟩, ⟨.polynomial 58, [4, 201, 179, 196, 3, 195, 25], ⟨areaIndex (2,1,6), true, (143121/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,1,6), true, (143121/500000)⟩, ⟨areaIndex (4,7,9), true, (153047/1000000)⟩, ⟨areaIndex (4,6,7), true, (139779/1000000)⟩, ⟨areaIndex (2,7,9), true, (266103/1000000)⟩, ⟨areaIndex (2,1,7), true, (145707/500000)⟩, ⟨areaIndex (1,6,7), true, (52293/500000)⟩, ⟨areaIndex (4,7,9), true, (37387/250000)⟩, ⟨areaIndex (3,4,7), true, (387911/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [180, 24, 162, 202, 3, 196, 26], ⟨areaIndex (2,6,9), true, (137961/500000)⟩⟩, ⟨.polynomial 78, [198, 181, 51, 37, 197, 5, 35], ⟨areaIndex (0,1,6), true, (273193/1000000)⟩⟩, ⟨.polynomial 79, [11, 165, 19, 170, 172, 7, 39], ⟨areaIndex (5,1,7), true, (122969/1000000)⟩⟩, ⟨.polynomial 28, [205, 165, 27, 183, 19, 5, 158], ⟨areaIndex (0,6,7), true, (107931/1000000)⟩⟩, ⟨.polynomial 80, [25, 166, 15, 184, 16, 6, 159], ⟨areaIndex (1,6,7), true, (108301/1000000)⟩⟩, ⟨.polynomial 62, [53, 165, 24], ⟨areaIndex (0,3,4), true, (460499/1000000)⟩⟩, ⟨.polynomial 33, [202, 2, 8], ⟨areaIndex (0,4,7), true, (34071/100000)⟩⟩, ⟨.polynomial 66, [17, 7, 57], ⟨areaIndex (2,4,1), true, (768717/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,1), true, (768717/1000000)⟩, ⟨areaIndex (0,4,7), true, (34071/100000)⟩, ⟨areaIndex (0,3,4), true, (460499/1000000)⟩, ⟨areaIndex (1,6,7), true, (108301/1000000)⟩, ⟨areaIndex (0,6,7), true, (107931/1000000)⟩, ⟨areaIndex (5,1,7), true, (122969/1000000)⟩, ⟨areaIndex (0,1,6), true, (273193/1000000)⟩, ⟨areaIndex (2,6,9), true, (137961/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [15, 59, 176], ⟨areaIndex (3,4,1), true, (192847/250000)⟩⟩, ⟨.polynomial 37, [183, 181, 4], ⟨areaIndex (3,1,7), true, (294301/1000000)⟩⟩, ⟨.polynomial 38, [178, 12, 5], ⟨areaIndex (4,1,6), true, (8527/25000)⟩⟩, ⟨.polynomial 68, [13, 12, 173], ⟨areaIndex (4,6,9), true, (192913/500000)⟩⟩, ⟨.polynomial 81, [9, 176, 7], ⟨areaIndex (5,1,6), true, (32427/100000)⟩⟩, ⟨.polynomial 82, [26], ⟨areaIndex (3,4,1), false, (218967/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [174, 3, 12, 210, 174], ⟨areaIndex (0,1,6), false, (318909/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [175, 4, 13, 211, 217, 7], ⟨areaIndex (2,4,6), true, (167721/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,6), true, (167721/1000000)⟩, ⟨areaIndex (0,1,6), false, (318909/1000000)⟩, ⟨areaIndex (3,4,1), false, (218967/250000)⟩, ⟨areaIndex (5,1,6), true, (32427/100000)⟩, ⟨areaIndex (4,6,9), true, (192913/500000)⟩, ⟨areaIndex (4,1,6), true, (8527/25000)⟩, ⟨areaIndex (3,1,7), true, (294301/1000000)⟩, ⟨areaIndex (3,4,1), true, (192847/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,9, false⟩, [176, 5, 14, 212, 32, 171, 28], ⟨areaIndex (2,6,9), false, (310087/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [177, 185, 52, 10, 11, 8], ⟨areaIndex (3,4,7), true, (40591/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [173, 6, 17, 2, 173], ⟨areaIndex (2,4,6), false, (214747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, true⟩, [5, 187, 9, 1, 33, 215, 4], ⟨areaIndex (0,6,7), false, (59907/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [173, 7, 194, 28, 223, 35, 221], ⟨areaIndex (0,2,6), true, (50459/500000)⟩⟩, ⟨.polynomial 83, [0, 9, 217, 20, 2], ⟨areaIndex (0,6,9), true, (300807/1000000)⟩⟩, ⟨.polynomial 84, [1, 184, 0, 202, 5], ⟨areaIndex (0,6,7), true, (120483/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,6,7), true, (120483/1000000)⟩, ⟨areaIndex (0,6,9), true, (300807/1000000)⟩, ⟨areaIndex (0,2,6), true, (50459/500000)⟩, ⟨areaIndex (0,6,7), false, (59907/500000)⟩, ⟨areaIndex (2,4,6), false, (214747/1000000)⟩, ⟨areaIndex (3,4,7), true, (40591/100000)⟩, ⟨areaIndex (2,6,9), false, (310087/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : False := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAEP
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
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 3) (low := (120483/1000000)) (high := (59907/500000))
    hstate21 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpp
