module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the BC/FS route rpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppp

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

open MixedSigns.BC_FS (base)

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf4 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,0,3) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb6 := (Bracket.fact (7,2,1) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb7 := (Bracket.fact (4,6,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,5) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,1) true) :: tb8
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
  have hf16 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb17 := (Bracket.fact (6,9,3) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb18 := (Bracket.fact (6,9,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb19 := (Bracket.fact (6,9,4) false) :: tb18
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,7), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (347/500)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 2 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 6 9 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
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
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 37, 33], ⟨areaIndex (4,1,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [6, 33, 15], ⟨areaIndex (0,4,7), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [6, 39, 31], ⟨areaIndex (4,6,9), false, (65333/100000)⟩⟩, ⟨.polynomial 3, [4, 27, 17], ⟨areaIndex (2,4,7), false, (138099/200000)⟩⟩, ⟨.polynomial 4, [46, 35, 45, 39, 9], ⟨areaIndex (0,2,9), true, (52779/500000)⟩⟩, ⟨.polynomial 5, [33, 28, 32, 29, 1], ⟨areaIndex (2,1,6), true, (105997/1000000)⟩⟩, ⟨.polynomial 6, [33, 28, 31, 29, 2], ⟨areaIndex (2,6,9), true, (105997/1000000)⟩⟩, ⟨.polynomial 7, [49, 22, 44, 35, 12], ⟨areaIndex (2,4,6), true, (72623/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,6), true, (72623/500000)⟩, ⟨areaIndex (2,6,9), true, (105997/1000000)⟩, ⟨areaIndex (2,1,6), true, (105997/1000000)⟩, ⟨areaIndex (0,2,9), true, (52779/500000)⟩, ⟨areaIndex (2,4,7), false, (138099/200000)⟩, ⟨areaIndex (4,6,9), false, (65333/100000)⟩, ⟨areaIndex (0,4,7), false, (566989/1000000)⟩, ⟨areaIndex (4,1,6), false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 21, 43, 22, 13], ⟨areaIndex (4,7,9), true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [50, 22, 40, 37, 14], ⟨areaIndex (2,1,9), true, (243/2500)⟩⟩, ⟨.polynomial 10, [48, 21, 41, 27, 13], ⟨areaIndex (4,1,9), true, (23039/200000)⟩⟩, ⟨.polynomial 11, [39, 21, 5, 25, 10], ⟨areaIndex (2,1,7), true, (65609/500000)⟩⟩, ⟨.polynomial 12, [37, 19, 5, 3, 9], ⟨areaIndex (2,7,9), true, (59143/500000)⟩⟩, ⟨.polynomial 13, [23, 55, 36, 51, 1, 50, 11], ⟨areaIndex (2,1,6), true, (161709/1000000)⟩⟩, ⟨.polynomial 14, [37, 49, 21, 56, 1, 51, 12], ⟨areaIndex (2,6,9), true, (39897/250000)⟩⟩, ⟨.polynomial 15, [7, 46, 27, 56, 0, 53, 15], ⟨areaIndex (0,1,6), true, (85687/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,1,6), true, (85687/500000)⟩, ⟨areaIndex (2,6,9), true, (39897/250000)⟩, ⟨areaIndex (2,1,6), true, (161709/1000000)⟩, ⟨areaIndex (2,7,9), true, (59143/500000)⟩, ⟨areaIndex (2,1,7), true, (65609/500000)⟩, ⟨areaIndex (4,1,9), true, (23039/200000)⟩, ⟨areaIndex (2,1,9), true, (243/2500)⟩, ⟨areaIndex (4,7,9), true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 35, 50, 37, 53, 36, 22], ⟨areaIndex (4,5,6), true, (39731/250000)⟩⟩, ⟨.polynomial 17, [9, 35, 40, 38, 43, 36, 19], ⟨areaIndex (4,6,7), true, (59793/500000)⟩⟩, ⟨.polynomial 18, [58, 7, 3, 56, 13, 33, 19], ⟨areaIndex (0,6,9), true, (172183/1000000)⟩⟩, ⟨.polynomial 19, [49, 8, 26, 57, 0, 33, 18], ⟨areaIndex (0,7,9), true, (160969/1000000)⟩⟩, ⟨.polynomial 20, [43, 9, 27, 48, 5, 34, 19], ⟨areaIndex (2,7,9), true, (158903/1000000)⟩⟩, ⟨.polynomial 21, [63, 28, 56, 44, 16, 3, 21], ⟨areaIndex (0,6,7), true, (52543/500000)⟩⟩, ⟨.polynomial 22, [60, 29, 11, 0, 53, 4, 26], ⟨areaIndex (1,6,7), true, (10457/100000)⟩⟩, ⟨.polynomial 23, [65, 32, 61, 8, 64, 35, 24], ⟨areaIndex (0,6,9), true, (173011/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,6,9), true, (173011/1000000)⟩, ⟨areaIndex (1,6,7), true, (10457/100000)⟩, ⟨areaIndex (0,6,7), true, (52543/500000)⟩, ⟨areaIndex (2,7,9), true, (158903/1000000)⟩, ⟨areaIndex (0,7,9), true, (160969/1000000)⟩, ⟨areaIndex (0,6,9), true, (172183/1000000)⟩, ⟨areaIndex (4,6,7), true, (59793/500000)⟩, ⟨areaIndex (4,5,6), true, (39731/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 31, 38, 0, 60, 33, 21], ⟨areaIndex (0,1,7), true, (163131/1000000)⟩⟩, ⟨.polynomial 25, [62, 59, 8], ⟨areaIndex (0,4,5), true, (86231/250000)⟩⟩, ⟨.polynomial 26, [63, 4, 8], ⟨areaIndex (0,4,7), true, (39709/125000)⟩⟩, ⟨.polynomial 27, [27, 6, 18], ⟨areaIndex (2,4,7), false, (597419/1000000)⟩⟩, ⟨.polynomial 28, [42, 10, 5], ⟨areaIndex (4,1,6), true, (79289/250000)⟩⟩, ⟨.polynomial 29, [11, 20, 36], ⟨areaIndex (4,6,9), true, (332759/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [35, 1, 14, 67, 72, 58], ⟨areaIndex (2,4,6), true, (38347/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,9, false⟩, [36, 2, 15, 68, 26, 31, 21], ⟨areaIndex (2,6,9), false, (342599/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,6,9), false, (342599/1000000)⟩, ⟨areaIndex (2,4,6), true, (38347/250000)⟩, ⟨areaIndex (4,6,9), true, (332759/1000000)⟩, ⟨areaIndex (4,1,6), true, (79289/250000)⟩, ⟨areaIndex (2,4,7), false, (597419/1000000)⟩, ⟨areaIndex (0,4,7), true, (39709/125000)⟩, ⟨areaIndex (0,4,5), true, (86231/250000)⟩, ⟨areaIndex (0,1,7), true, (163131/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [37, 3, 16, 69, 6, 49], ⟨areaIndex (4,5,6), true, (80267/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [38, 47, 8, 6, 68, 22], ⟨areaIndex (4,7,9), true, (134313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,1, true⟩, [38, 0, 14, 7, 72, 65], ⟨areaIndex (0,1,7), true, (21037/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [7, 17, 58, 4, 76, 73, 0], ⟨areaIndex (0,1,6), true, (205889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [36, 6, 21, 5, 36], ⟨areaIndex (4,6,9), false, (563519/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 44, 3, 19, 75, 1, 68], ⟨areaIndex (0,1,7), true, (54773/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [1, 45, 4, 20, 66, 24, 28], ⟨areaIndex (2,1,7), true, (52767/250000)⟩⟩, ⟨.polynomial 30, [76, 73, 6], ⟨areaIndex (0,4,5), true, (173267/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,5), true, (173267/500000)⟩, ⟨areaIndex (2,1,7), true, (52767/250000)⟩, ⟨areaIndex (0,1,7), true, (54773/250000)⟩, ⟨areaIndex (4,6,9), false, (563519/1000000)⟩, ⟨areaIndex (0,1,6), true, (205889/1000000)⟩, ⟨areaIndex (0,1,7), true, (21037/125000)⟩, ⟨areaIndex (4,7,9), true, (134313/1000000)⟩, ⟨areaIndex (4,5,6), true, (80267/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 0, [45, 77, 4], ⟨areaIndex (4,1,6), false, (4541/10000)⟩⟩, ⟨.polynomial 1, [46, 3, 55], ⟨areaIndex (0,4,7), false, (440897/1000000)⟩⟩, ⟨.polynomial 31, [0, 79, 20], ⟨areaIndex (4,6,7), false, (242811/1000000)⟩⟩, ⟨.polynomial 32, [12, 66, 25], ⟨areaIndex (2,4,7), true, (182987/500000)⟩⟩, ⟨.polynomial 33, [26, 10, 51], ⟨areaIndex (4,6,9), true, (346899/1000000)⟩⟩, ⟨.polynomial 34, [5, 34, 83, 61, 49], ⟨areaIndex (4,5,1), true, (124457/1000000)⟩⟩, ⟨.polynomial 9, [87, 35, 77, 74, 51], ⟨areaIndex (2,1,9), true, (49971/500000)⟩⟩, ⟨.polynomial 10, [85, 58, 78, 1, 50], ⟨areaIndex (4,1,9), true, (115329/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,1,9), true, (115329/1000000)⟩, ⟨areaIndex (2,1,9), true, (49971/500000)⟩, ⟨areaIndex (4,5,1), true, (124457/1000000)⟩, ⟨areaIndex (4,6,9), true, (346899/1000000)⟩, ⟨areaIndex (2,4,7), true, (182987/500000)⟩, ⟨areaIndex (4,6,7), false, (242811/1000000)⟩, ⟨areaIndex (0,4,7), false, (440897/1000000)⟩, ⟨areaIndex (4,1,6), false, (4541/10000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 35, [17, 55, 71, 3, 16], ⟨areaIndex (4,6,7), true, (27161/200000)⟩⟩, ⟨.polynomial 36, [5, 56, 72, 15, 6], ⟨areaIndex (2,7,9), true, (2994/15625)⟩⟩, ⟨.polynomial 13, [27, 92, 73, 88, 11, 87, 8], ⟨areaIndex (2,1,6), true, (28627/125000)⟩⟩, ⟨.polynomial 14, [74, 86, 58, 93, 1, 88, 9], ⟨areaIndex (2,6,9), true, (27587/125000)⟩⟩, ⟨.polynomial 15, [21, 83, 7, 93, 0, 90, 52], ⟨areaIndex (0,1,6), true, (227827/1000000)⟩⟩, ⟨.polynomial 16, [13, 72, 87, 74, 90, 73, 59], ⟨areaIndex (4,5,6), true, (168441/1000000)⟩⟩, ⟨.polynomial 18, [94, 6, 2, 92, 49, 25, 55], ⟨areaIndex (0,6,9), true, (225177/1000000)⟩⟩, ⟨.polynomial 19, [33, 7, 62, 93, 0, 69, 14], ⟨areaIndex (0,7,9), true, (214937/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,9), true, (214937/1000000)⟩, ⟨areaIndex (0,6,9), true, (225177/1000000)⟩, ⟨areaIndex (4,5,6), true, (168441/1000000)⟩, ⟨areaIndex (0,1,6), true, (227827/1000000)⟩, ⟨areaIndex (2,6,9), true, (27587/125000)⟩, ⟨areaIndex (2,1,6), true, (28627/125000)⟩, ⟨areaIndex (2,7,9), true, (2994/15625)⟩, ⟨areaIndex (4,6,7), true, (27161/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 20, [79, 8, 63, 84, 4, 70, 15], ⟨areaIndex (2,7,9), true, (210949/1000000)⟩⟩, ⟨.polynomial 37, [99, 34, 95, 80, 98, 8, 58], ⟨areaIndex (0,6,7), true, (53607/500000)⟩⟩, ⟨.polynomial 22, [96, 65, 10, 0, 89, 9, 62], ⟨areaIndex (1,6,7), true, (26669/250000)⟩⟩, ⟨.polynomial 25, [96, 93, 5], ⟨areaIndex (0,4,5), true, (354441/1000000)⟩⟩, ⟨.polynomial 26, [97, 2, 11], ⟨areaIndex (0,4,7), true, (336019/1000000)⟩⟩, ⟨.polynomial 38, [30, 10, 32], ⟨areaIndex (2,4,1), true, (17489/25000)⟩⟩, ⟨.polynomial 39, [31, 85, 13], ⟨areaIndex (2,4,7), true, (382193/1000000)⟩⟩, ⟨.polynomial 27, [63, 6, 29], ⟨areaIndex (2,4,7), false, (531233/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,7), false, (531233/1000000)⟩, ⟨areaIndex (2,4,7), true, (382193/1000000)⟩, ⟨areaIndex (2,4,1), true, (17489/25000)⟩, ⟨areaIndex (0,4,7), true, (336019/1000000)⟩, ⟨areaIndex (0,4,5), true, (354441/1000000)⟩, ⟨areaIndex (1,6,7), true, (26669/250000)⟩, ⟨areaIndex (0,6,7), true, (53607/500000)⟩, ⟨areaIndex (2,7,9), true, (210949/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 28, [78, 15, 5], ⟨areaIndex (4,1,6), true, (335481/1000000)⟩⟩, ⟨.polynomial 29, [16, 31, 72], ⟨areaIndex (4,6,9), true, (181559/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [71, 1, 13, 103, 71], ⟨areaIndex (0,1,6), false, (81127/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [72, 2, 14, 104, 109, 5], ⟨areaIndex (2,4,6), true, (31597/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [73, 3, 15, 105, 8, 22], ⟨areaIndex (4,5,6), true, (86643/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [74, 83, 31, 8, 74], ⟨areaIndex (0,1,7), false, (32397/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [75, 84, 32, 9, 74, 101], ⟨areaIndex (0,7,9), false, (319617/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [76, 85, 33, 10, 66, 71, 24], ⟨areaIndex (2,7,9), false, (319471/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,7,9), false, (319471/1000000)⟩, ⟨areaIndex (0,7,9), false, (319617/1000000)⟩, ⟨areaIndex (0,1,7), false, (32397/100000)⟩, ⟨areaIndex (4,5,6), true, (86643/500000)⟩, ⟨areaIndex (2,4,6), true, (31597/200000)⟩, ⟨areaIndex (0,1,6), false, (81127/250000)⟩, ⟨areaIndex (4,6,9), true, (181559/500000)⟩, ⟨areaIndex (4,1,6), true, (335481/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [77, 86, 34, 11, 107, 24], ⟨areaIndex (4,7,9), true, (137179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [9, 24, 96, 5, 68, 108, 17], ⟨areaIndex (0,6,9), true, (241101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [74, 8, 22, 6, 115, 112, 105], ⟨areaIndex (0,1,6), true, (30541/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [75, 9, 23, 7, 75], ⟨areaIndex (4,6,9), false, (248907/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 83, 3, 27, 114, 1, 107], ⟨areaIndex (0,1,7), true, (246977/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [1, 84, 4, 28, 15, 26, 30], ⟨areaIndex (2,1,7), true, (30941/125000)⟩⟩, ⟨.polynomial 30, [115, 112, 9], ⟨areaIndex (0,4,5), true, (179643/500000)⟩⟩, ⟨.polynomial 0, [84, 116, 4], ⟨areaIndex (4,1,6), false, (415661/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,1,6), false, (415661/1000000)⟩, ⟨areaIndex (0,4,5), true, (179643/500000)⟩, ⟨areaIndex (2,1,7), true, (30941/125000)⟩, ⟨areaIndex (0,1,7), true, (246977/1000000)⟩, ⟨areaIndex (4,6,9), false, (248907/500000)⟩, ⟨areaIndex (0,1,6), true, (30541/125000)⟩, ⟨areaIndex (0,6,9), true, (241101/1000000)⟩, ⟨areaIndex (4,7,9), true, (137179/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [85, 3, 94], ⟨areaIndex (0,4,7), false, (103253/250000)⟩⟩, ⟨.polynomial 31, [0, 118, 23], ⟨areaIndex (4,6,7), false, (106399/500000)⟩⟩, ⟨.polynomial 2, [119, 8, 16], ⟨areaIndex (0,4,9), true, (697219/1000000)⟩⟩, ⟨.polynomial 3, [20, 5, 97], ⟨areaIndex (2,4,1), true, (722721/1000000)⟩⟩, ⟨.polynomial 32, [16, 107, 35], ⟨areaIndex (2,4,7), true, (38679/100000)⟩⟩, ⟨.polynomial 33, [36, 12, 92], ⟨areaIndex (4,6,9), true, (11437/31250)⟩⟩, ⟨.polynomial 4, [128, 117, 127, 3, 91], ⟨areaIndex (0,2,9), true, (26489/250000)⟩⟩, ⟨.polynomial 34, [8, 39, 125, 103, 91], ⟨areaIndex (4,5,1), true, (25253/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,5,1), true, (25253/200000)⟩, ⟨areaIndex (0,2,9), true, (26489/250000)⟩, ⟨areaIndex (4,6,9), true, (11437/31250)⟩, ⟨areaIndex (2,4,7), true, (38679/100000)⟩, ⟨areaIndex (2,4,1), true, (722721/1000000)⟩, ⟨areaIndex (0,4,9), true, (697219/1000000)⟩, ⟨areaIndex (4,6,7), false, (106399/500000)⟩, ⟨areaIndex (0,4,7), false, (103253/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [129, 40, 119, 4, 93], ⟨areaIndex (2,1,9), true, (20701/200000)⟩⟩, ⟨.polynomial 10, [127, 100, 120, 1, 92], ⟨areaIndex (4,1,9), true, (1806/15625)⟩⟩, ⟨.polynomial 40, [130, 25, 127, 39, 23], ⟨areaIndex (2,4,6), true, (161777/1000000)⟩⟩, ⟨.polynomial 41, [30, 99, 35, 105, 21], ⟨areaIndex (4,7,9), true, (158159/1000000)⟩⟩, ⟨.polynomial 36, [7, 99, 115, 0, 10], ⟨areaIndex (2,7,9), true, (238161/1000000)⟩⟩, ⟨.polynomial 36, [8, 100, 116, 1, 21], ⟨areaIndex (4,6,7), true, (79319/500000)⟩⟩, ⟨.polynomial 13, [35, 136, 117, 132, 16, 131, 13], ⟨areaIndex (2,1,6), true, (253507/1000000)⟩⟩, ⟨.polynomial 14, [118, 12, 102, 137, 2, 132, 14], ⟨areaIndex (2,6,9), true, (246803/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,6,9), true, (246803/1000000)⟩, ⟨areaIndex (2,1,6), true, (253507/1000000)⟩, ⟨areaIndex (4,6,7), true, (79319/500000)⟩, ⟨areaIndex (2,7,9), true, (238161/1000000)⟩, ⟨areaIndex (4,7,9), true, (158159/1000000)⟩, ⟨areaIndex (2,4,6), true, (161777/1000000)⟩, ⟨areaIndex (4,1,9), true, (1806/15625)⟩, ⟨areaIndex (2,1,9), true, (20701/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [5, 127, 10, 137, 0, 134, 96], ⟨areaIndex (0,1,6), true, (125707/500000)⟩⟩, ⟨.polynomial 18, [137, 7, 1, 135, 10, 32, 98], ⟨areaIndex (0,6,9), true, (49647/200000)⟩⟩, ⟨.polynomial 19, [40, 8, 105, 136, 0, 112, 18], ⟨areaIndex (0,7,9), true, (60157/250000)⟩⟩, ⟨.polynomial 20, [122, 9, 106, 15, 3, 113, 19], ⟨areaIndex (2,7,9), true, (121391/500000)⟩⟩, ⟨.polynomial 21, [142, 107, 17, 123, 13, 6, 100], ⟨areaIndex (0,6,7), true, (110203/1000000)⟩⟩, ⟨.polynomial 22, [139, 108, 11, 0, 132, 7, 105], ⟨areaIndex (1,6,7), true, (2193/20000)⟩⟩, ⟨.polynomial 42, [144, 109, 139, 2, 142, 10, 31], ⟨areaIndex (2,4,6), true, (163413/1000000)⟩⟩, ⟨.polynomial 26, [140, 2, 9], ⟨areaIndex (0,4,7), true, (361841/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,7), true, (361841/1000000)⟩, ⟨areaIndex (2,4,6), true, (163413/1000000)⟩, ⟨areaIndex (1,6,7), true, (2193/20000)⟩, ⟨areaIndex (0,6,7), true, (110203/1000000)⟩, ⟨areaIndex (2,7,9), true, (121391/500000)⟩, ⟨areaIndex (0,7,9), true, (60157/250000)⟩, ⟨areaIndex (0,6,9), true, (49647/200000)⟩, ⟨areaIndex (0,1,6), true, (125707/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 43, [0, 5, 12], ⟨areaIndex (0,4,9), true, (190157/250000)⟩⟩, ⟨.polynomial 38, [2, 10, 40], ⟨areaIndex (2,4,1), true, (752401/1000000)⟩⟩, ⟨.polynomial 27, [106, 6, 14], ⟨areaIndex (2,4,7), false, (237777/500000)⟩⟩, ⟨.polynomial 28, [121, 13, 5], ⟨areaIndex (4,1,6), true, (45161/125000)⟩⟩, ⟨.polynomial 29, [14, 16, 115], ⟨areaIndex (4,6,9), true, (409797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [114, 1, 12, 146, 114], ⟨areaIndex (0,1,6), false, (298701/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [115, 2, 13, 147, 152, 4], ⟨areaIndex (2,4,6), true, (85009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,9, false⟩, [116, 3, 14, 148, 24, 111, 22], ⟨areaIndex (2,6,9), false, (35509/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,6,9), false, (35509/125000)⟩, ⟨areaIndex (2,4,6), true, (85009/500000)⟩, ⟨areaIndex (0,1,6), false, (298701/1000000)⟩, ⟨areaIndex (4,6,9), true, (409797/1000000)⟩, ⟨areaIndex (4,1,6), true, (45161/125000)⟩, ⟨areaIndex (2,4,7), false, (237777/500000)⟩, ⟨areaIndex (2,4,1), true, (752401/1000000)⟩, ⟨areaIndex (0,4,9), true, (190157/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [5, 18, 135, 1, 153, 150, 35], ⟨areaIndex (0,1,6), true, (265581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [6, 19, 136, 2, 26, 8, 14], ⟨areaIndex (0,6,9), true, (282131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [114, 5, 18, 3, 114], ⟨areaIndex (4,6,9), false, (229837/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 122, 23, 21, 153, 2, 146], ⟨areaIndex (0,1,7), true, (68493/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,9, true⟩, [1, 123, 24, 22, 11, 2], ⟨areaIndex (0,7,9), true, (3137/12500)⟩⟩, ⟨.polynomial 1, [13, 1, 131], ⟨areaIndex (0,4,1), true, (728813/1000000)⟩⟩, ⟨.polynomial 1, [123, 2, 132], ⟨areaIndex (0,4,7), false, (386017/1000000)⟩⟩, ⟨.polynomial 2, [156, 5, 10], ⟨areaIndex (0,4,9), true, (24529/31250)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,9), true, (24529/31250)⟩, ⟨areaIndex (0,4,7), false, (386017/1000000)⟩, ⟨areaIndex (0,4,1), true, (728813/1000000)⟩, ⟨areaIndex (0,7,9), true, (3137/12500)⟩, ⟨areaIndex (0,1,7), true, (68493/250000)⟩, ⟨areaIndex (4,6,9), false, (229837/500000)⟩, ⟨areaIndex (0,6,9), true, (282131/1000000)⟩, ⟨areaIndex (0,1,6), true, (265581/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [1, 10, 157, 4, 2], ⟨areaIndex (0,6,7), false, (7703/62500)⟩⟩, ⟨.polynomial 45, [158, 4, 1, 20, 2], ⟨areaIndex (0,6,9), true, (71137/250000)⟩⟩, ⟨.polynomial 46, [162, 129, 0, 145, 10], ⟨areaIndex (0,6,7), true, (61801/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,6,7), true, (61801/500000)⟩, ⟨areaIndex (0,6,9), true, (71137/250000)⟩, ⟨areaIndex (0,6,7), false, (7703/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAEP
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
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 2) (low := (61801/500000)) (high := (7703/62500))
    hstate15 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppp
