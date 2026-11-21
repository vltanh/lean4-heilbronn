module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the BC/SH route rmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmpm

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

open MixedSigns.BC_SH (base)

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (2,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,4) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (7,0,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (7,0,4) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,2,4) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb6 := (Bracket.fact (4,6,1) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb7 := (Bracket.fact (4,7,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,9) true) :: tb7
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
  have hf9 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,8,9) true) :: tb9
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
  have hf12 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb13 := (Bracket.fact (7,8,1) false) :: tb12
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
  have hf14 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb15 := (Bracket.fact (6,5,8) false) :: tb14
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
  have hf17 : SFact.Holds W (Bracket.fact (5,7,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hQ 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (9,7,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,7,3) true
    change 0 < sarea (W 5) (W 7) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (5,7,3) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hQ 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,8)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (9,7,8)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,7,8) true
    change 0 < sarea (W 5) (W 7) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb20 := (Bracket.fact (2,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (279/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,8,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (105001787101/607420000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,8,9), true, (347/500)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,9), true, (347/500)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨8,3,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 6 8 0 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 7 9 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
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
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    signed_clause hs C79.terms (by
      have h := p.upper_area.1
      norm_num [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 64, 41], ⟨areaIndex (0,5,6), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [14, 65, 36], ⟨areaIndex (0,6,9), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [15, 66, 53], ⟨areaIndex (3,6,9), false, (46733/100000)⟩⟩, ⟨.polynomial 2, [69, 56, 68, 58, 16], ⟨areaIndex (0,5,1), true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [70, 56, 66, 62, 14], ⟨areaIndex (0,3,6), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [68, 60, 66, 62, 20], ⟨areaIndex (0,7,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [73, 46, 72, 53, 11], ⟨areaIndex (0,3,8), true, (243/2500)⟩⟩, ⟨.polynomial 6, [2, 45, 68, 46, 21], ⟨areaIndex (3,6,9), true, (28287/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,6,9), true, (28287/200000)⟩, ⟨areaIndex (0,3,8), true, (243/2500)⟩, ⟨areaIndex (0,7,9), true, (103239/1000000)⟩, ⟨areaIndex (0,3,6), true, (103239/1000000)⟩, ⟨areaIndex (0,5,1), true, (107811/1000000)⟩, ⟨areaIndex (3,6,9), false, (46733/100000)⟩, ⟨areaIndex (0,6,9), false, (65333/100000)⟩, ⟨areaIndex (0,5,6), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [56, 52, 55, 53, 14], ⟨areaIndex (3,1,8), true, (99119/1000000)⟩⟩, ⟨.polynomial 8, [54, 37, 52, 39, 10], ⟨areaIndex (3,4,7), true, (48253/500000)⟩⟩, ⟨.polynomial 9, [76, 41, 65, 56, 22], ⟨areaIndex (3,5,9), true, (22037/200000)⟩⟩, ⟨.polynomial 10, [67, 42, 66, 43, 23], ⟨areaIndex (5,8,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [77, 41, 65, 57, 15], ⟨areaIndex (0,4,1), true, (170017/1000000)⟩⟩, ⟨.polynomial 12, [58, 33, 52, 42, 16], ⟨areaIndex (4,1,6), true, (3269/15625)⟩⟩, ⟨.polynomial 13, [9, 34, 65, 53, 11], ⟨areaIndex (0,1,6), true, (29289/250000)⟩⟩, ⟨.polynomial 14, [8, 47, 71, 59, 26], ⟨areaIndex (3,5,8), true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,8), true, (97719/1000000)⟩, ⟨areaIndex (0,1,6), true, (29289/250000)⟩, ⟨areaIndex (4,1,6), true, (3269/15625)⟩, ⟨areaIndex (0,4,1), true, (170017/1000000)⟩, ⟨areaIndex (5,8,9), true, (106073/1000000)⟩, ⟨areaIndex (3,5,9), true, (22037/200000)⟩, ⟨areaIndex (3,4,7), true, (48253/500000)⟩, ⟨areaIndex (3,1,8), true, (99119/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [9, 43, 65, 60, 27], ⟨areaIndex (3,8,9), true, (97719/1000000)⟩⟩, ⟨.polynomial 16, [76, 5, 66, 49, 27], ⟨areaIndex (4,8,9), true, (107401/1000000)⟩⟩, ⟨.polynomial 17, [79, 42, 71, 7, 21], ⟨areaIndex (0,5,9), true, (10839/100000)⟩⟩, ⟨.polynomial 18, [64, 76, 49, 85, 9, 15, 31], ⟨areaIndex (3,1,7), true, (82911/500000)⟩⟩, ⟨.polynomial 19, [57, 1, 37, 86, 12, 77, 19], ⟨areaIndex (3,7,9), true, (1589/12500)⟩⟩, ⟨.polynomial 20, [57, 2, 4, 79, 13, 77, 36], ⟨areaIndex (6,8,9), true, (4831/31250)⟩⟩, ⟨.polynomial 21, [40, 3, 0, 79, 39, 78, 21], ⟨areaIndex (7,8,9), true, (32223/250000)⟩⟩, ⟨.polynomial 22, [68, 75, 9, 16, 62, 82, 32], ⟨areaIndex (3,4,6), true, (28471/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,6), true, (28471/250000)⟩, ⟨areaIndex (7,8,9), true, (32223/250000)⟩, ⟨areaIndex (6,8,9), true, (4831/31250)⟩, ⟨areaIndex (3,7,9), true, (1589/12500)⟩, ⟨areaIndex (3,1,7), true, (82911/500000)⟩, ⟨areaIndex (0,5,9), true, (10839/100000)⟩, ⟨areaIndex (4,8,9), true, (107401/1000000)⟩, ⟨areaIndex (3,8,9), true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [66, 76, 50, 17, 63, 80, 33], ⟨areaIndex (3,5,6), true, (43537/250000)⟩⟩, ⟨.polynomial 24, [64, 74, 45, 18, 63, 77, 34], ⟨areaIndex (3,6,9), true, (39047/250000)⟩⟩, ⟨.polynomial 25, [86, 17, 78, 71, 85, 65, 40], ⟨areaIndex (4,6,8), true, (56543/500000)⟩⟩, ⟨.polynomial 26, [44, 92, 21, 66, 78, 7, 30], ⟨areaIndex (0,6,7), true, (14821/125000)⟩⟩, ⟨.polynomial 27, [80, 66, 77, 67, 79, 19, 42], ⟨areaIndex (6,8,9), true, (179007/1000000)⟩⟩, ⟨.polynomial 28, [16, 8, 59, 90, 83, 72, 32], ⟨areaIndex (0,4,7), true, (463/3125)⟩⟩, ⟨.polynomial 29, [23, 50, 13, 15, 79, 69, 43], ⟨areaIndex (1,6,8), true, (122847/1000000)⟩⟩, ⟨.polynomial 30, [63, 85, 87, 61, 90, 56, 43], ⟨areaIndex (1,7,8), true, (71839/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,7,8), true, (71839/500000)⟩, ⟨areaIndex (1,6,8), true, (122847/1000000)⟩, ⟨areaIndex (0,4,7), true, (463/3125)⟩, ⟨areaIndex (6,8,9), true, (179007/1000000)⟩, ⟨areaIndex (0,6,7), true, (14821/125000)⟩, ⟨areaIndex (4,6,8), true, (56543/500000)⟩, ⟨areaIndex (3,6,9), true, (39047/250000)⟩, ⟨areaIndex (3,5,6), true, (43537/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [98, 49, 21, 4, 13, 69, 45], ⟨areaIndex (5,6,7), true, (13059/125000)⟩⟩, ⟨.polynomial 32, [78, 50, 62, 70, 76, 54, 36], ⟨areaIndex (4,6,7), true, (118107/1000000)⟩⟩, ⟨.polynomial 33, [100, 51, 91, 8, 97, 57, 32], ⟨areaIndex (3,5,7), true, (160737/1000000)⟩⟩, ⟨.polynomial 34, [92, 6, 85, 58, 91, 52, 33], ⟨areaIndex (5,7,8), true, (32797/200000)⟩⟩, ⟨.polynomial 35, [82, 55, 70, 15, 81, 58, 40], ⟨areaIndex (4,7,9), true, (98601/1000000)⟩⟩, ⟨.polynomial 36, [32, 22, 76], ⟨areaIndex (0,3,1), true, (62679/200000)⟩⟩, ⟨.polynomial 37, [33, 10, 75], ⟨areaIndex (0,3,7), true, (314807/1000000)⟩⟩, ⟨.polynomial 38, [9, 96, 72], ⟨areaIndex (0,4,5), true, (4177/12500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,5), true, (4177/12500)⟩, ⟨areaIndex (0,3,7), true, (314807/1000000)⟩, ⟨areaIndex (0,3,1), true, (62679/200000)⟩, ⟨areaIndex (4,7,9), true, (98601/1000000)⟩, ⟨areaIndex (5,7,8), true, (32797/200000)⟩, ⟨areaIndex (3,5,7), true, (160737/1000000)⟩, ⟨areaIndex (4,6,7), true, (118107/1000000)⟩, ⟨areaIndex (5,6,7), true, (13059/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [100, 92, 13], ⟨areaIndex (0,4,8), true, (149543/500000)⟩⟩, ⟨.polynomial 40, [11, 35, 4], ⟨areaIndex (0,4,9), true, (7/20)⟩⟩, ⟨.polynomial 41, [99, 14, 9], ⟨areaIndex (0,5,6), true, (7901/25000)⟩⟩, ⟨.polynomial 42, [28, 95, 12], ⟨areaIndex (0,1,8), true, (333003/1000000)⟩⟩, ⟨.polynomial 43, [16, 38, 61], ⟨areaIndex (0,6,9), true, (314807/1000000)⟩⟩, ⟨.polynomial 44, [25, 24, 64], ⟨areaIndex (3,1,9), true, (192971/500000)⟩⟩, ⟨.polynomial 45, [76, 9, 65], ⟨areaIndex (4,1,9), true, (284601/1000000)⟩⟩, ⟨.polynomial 46, [72, 11, 15], ⟨areaIndex (5,1,8), true, (400663/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,1,8), true, (400663/1000000)⟩, ⟨areaIndex (4,1,9), true, (284601/1000000)⟩, ⟨areaIndex (3,1,9), true, (192971/500000)⟩, ⟨areaIndex (0,6,9), true, (314807/1000000)⟩, ⟨areaIndex (0,1,8), true, (333003/1000000)⟩, ⟨areaIndex (0,5,6), true, (7901/25000)⟩, ⟨areaIndex (0,4,9), true, (7/20)⟩, ⟨areaIndex (0,4,8), true, (149543/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [16, 67, 25], ⟨areaIndex (1,8,9), true, (36557/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [65, 25, 109, 44, 103, 29, 79], ⟨areaIndex (1,6,7), true, (25267/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [65, 25, 7, 45, 12, 46], ⟨areaIndex (0,1,6), true, (1257/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 26, 8, 46, 10, 95, 83], ⟨areaIndex (4,6,8), true, (66973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [67, 17, 109, 13, 113, 33], ⟨areaIndex (0,7,9), true, (56283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 18, 110, 14, 106, 7, 77], ⟨areaIndex (1,7,9), true, (62041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,9, false⟩, [68, 93, 3, 49, 67, 107], ⟨areaIndex (0,6,9), false, (575219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [69, 94, 4, 50, 116, 9], ⟨areaIndex (3,6,9), true, (158163/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,6,9), true, (158163/1000000)⟩, ⟨areaIndex (0,6,9), false, (575219/1000000)⟩, ⟨areaIndex (1,7,9), true, (62041/500000)⟩, ⟨areaIndex (0,7,9), true, (56283/500000)⟩, ⟨areaIndex (4,6,8), true, (66973/500000)⟩, ⟨areaIndex (0,1,6), true, (1257/10000)⟩, ⟨areaIndex (1,6,7), true, (25267/250000)⟩, ⟨areaIndex (1,8,9), true, (36557/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 95, 5, 51, 16, 102, 90], ⟨areaIndex (4,5,6), true, (22189/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [71, 96, 6, 52, 15, 100, 10], ⟨areaIndex (4,6,9), true, (215303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [72, 97, 7, 53, 114, 42, 10], ⟨areaIndex (5,6,8), true, (229129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,9, false⟩, [73, 98, 8, 54, 67, 62], ⟨areaIndex (1,6,9), false, (54591/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 99, 9, 55, 109, 43, 11], ⟨areaIndex (6,8,9), true, (5591/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 2, 113, 18, 127, 54], ⟨areaIndex (0,3,6), true, (27171/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [72, 3, 114, 19, 58, 18], ⟨areaIndex (0,1,6), true, (131511/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [73, 4, 115, 20, 76, 52, 46], ⟨areaIndex (3,6,9), false, (100177/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,9), false, (100177/250000)⟩, ⟨areaIndex (0,1,6), true, (131511/1000000)⟩, ⟨areaIndex (0,3,6), true, (27171/250000)⟩, ⟨areaIndex (6,8,9), true, (5591/25000)⟩, ⟨areaIndex (1,6,9), false, (54591/100000)⟩, ⟨areaIndex (5,6,8), true, (229129/1000000)⟩, ⟨areaIndex (4,6,9), true, (215303/1000000)⟩, ⟨areaIndex (4,5,6), true, (22189/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [9, 81, 11, 36, 130, 39, 53], ⟨areaIndex (3,5,7), true, (217091/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [10, 82, 12, 37, 126, 9], ⟨areaIndex (3,7,9), true, (28631/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 83, 13, 38, 26, 9, 97], ⟨areaIndex (4,5,7), true, (9283/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [12, 84, 14, 39, 25, 9], ⟨areaIndex (4,7,9), true, (617/6250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [13, 85, 15, 40, 124, 9, 56], ⟨areaIndex (5,7,8), true, (28151/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [76, 8, 24, 121, 79, 50], ⟨areaIndex (0,5,6), false, (274177/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 95, 100, 3, 130, 27, 7], ⟨areaIndex (0,6,7), true, (5559/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [73, 96, 101, 4, 47, 46, 110], ⟨areaIndex (3,6,7), true, (21897/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,6,7), true, (21897/200000)⟩, ⟨areaIndex (0,6,7), true, (5559/40000)⟩, ⟨areaIndex (0,5,6), false, (274177/500000)⟩, ⟨areaIndex (5,7,8), true, (28151/125000)⟩, ⟨areaIndex (4,7,9), true, (617/6250)⟩, ⟨areaIndex (4,5,7), true, (9283/62500)⟩, ⟨areaIndex (3,7,9), true, (28631/200000)⟩, ⟨areaIndex (3,5,7), true, (217091/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [74, 97, 102, 5, 20, 13, 41], ⟨areaIndex (6,7,8), true, (35453/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [13, 90, 19, 23, 118, 49, 116], ⟨areaIndex (3,4,7), true, (35541/200000)⟩⟩, ⟨.polynomial 48, [12, 11, 113], ⟨areaIndex (0,3,1), true, (66639/200000)⟩⟩, ⟨.polynomial 49, [45, 132, 8], ⟨areaIndex (0,4,5), true, (48711/125000)⟩⟩, ⟨.polynomial 50, [136, 128, 24], ⟨areaIndex (0,4,8), true, (159973/500000)⟩⟩, ⟨.polynomial 51, [134, 6, 44], ⟨areaIndex (0,5,6), true, (336447/1000000)⟩⟩, ⟨.polynomial 52, [88, 0, 130], ⟨areaIndex (5,6,8), false, (55881/125000)⟩⟩, ⟨.polynomial 53, [89, 136, 10], ⟨areaIndex (0,7,8), false, (558287/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,7,8), false, (558287/1000000)⟩, ⟨areaIndex (5,6,8), false, (55881/125000)⟩, ⟨areaIndex (0,5,6), true, (336447/1000000)⟩, ⟨areaIndex (0,4,8), true, (159973/500000)⟩, ⟨areaIndex (0,4,5), true, (48711/125000)⟩, ⟨areaIndex (0,3,1), true, (66639/200000)⟩, ⟨areaIndex (3,4,7), true, (35541/200000)⟩, ⟨areaIndex (6,7,8), true, (35453/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [9, 27, 97], ⟨areaIndex (0,6,9), true, (344541/1000000)⟩⟩, ⟨.polynomial 55, [10, 133, 8], ⟨areaIndex (0,7,8), true, (373787/1000000)⟩⟩, ⟨.polynomial 56, [17, 62, 107], ⟨areaIndex (3,5,1), true, (475913/1000000)⟩⟩, ⟨.polynomial 57, [63, 17, 29], ⟨areaIndex (3,1,9), true, (433059/1000000)⟩⟩, ⟨.polynomial 58, [114, 16, 30], ⟨areaIndex (4,1,9), true, (157901/500000)⟩⟩, ⟨.polynomial 59, [110, 16, 53], ⟨areaIndex (5,1,8), true, (230943/500000)⟩⟩, ⟨.polynomial 60, [36, 32, 103], ⟨areaIndex (1,6,9), true, (6363/20000)⟩⟩, ⟨.polynomial 2, [153, 140, 12, 68, 100], ⟨areaIndex (0,5,1), true, (4797/40000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,1), true, (4797/40000)⟩, ⟨areaIndex (1,6,9), true, (6363/20000)⟩, ⟨areaIndex (5,1,8), true, (230943/500000)⟩, ⟨areaIndex (4,1,9), true, (157901/500000)⟩, ⟨areaIndex (3,1,9), true, (433059/1000000)⟩, ⟨areaIndex (3,5,1), true, (475913/1000000)⟩, ⟨areaIndex (0,7,8), true, (373787/1000000)⟩, ⟨areaIndex (0,6,9), true, (344541/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [81, 7, 149, 140, 95], ⟨areaIndex (0,3,6), true, (27961/250000)⟩⟩, ⟨.polynomial 62, [146, 138, 70, 7, 99], ⟨areaIndex (0,7,9), true, (5993/50000)⟩⟩, ⟨.polynomial 5, [157, 74, 156, 137, 95], ⟨areaIndex (0,3,8), true, (97783/1000000)⟩⟩, ⟨.polynomial 6, [2, 7, 152, 130, 105], ⟨areaIndex (3,6,9), true, (8559/50000)⟩⟩, ⟨.polynomial 9, [158, 123, 73, 138, 104], ⟨areaIndex (3,5,9), true, (5647/50000)⟩⟩, ⟨.polynomial 10, [149, 124, 74, 125, 105], ⟨areaIndex (5,8,9), true, (27037/250000)⟩⟩, ⟨.polynomial 12, [139, 7, 133, 9, 97], ⟨areaIndex (4,1,6), true, (119129/500000)⟩⟩, ⟨.polynomial 63, [0, 41, 125, 8, 96], ⟨areaIndex (1,6,7), true, (6423/62500)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,7), true, (6423/62500)⟩, ⟨areaIndex (4,1,6), true, (119129/500000)⟩, ⟨areaIndex (5,8,9), true, (27037/250000)⟩, ⟨areaIndex (3,5,9), true, (5647/50000)⟩, ⟨areaIndex (3,6,9), true, (8559/50000)⟩, ⟨areaIndex (0,3,8), true, (97783/1000000)⟩, ⟨areaIndex (0,7,9), true, (5993/50000)⟩, ⟨areaIndex (0,3,6), true, (27961/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [7, 9, 15, 135, 32], ⟨areaIndex (0,1,6), true, (42191/250000)⟩⟩, ⟨.polynomial 64, [136, 36, 133, 10, 33], ⟨areaIndex (1,6,8), true, (125743/1000000)⟩⟩, ⟨.polynomial 14, [7, 130, 154, 142, 109], ⟨areaIndex (3,5,8), true, (97791/1000000)⟩⟩, ⟨.polynomial 15, [8, 81, 148, 143, 110], ⟨areaIndex (3,8,9), true, (99661/1000000)⟩⟩, ⟨.polynomial 65, [1, 2, 136, 14, 21], ⟨areaIndex (3,1,8), true, (15449/125000)⟩⟩, ⟨.polynomial 17, [162, 125, 154, 8, 104], ⟨areaIndex (0,5,9), true, (108761/1000000)⟩⟩, ⟨.polynomial 18, [147, 159, 132, 168, 28, 14, 114], ⟨areaIndex (3,1,7), true, (181629/1000000)⟩⟩, ⟨.polynomial 19, [31, 1, 120, 169, 11, 160, 33], ⟨areaIndex (3,7,9), true, (2632/15625)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,7,9), true, (2632/15625)⟩, ⟨areaIndex (3,1,7), true, (181629/1000000)⟩, ⟨areaIndex (0,5,9), true, (108761/1000000)⟩, ⟨areaIndex (3,1,8), true, (15449/125000)⟩, ⟨areaIndex (3,8,9), true, (99661/1000000)⟩, ⟨areaIndex (3,5,8), true, (97791/1000000)⟩, ⟨areaIndex (1,6,8), true, (125743/1000000)⟩, ⟨areaIndex (0,1,6), true, (42191/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [70, 2, 121, 28, 46, 161, 34], ⟨areaIndex (4,7,9), true, (12603/100000)⟩⟩, ⟨.polynomial 21, [32, 3, 44, 162, 122, 161, 35], ⟨areaIndex (7,8,9), true, (183757/1000000)⟩⟩, ⟨.polynomial 22, [151, 158, 11, 15, 145, 29, 115], ⟨areaIndex (3,4,6), true, (983/8000)⟩⟩, ⟨.polynomial 67, [74, 16, 35, 163, 42, 159, 27], ⟨areaIndex (3,5,6), true, (1191/6250)⟩⟩, ⟨.polynomial 24, [147, 157, 21, 17, 24, 160, 117], ⟨areaIndex (3,6,9), true, (36103/200000)⟩⟩, ⟨.polynomial 68, [148, 158, 145, 162, 8, 28, 122], ⟨areaIndex (1,6,8), true, (27587/200000)⟩⟩, ⟨.polynomial 69, [32, 9, 162, 27, 166, 149, 31], ⟨areaIndex (0,3,1), true, (336393/1000000)⟩⟩, ⟨.polynomial 26, [128, 0, 21, 150, 30, 8, 114], ⟨areaIndex (0,6,7), true, (38047/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,6,7), true, (38047/250000)⟩, ⟨areaIndex (0,3,1), true, (336393/1000000)⟩, ⟨areaIndex (1,6,8), true, (27587/200000)⟩, ⟨areaIndex (3,6,9), true, (36103/200000)⟩, ⟨areaIndex (3,5,6), true, (1191/6250)⟩, ⟨areaIndex (3,4,6), true, (983/8000)⟩, ⟨areaIndex (7,8,9), true, (183757/1000000)⟩, ⟨areaIndex (4,7,9), true, (12603/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [1, 7, 165, 38, 173, 142, 115], ⟨areaIndex (0,4,7), true, (178933/1000000)⟩⟩, ⟨.polynomial 71, [2, 135, 29, 170, 166, 48, 126], ⟨areaIndex (5,1,7), true, (109311/1000000)⟩⟩, ⟨.polynomial 30, [146, 168, 170, 144, 37, 0, 126], ⟨areaIndex (1,7,8), true, (3919/25000)⟩⟩, ⟨.polynomial 31, [181, 132, 22, 3, 13, 43, 128], ⟨areaIndex (5,6,7), true, (55781/500000)⟩⟩, ⟨.polynomial 72, [40, 10, 148, 26, 39, 138, 126], ⟨areaIndex (4,7,9), true, (128363/1000000)⟩⟩, ⟨.polynomial 73, [28, 177, 10], ⟨areaIndex (0,3,4), true, (327719/1000000)⟩⟩, ⟨.polynomial 36, [29, 21, 157], ⟨areaIndex (0,3,1), true, (46701/125000)⟩⟩, ⟨.polynomial 37, [30, 7, 47], ⟨areaIndex (0,3,7), true, (373517/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,7), true, (373517/1000000)⟩, ⟨areaIndex (0,3,1), true, (46701/125000)⟩, ⟨areaIndex (0,3,4), true, (327719/1000000)⟩, ⟨areaIndex (4,7,9), true, (128363/1000000)⟩, ⟨areaIndex (5,6,7), true, (55781/500000)⟩, ⟨areaIndex (1,7,8), true, (3919/25000)⟩, ⟨areaIndex (5,1,7), true, (109311/1000000)⟩, ⟨areaIndex (0,4,7), true, (178933/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [31, 133, 11], ⟨areaIndex (0,6,9), false, (546971/1000000)⟩⟩, ⟨.polynomial 75, [134, 31, 17], ⟨areaIndex (0,3,7), false, (275511/500000)⟩⟩, ⟨.polynomial 38, [9, 179, 55], ⟨areaIndex (0,4,5), true, (420461/1000000)⟩⟩, ⟨.polynomial 41, [180, 11, 7], ⟨areaIndex (0,5,6), true, (1427/4000)⟩⟩, ⟨.polynomial 42, [27, 176, 14], ⟨areaIndex (0,1,8), true, (399699/1000000)⟩⟩, ⟨.polynomial 76, [13, 177, 52], ⟨areaIndex (0,7,8), true, (387/1000)⟩⟩, ⟨.polynomial 43, [14, 36, 143], ⟨areaIndex (0,6,9), true, (45631/125000)⟩⟩, ⟨.polynomial 44, [24, 23, 73], ⟨areaIndex (3,1,9), true, (474159/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,1,9), true, (474159/1000000)⟩, ⟨areaIndex (0,6,9), true, (45631/125000)⟩, ⟨areaIndex (0,7,8), true, (387/1000)⟩, ⟨areaIndex (0,1,8), true, (399699/1000000)⟩, ⟨areaIndex (0,5,6), true, (1427/4000)⟩, ⟨areaIndex (0,4,5), true, (420461/1000000)⟩, ⟨areaIndex (0,3,7), false, (275511/500000)⟩, ⟨areaIndex (0,6,9), false, (546971/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 77, [61, 158, 14], ⟨areaIndex (4,5,1), true, (350839/1000000)⟩⟩, ⟨.polynomial 46, [15, 60, 14], ⟨areaIndex (5,1,8), true, (491279/1000000)⟩⟩, ⟨.polynomial 78, [34, 76, 147], ⟨areaIndex (1,6,9), true, (6397/20000)⟩⟩, ⟨.polynomial 47, [16, 77, 25], ⟨areaIndex (1,8,9), true, (464599/1000000)⟩⟩, ⟨.polynomial 79, [3], ⟨areaIndex (3,4,1), false, (649161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [148, 68, 190, 13, 56, 177, 165], ⟨areaIndex (4,7,8), true, (14921/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [149, 69, 191, 14, 187, 6, 158], ⟨areaIndex (1,7,9), true, (66721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [149, 174, 38, 46, 12, 181, 6], ⟨areaIndex (4,5,6), true, (101937/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,5,6), true, (101937/500000)⟩, ⟨areaIndex (1,7,9), true, (66721/500000)⟩, ⟨areaIndex (4,7,8), true, (14921/100000)⟩, ⟨areaIndex (3,4,1), false, (649161/1000000)⟩, ⟨areaIndex (1,8,9), true, (464599/1000000)⟩, ⟨areaIndex (1,6,9), true, (6397/20000)⟩, ⟨areaIndex (5,1,8), true, (491279/1000000)⟩, ⟨areaIndex (4,5,1), true, (350839/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [150, 175, 39, 47, 192, 37, 6], ⟨areaIndex (5,6,8), true, (49697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [151, 176, 40, 48, 186, 37, 5], ⟨areaIndex (6,8,9), true, (245253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [16, 66, 26, 49, 61, 182, 4], ⟨areaIndex (4,6,8), true, (74751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [17, 67, 27, 50, 37, 46, 161], ⟨areaIndex (5,6,9), true, (50819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [150, 3, 192, 16, 153, 47, 40], ⟨areaIndex (3,6,9), false, (356103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [151, 72, 15, 198, 39, 190], ⟨areaIndex (0,7,9), true, (121657/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [21, 159, 0, 30, 208, 34, 49], ⟨areaIndex (3,5,7), true, (229/1000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [22, 160, 1, 31, 20, 7, 174], ⟨areaIndex (4,5,7), true, (173337/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,5,7), true, (173337/1000000)⟩, ⟨areaIndex (3,5,7), true, (229/1000)⟩, ⟨areaIndex (0,7,9), true, (121657/1000000)⟩, ⟨areaIndex (3,6,9), false, (356103/1000000)⟩, ⟨areaIndex (5,6,9), true, (50819/500000)⟩, ⟨areaIndex (4,6,8), true, (74751/500000)⟩, ⟨areaIndex (6,8,9), true, (245253/1000000)⟩, ⟨areaIndex (5,6,8), true, (49697/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [23, 161, 2, 32, 200, 7, 50], ⟨areaIndex (5,7,8), true, (59743/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [152, 7, 18, 197, 54, 206], ⟨areaIndex (0,3,6), true, (114361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [153, 8, 19, 198, 156, 44], ⟨areaIndex (0,5,6), false, (526701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [154, 9, 20, 199, 22, 200], ⟨areaIndex (0,1,6), true, (11021/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [155, 10, 21, 200, 155], ⟨areaIndex (0,6,9), false, (269121/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [151, 35, 179, 5, 31, 215, 30], ⟨areaIndex (0,3,7), true, (5009/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [152, 36, 180, 6, 210, 26, 2], ⟨areaIndex (0,6,7), true, (20089/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [153, 37, 181, 7, 74, 207, 26], ⟨areaIndex (0,7,8), true, (404401/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,7,8), true, (404401/1000000)⟩, ⟨areaIndex (0,6,7), true, (20089/125000)⟩, ⟨areaIndex (0,3,7), true, (5009/12500)⟩, ⟨areaIndex (0,6,9), false, (269121/500000)⟩, ⟨areaIndex (0,1,6), true, (11021/62500)⟩, ⟨areaIndex (0,5,6), false, (526701/1000000)⟩, ⟨areaIndex (0,3,6), true, (114361/1000000)⟩, ⟨areaIndex (5,7,8), true, (59743/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [154, 38, 182, 8, 45, 44, 191], ⟨areaIndex (3,6,7), true, (28609/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [155, 39, 183, 9, 14, 16, 43], ⟨areaIndex (6,7,8), true, (157993/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [155, 19, 37, 184, 59, 23], ⟨areaIndex (1,6,7), true, (106917/1000000)⟩⟩, ⟨.polynomial 80, [5, 212, 12], ⟨areaIndex (0,3,5), true, (4517/6250)⟩⟩, ⟨.polynomial 48, [10, 8, 195], ⟨areaIndex (0,3,1), true, (383697/1000000)⟩⟩, ⟨.polynomial 81, [170, 15, 53], ⟨areaIndex (0,3,7), false, (21969/40000)⟩⟩, ⟨.polynomial 81, [171, 8, 16], ⟨areaIndex (3,7,9), false, (316953/1000000)⟩⟩, ⟨.polynomial 49, [46, 216, 15], ⟨areaIndex (0,4,5), true, (44527/100000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,5), true, (44527/100000)⟩, ⟨areaIndex (3,7,9), false, (316953/1000000)⟩, ⟨areaIndex (0,3,7), false, (21969/40000)⟩, ⟨areaIndex (0,3,1), true, (383697/1000000)⟩, ⟨areaIndex (0,3,5), true, (4517/6250)⟩, ⟨areaIndex (1,6,7), true, (106917/1000000)⟩, ⟨areaIndex (6,7,8), true, (157993/1000000)⟩, ⟨areaIndex (3,6,7), true, (28609/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [220, 212, 21], ⟨areaIndex (0,4,8), true, (167751/500000)⟩⟩, ⟨.polynomial 51, [218, 10, 45], ⟨areaIndex (0,5,6), true, (182637/500000)⟩⟩, ⟨.polynomial 52, [172, 0, 214], ⟨areaIndex (5,6,8), false, (418221/1000000)⟩⟩, ⟨.polynomial 53, [220, 11, 18], ⟨areaIndex (0,5,8), true, (736373/1000000)⟩⟩, ⟨.polynomial 53, [174, 221, 19], ⟨areaIndex (0,7,8), false, (544523/1000000)⟩⟩, ⟨.polynomial 53, [175, 222, 13], ⟨areaIndex (5,7,8), false, (189547/500000)⟩⟩, ⟨.polynomial 54, [15, 24, 183], ⟨areaIndex (0,6,9), true, (375369/1000000)⟩⟩, ⟨.polynomial 55, [16, 219, 13], ⟨areaIndex (0,7,8), true, (82341/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,7,8), true, (82341/200000)⟩, ⟨areaIndex (0,6,9), true, (375369/1000000)⟩, ⟨areaIndex (5,7,8), false, (189547/500000)⟩, ⟨areaIndex (0,7,8), false, (544523/1000000)⟩, ⟨areaIndex (0,5,8), true, (736373/1000000)⟩, ⟨areaIndex (5,6,8), false, (418221/1000000)⟩, ⟨areaIndex (0,5,6), true, (182637/500000)⟩, ⟨areaIndex (0,4,8), true, (167751/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [3, 220, 14], ⟨areaIndex (0,6,7), false, (29353/100000)⟩⟩, ⟨.polynomial 82, [176, 221, 2], ⟨areaIndex (6,8,9), false, (204063/500000)⟩⟩, ⟨.polynomial 83, [2, 28, 64], ⟨areaIndex (0,8,9), true, (717119/1000000)⟩⟩, ⟨.polynomial 57, [68, 67, 36], ⟨areaIndex (3,1,9), true, (483519/1000000)⟩⟩, ⟨.polynomial 84, [28, 202, 58], ⟨areaIndex (4,5,1), true, (11739/31250)⟩⟩, ⟨.polynomial 60, [18, 38, 190], ⟨areaIndex (1,6,9), true, (333359/1000000)⟩⟩, ⟨.polynomial 2, [18, 227, 17, 72, 187], ⟨areaIndex (0,5,1), true, (129799/1000000)⟩⟩, ⟨.polynomial 3, [19, 227, 84, 13, 185], ⟨areaIndex (0,3,6), true, (58717/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,6), true, (58717/500000)⟩, ⟨areaIndex (0,5,1), true, (129799/1000000)⟩, ⟨areaIndex (1,6,9), true, (333359/1000000)⟩, ⟨areaIndex (4,5,1), true, (11739/31250)⟩, ⟨areaIndex (3,1,9), true, (483519/1000000)⟩, ⟨areaIndex (0,8,9), true, (717119/1000000)⟩, ⟨areaIndex (6,8,9), false, (204063/500000)⟩, ⟨areaIndex (0,6,7), false, (29353/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 5, [243, 77, 20, 223, 181], ⟨areaIndex (0,3,8), true, (101339/1000000)⟩⟩, ⟨.polynomial 85, [21, 24, 1, 34, 19], ⟨areaIndex (3,5,6), true, (199549/1000000)⟩⟩, ⟨.polynomial 86, [222, 6, 221, 77, 45], ⟨areaIndex (3,8,9), true, (102181/1000000)⟩⟩, ⟨.polynomial 87, [218, 0, 7, 215, 38], ⟨areaIndex (3,1,8), true, (152961/1000000)⟩⟩, ⟨.polynomial 10, [16, 211, 78, 212, 192], ⟨areaIndex (5,8,9), true, (113909/1000000)⟩⟩, ⟨.polynomial 88, [19, 217, 233, 3, 18], ⟨areaIndex (0,3,6), true, (125599/1000000)⟩⟩, ⟨.polynomial 89, [0, 199, 15, 29, 13], ⟨areaIndex (3,6,9), true, (37227/200000)⟩⟩, ⟨.polynomial 90, [235, 0, 16, 219, 13], ⟨areaIndex (0,3,6), true, (2559/20000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,3,6), true, (2559/20000)⟩, ⟨areaIndex (3,6,9), true, (37227/200000)⟩, ⟨areaIndex (0,3,6), true, (125599/1000000)⟩, ⟨areaIndex (5,8,9), true, (113909/1000000)⟩, ⟨areaIndex (3,1,8), true, (152961/1000000)⟩, ⟨areaIndex (3,8,9), true, (102181/1000000)⟩, ⟨areaIndex (3,5,6), true, (199549/1000000)⟩, ⟨areaIndex (0,3,8), true, (101339/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 91, [241, 78, 16, 206, 18], ⟨areaIndex (0,7,9), true, (146079/1000000)⟩⟩, ⟨.polynomial 92, [17, 202, 0, 31, 16], ⟨areaIndex (7,8,9), true, (209069/1000000)⟩⟩, ⟨.polynomial 16, [25, 5, 15, 218, 196], ⟨areaIndex (4,8,9), true, (119691/1000000)⟩⟩, ⟨.polynomial 93, [240, 6, 16, 211, 187], ⟨areaIndex (0,5,9), true, (14001/125000)⟩⟩, ⟨.polynomial 19, [35, 0, 205, 32, 5, 245, 41], ⟨areaIndex (3,7,9), true, (184813/1000000)⟩⟩, ⟨.polynomial 67, [73, 12, 36, 25, 46, 241, 24], ⟨areaIndex (3,5,6), true, (53657/250000)⟩⟩, ⟨.polynomial 24, [229, 19, 16, 13, 18, 242, 49], ⟨areaIndex (0,1,8), true, (16337/40000)⟩⟩, ⟨.polynomial 94, [38, 20, 208, 14, 2, 243, 26], ⟨areaIndex (3,6,9), true, (9979/50000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,6,9), true, (9979/50000)⟩, ⟨areaIndex (0,1,8), true, (16337/40000)⟩, ⟨areaIndex (3,5,6), true, (53657/250000)⟩, ⟨areaIndex (3,7,9), true, (184813/1000000)⟩, ⟨areaIndex (0,5,9), true, (14001/125000)⟩, ⟨areaIndex (4,8,9), true, (119691/1000000)⟩, ⟨areaIndex (7,8,9), true, (209069/1000000)⟩, ⟨areaIndex (0,7,9), true, (146079/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [231, 21, 228, 245, 12, 25, 205], ⟨areaIndex (1,6,8), true, (158171/1000000)⟩⟩, ⟨.polynomial 27, [245, 21, 22, 232, 26, 13, 23], ⟨areaIndex (0,3,1), true, (207137/500000)⟩⟩, ⟨.polynomial 95, [34, 230, 226, 10, 33, 4, 204], ⟨areaIndex (3,4,6), true, (5719/40000)⟩⟩, ⟨.polynomial 96, [60, 11, 10, 234, 248, 42, 54], ⟨areaIndex (0,1,7), true, (57991/500000)⟩⟩, ⟨.polynomial 71, [2, 218, 24, 253, 249, 53, 209], ⟨areaIndex (5,1,7), true, (124851/1000000)⟩⟩, ⟨.polynomial 30, [229, 1, 33, 227, 36, 0, 209], ⟨areaIndex (1,7,8), true, (175589/1000000)⟩⟩, ⟨.polynomial 97, [215, 7, 13, 5, 31, 0, 198], ⟨areaIndex (0,6,7), true, (184057/1000000)⟩⟩, ⟨.polynomial 98, [35, 216, 18, 0, 11, 45, 206], ⟨areaIndex (5,6,7), true, (61121/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,7), true, (61121/500000)⟩, ⟨areaIndex (0,6,7), true, (184057/1000000)⟩, ⟨areaIndex (1,7,8), true, (175589/1000000)⟩, ⟨areaIndex (5,1,7), true, (124851/1000000)⟩, ⟨areaIndex (0,1,7), true, (57991/500000)⟩, ⟨areaIndex (3,4,6), true, (5719/40000)⟩, ⟨areaIndex (0,3,1), true, (207137/500000)⟩, ⟨areaIndex (1,6,8), true, (158171/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 99, [40, 7, 27, 252, 25, 61, 37], ⟨areaIndex (0,4,1), true, (298333/1000000)⟩⟩, ⟨.polynomial 100, [66, 253, 16, 8, 254, 47, 31], ⟨areaIndex (0,1,7), true, (123023/1000000)⟩⟩, ⟨.polynomial 33, [46, 219, 259, 10, 52, 62, 53], ⟨areaIndex (3,5,7), true, (58757/250000)⟩⟩, ⟨.polynomial 101, [9, 220, 242, 18, 19, 68, 44], ⟨areaIndex (0,1,6), true, (218287/1000000)⟩⟩, ⟨.polynomial 102, [3, 18, 234, 33, 2, 17, 204], ⟨areaIndex (0,4,7), true, (208389/1000000)⟩⟩, ⟨.polynomial 103, [220, 21, 43], ⟨areaIndex (3,5,6), false, (383271/1000000)⟩⟩, ⟨.polynomial 104, [56, 263, 3], ⟨areaIndex (0,3,5), true, (182187/250000)⟩⟩, ⟨.polynomial 36, [23, 3, 246], ⟨areaIndex (0,3,1), true, (439237/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,1), true, (439237/1000000)⟩, ⟨areaIndex (0,3,5), true, (182187/250000)⟩, ⟨areaIndex (3,5,6), false, (383271/1000000)⟩, ⟨areaIndex (0,4,7), true, (208389/1000000)⟩, ⟨areaIndex (0,1,6), true, (218287/1000000)⟩, ⟨areaIndex (3,5,7), true, (58757/250000)⟩, ⟨areaIndex (0,1,7), true, (123023/1000000)⟩, ⟨areaIndex (0,4,1), true, (298333/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [24, 9, 55], ⟨areaIndex (0,3,7), true, (426443/1000000)⟩⟩, ⟨.polynomial 75, [222, 24, 20], ⟨areaIndex (0,3,7), false, (254219/500000)⟩⟩, ⟨.polynomial 75, [1, 25, 21], ⟨areaIndex (0,3,9), true, (151467/200000)⟩⟩, ⟨.polynomial 38, [6, 268, 67], ⟨areaIndex (0,4,5), true, (237363/500000)⟩⟩, ⟨.polynomial 41, [269, 13, 12], ⟨areaIndex (0,5,6), true, (399299/1000000)⟩⟩, ⟨.polynomial 43, [14, 28, 230], ⟨areaIndex (0,6,9), true, (13223/31250)⟩⟩, ⟨.polynomial 77, [70, 244, 17], ⟨areaIndex (4,5,1), true, (97797/250000)⟩⟩, ⟨.polynomial 105, [79, 9], ⟨areaIndex (3,4,5), true, (127491/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,4,5), true, (127491/1000000)⟩, ⟨areaIndex (4,5,1), true, (97797/250000)⟩, ⟨areaIndex (0,6,9), true, (13223/31250)⟩, ⟨areaIndex (0,5,6), true, (399299/1000000)⟩, ⟨areaIndex (0,4,5), true, (237363/500000)⟩, ⟨areaIndex (0,3,9), true, (151467/200000)⟩, ⟨areaIndex (0,3,7), false, (254219/500000)⟩, ⟨areaIndex (0,3,7), true, (426443/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [231, 26, 3, 32, 8, 41], ⟨areaIndex (0,1,6), true, (27381/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [231, 256, 0, 33, 5, 1, 2], ⟨areaIndex (4,5,6), true, (113771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [8, 65, 19, 34, 11, 15], ⟨areaIndex (3,5,6), true, (223167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [9, 66, 20, 35, 8, 30], ⟨areaIndex (3,6,9), true, (54241/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [233, 0, 6, 36, 233], ⟨areaIndex (0,6,9), false, (30901/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [234, 1, 7, 37, 234], ⟨areaIndex (3,6,9), false, (72061/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,6, false⟩, [1, 239, 37, 23, 38, 0], ⟨areaIndex (3,6,7), false, (62397/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 240, 38, 24, 11, 5, 254], ⟨areaIndex (4,5,7), true, (102277/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,5,7), true, (102277/500000)⟩, ⟨areaIndex (3,6,7), false, (62397/500000)⟩, ⟨areaIndex (3,6,9), false, (72061/250000)⟩, ⟨areaIndex (0,6,9), false, (30901/62500)⟩, ⟨areaIndex (3,6,9), true, (54241/250000)⟩, ⟨areaIndex (3,5,6), true, (223167/1000000)⟩, ⟨areaIndex (4,5,6), true, (113771/500000)⟩, ⟨areaIndex (0,1,6), true, (27381/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [226, 27, 254, 0, 29, 5, 263], ⟨areaIndex (3,6,7), true, (15609/125000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,6,7), true, (15609/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAPR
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
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 0) (u := 2) (low := (15609/125000)) (high := (62397/500000))
    hstate28 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmpm
