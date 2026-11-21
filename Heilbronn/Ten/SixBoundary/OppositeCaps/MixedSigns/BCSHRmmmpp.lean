module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the BC/SH route rmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmpp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (7,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,4) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf4 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,2,4) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,9) true) :: tb8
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
  have hf10 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb11 := (Bracket.fact (4,6,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,0) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb13 := (Bracket.fact (7,8,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb14 := (Bracket.fact (7,8,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb15 := (Bracket.fact (7,8,1) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb16 := (Bracket.fact (6,5,3) false) :: tb15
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (279/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,8,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (105001787101/607420000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,9), true, (347/500)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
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
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (5,4,8,3,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 9 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 5 8 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 7 9 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 3 9 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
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
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 5 4 8 3 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 55, 37], ⟨areaIndex (0,5,6), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [10, 56, 33], ⟨areaIndex (0,6,9), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [11, 57, 47], ⟨areaIndex (3,6,9), false, (46733/100000)⟩⟩, ⟨.polynomial 2, [60, 50, 59, 52, 12], ⟨areaIndex (0,5,1), true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [58, 53, 56, 54, 16], ⟨areaIndex (0,7,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [62, 45, 58, 47, 18], ⟨areaIndex (3,5,8), true, (117951/1000000)⟩⟩, ⟨.polynomial 5, [64, 42, 61, 47, 17], ⟨areaIndex (3,4,6), true, (99119/1000000)⟩⟩, ⟨.polynomial 6, [64, 43, 62, 45, 18], ⟨areaIndex (3,5,6), true, (157597/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,5,6), true, (157597/1000000)⟩, ⟨areaIndex (3,4,6), true, (99119/1000000)⟩, ⟨areaIndex (3,5,8), true, (117951/1000000)⟩, ⟨areaIndex (0,7,9), true, (103239/1000000)⟩, ⟨areaIndex (0,5,1), true, (107811/1000000)⟩, ⟨areaIndex (3,6,9), false, (46733/100000)⟩, ⟨areaIndex (0,6,9), false, (65333/100000)⟩, ⟨areaIndex (0,5,6), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [63, 43, 60, 44, 19], ⟨areaIndex (3,6,9), true, (68553/500000)⟩⟩, ⟨.polynomial 8, [50, 34, 48, 36, 9], ⟨areaIndex (3,4,7), true, (48253/500000)⟩⟩, ⟨.polynomial 9, [67, 38, 59, 52, 18], ⟨areaIndex (3,5,9), true, (22037/200000)⟩⟩, ⟨.polynomial 10, [67, 37, 58, 52, 13], ⟨areaIndex (0,4,1), true, (170017/1000000)⟩⟩, ⟨.polynomial 11, [67, 30, 57, 48, 9], ⟨areaIndex (0,1,6), true, (111043/1000000)⟩⟩, ⟨.polynomial 12, [65, 36, 60, 2, 15], ⟨areaIndex (0,5,9), true, (10839/100000)⟩⟩, ⟨.polynomial 13, [55, 64, 41, 71, 4, 10, 22], ⟨areaIndex (3,1,7), true, (82911/500000)⟩⟩, ⟨.polynomial 14, [49, 1, 30, 72, 6, 65, 14], ⟨areaIndex (3,7,9), true, (15817/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,7,9), true, (15817/125000)⟩, ⟨areaIndex (3,1,7), true, (82911/500000)⟩, ⟨areaIndex (0,5,9), true, (10839/100000)⟩, ⟨areaIndex (0,1,6), true, (111043/1000000)⟩, ⟨areaIndex (0,4,1), true, (170017/1000000)⟩, ⟨areaIndex (3,5,9), true, (22037/200000)⟩, ⟨areaIndex (3,4,7), true, (48253/500000)⟩, ⟨areaIndex (3,6,9), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [31, 72, 11, 52, 61, 1, 18], ⟨areaIndex (0,6,7), true, (14821/125000)⟩⟩, ⟨.polynomial 16, [5, 1, 44, 69, 65, 56, 19], ⟨areaIndex (0,4,7), true, (148017/1000000)⟩⟩, ⟨.polynomial 17, [75, 33, 7, 1, 4, 52, 27], ⟨areaIndex (5,6,7), true, (13059/125000)⟩⟩, ⟨.polynomial 18, [60, 34, 45, 53, 58, 38, 21], ⟨areaIndex (4,6,7), true, (118107/1000000)⟩⟩, ⟨.polynomial 19, [77, 35, 70, 11, 74, 42, 18], ⟨areaIndex (3,5,7), true, (7901/50000)⟩⟩, ⟨.polynomial 20, [63, 37, 52, 5, 62, 42, 24], ⟨areaIndex (4,7,9), true, (19683/200000)⟩⟩, ⟨.polynomial 21, [77, 73, 15], ⟨areaIndex (0,3,4), true, (285119/1000000)⟩⟩, ⟨.polynomial 22, [78, 10, 59], ⟨areaIndex (0,3,1), true, (297043/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,1), true, (297043/1000000)⟩, ⟨areaIndex (0,3,4), true, (285119/1000000)⟩, ⟨areaIndex (4,7,9), true, (19683/200000)⟩, ⟨areaIndex (3,5,7), true, (7901/50000)⟩, ⟨areaIndex (4,6,7), true, (118107/1000000)⟩, ⟨areaIndex (5,6,7), true, (13059/125000)⟩, ⟨areaIndex (0,4,7), true, (148017/1000000)⟩, ⟨areaIndex (0,6,7), true, (14821/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [79, 7, 58], ⟨areaIndex (0,3,7), true, (38071/125000)⟩⟩, ⟨.polynomial 24, [7, 75, 55], ⟨areaIndex (0,4,5), true, (334017/1000000)⟩⟩, ⟨.polynomial 25, [8, 21, 4], ⟨areaIndex (0,4,9), true, (349671/1000000)⟩⟩, ⟨.polynomial 26, [77, 10, 8], ⟨areaIndex (0,5,6), true, (7901/25000)⟩⟩, ⟨.polynomial 27, [11, 23, 43], ⟨areaIndex (0,6,9), true, (314807/1000000)⟩⟩, ⟨.polynomial 28, [14, 13, 45], ⟨areaIndex (3,1,9), true, (192679/500000)⟩⟩, ⟨.polynomial 29, [57, 8, 46], ⟨areaIndex (4,1,9), true, (56883/200000)⟩⟩, ⟨.polynomial 30, [3, 39], ⟨areaIndex (0,4,6), true, (823/8000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,6), true, (823/8000)⟩, ⟨areaIndex (4,1,9), true, (56883/200000)⟩, ⟨areaIndex (3,1,9), true, (192679/500000)⟩, ⟨areaIndex (0,6,9), true, (314807/1000000)⟩, ⟨areaIndex (0,5,6), true, (7901/25000)⟩, ⟨areaIndex (0,4,9), true, (349671/1000000)⟩, ⟨areaIndex (0,4,5), true, (334017/1000000)⟩, ⟨areaIndex (0,3,7), true, (38071/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [44, 24, 4, 87, 8, 28], ⟨areaIndex (0,1,6), true, (7409/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [45, 12, 83, 8, 85, 19], ⟨areaIndex (0,7,9), true, (1113/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 13, 84, 9, 81, 4, 57], ⟨areaIndex (1,7,9), true, (6201/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,9, false⟩, [46, 71, 2, 90, 44, 82], ⟨areaIndex (0,6,9), false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [47, 72, 3, 91, 13, 77], ⟨areaIndex (3,4,6), true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [48, 73, 4, 92, 89, 7], ⟨areaIndex (3,6,9), true, (152093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [49, 74, 5, 93, 12, 80, 69], ⟨areaIndex (4,5,6), true, (4377/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [50, 75, 6, 94, 12, 78, 8], ⟨areaIndex (4,6,9), true, (213497/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,9), true, (213497/1000000)⟩, ⟨areaIndex (4,5,6), true, (4377/25000)⟩, ⟨areaIndex (3,6,9), true, (152093/1000000)⟩, ⟨areaIndex (3,4,6), true, (99981/1000000)⟩, ⟨areaIndex (0,6,9), false, (589683/1000000)⟩, ⟨areaIndex (1,7,9), true, (6201/50000)⟩, ⟨areaIndex (0,7,9), true, (1113/10000)⟩, ⟨areaIndex (0,1,6), true, (7409/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 1,9, false⟩, [51, 76, 7, 95, 46, 42], ⟨areaIndex (1,6,9), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [51, 74, 87, 96, 89, 26, 58], ⟨areaIndex (1,6,7), true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [51, 4, 13, 97, 54, 28], ⟨areaIndex (0,5,6), false, (608539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [52, 5, 14, 98, 52], ⟨areaIndex (3,6,9), false, (431523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [53, 28, 10, 19, 58, 48], ⟨areaIndex (2,3,7), false, (302479/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [9, 60, 11, 28, 102, 37, 34], ⟨areaIndex (3,5,7), true, (26401/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [10, 61, 12, 29, 98, 8], ⟨areaIndex (3,7,9), true, (69079/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 62, 13, 30, 21, 8, 75], ⟨areaIndex (4,5,7), true, (146503/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,7), true, (146503/1000000)⟩, ⟨areaIndex (3,7,9), true, (69079/500000)⟩, ⟨areaIndex (3,5,7), true, (26401/125000)⟩, ⟨areaIndex (2,3,7), false, (302479/500000)⟩, ⟨areaIndex (3,6,9), false, (431523/1000000)⟩, ⟨areaIndex (0,5,6), false, (608539/1000000)⟩, ⟨areaIndex (1,6,7), true, (52383/500000)⟩, ⟨areaIndex (1,6,9), false, (111323/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 82, 91, 92, 107, 24, 96], ⟨areaIndex (0,1,6), true, (124367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 73, 76, 1, 26, 106, 25], ⟨areaIndex (0,3,7), true, (354219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 74, 77, 2, 18, 22, 1], ⟨areaIndex (0,6,7), true, (142787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [52, 75, 78, 3, 14, 43, 87], ⟨areaIndex (3,6,7), true, (20913/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [11, 67, 17, 10, 93, 15, 91], ⟨areaIndex (3,4,7), true, (83953/500000)⟩⟩, ⟨.polynomial 31, [110, 61], ⟨areaIndex (0,3,4), true, (322933/1000000)⟩⟩, ⟨.polynomial 32, [66, 104, 8], ⟨areaIndex (0,3,7), false, (572287/1000000)⟩⟩, ⟨.polynomial 33, [110, 6, 91], ⟨areaIndex (0,3,1), true, (310367/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,1), true, (310367/1000000)⟩, ⟨areaIndex (0,3,7), false, (572287/1000000)⟩, ⟨areaIndex (0,3,4), true, (322933/1000000)⟩, ⟨areaIndex (3,4,7), true, (83953/500000)⟩, ⟨areaIndex (3,6,7), true, (20913/200000)⟩, ⟨areaIndex (0,6,7), true, (142787/1000000)⟩, ⟨areaIndex (0,3,7), true, (354219/1000000)⟩, ⟨areaIndex (0,1,6), true, (124367/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [38, 106, 8], ⟨areaIndex (0,4,5), true, (1211/3125)⟩⟩, ⟨.polynomial 35, [6, 23, 72], ⟨areaIndex (0,6,9), true, (347087/1000000)⟩⟩, ⟨.polynomial 36, [12, 43, 82], ⟨areaIndex (3,5,1), true, (47003/100000)⟩⟩, ⟨.polynomial 37, [44, 12, 24], ⟨areaIndex (3,1,9), true, (107/250)⟩⟩, ⟨.polynomial 38, [12, 87, 84], ⟨areaIndex (4,5,1), true, (332503/1000000)⟩⟩, ⟨.polynomial 39, [88, 39, 26], ⟨areaIndex (4,1,9), true, (63087/200000)⟩⟩, ⟨.polynomial 40, [20, 27, 77], ⟨areaIndex (1,6,9), true, (160893/500000)⟩⟩, ⟨.polynomial 2, [120, 110, 7, 49, 72], ⟨areaIndex (0,5,1), true, (116977/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,1), true, (116977/1000000)⟩, ⟨areaIndex (1,6,9), true, (160893/500000)⟩, ⟨areaIndex (4,1,9), true, (63087/200000)⟩, ⟨areaIndex (4,5,1), true, (332503/1000000)⟩, ⟨areaIndex (3,1,9), true, (107/250)⟩, ⟨areaIndex (3,5,1), true, (47003/100000)⟩, ⟨areaIndex (0,6,9), true, (347087/1000000)⟩, ⟨areaIndex (0,4,5), true, (1211/3125)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 3, [14, 50, 116, 114, 76], ⟨areaIndex (0,7,9), true, (367/3125)⟩⟩, ⟨.polynomial 5, [11, 101, 120, 106, 76], ⟨areaIndex (3,4,6), true, (10531/100000)⟩⟩, ⟨.polynomial 6, [123, 102, 121, 7, 77], ⟨areaIndex (3,5,6), true, (6561/40000)⟩⟩, ⟨.polynomial 7, [122, 7, 119, 103, 78], ⟨areaIndex (3,6,9), true, (79051/500000)⟩⟩, ⟨.polynomial 41, [125, 97, 11, 62, 75], ⟨areaIndex (3,4,5), true, (25157/200000)⟩⟩, ⟨.polynomial 9, [126, 97, 55, 0, 77], ⟨areaIndex (3,5,9), true, (56649/500000)⟩⟩, ⟨.polynomial 11, [125, 7, 12, 106, 26], ⟨areaIndex (0,1,6), true, (18019/125000)⟩⟩, ⟨.polynomial 12, [123, 94, 118, 1, 73], ⟨areaIndex (0,5,9), true, (108809/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,9), true, (108809/1000000)⟩, ⟨areaIndex (0,1,6), true, (18019/125000)⟩, ⟨areaIndex (3,5,9), true, (56649/500000)⟩, ⟨areaIndex (3,4,5), true, (25157/200000)⟩, ⟨areaIndex (3,6,9), true, (79051/500000)⟩, ⟨areaIndex (3,5,6), true, (6561/40000)⟩, ⟨areaIndex (3,4,6), true, (10531/100000)⟩, ⟨areaIndex (0,7,9), true, (367/3125)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [113, 122, 99, 129, 19, 8, 80], ⟨areaIndex (3,1,7), true, (22401/125000)⟩⟩, ⟨.polynomial 14, [21, 1, 88, 130, 5, 123, 30], ⟨areaIndex (3,7,9), true, (148919/1000000)⟩⟩, ⟨.polynomial 42, [54, 2, 89, 17, 34, 124, 31], ⟨areaIndex (4,7,9), true, (14121/125000)⟩⟩, ⟨.polynomial 15, [90, 19, 10, 111, 17, 2, 77], ⟨areaIndex (0,6,7), true, (73903/500000)⟩⟩, ⟨.polynomial 43, [20, 1, 123, 23, 128, 103, 78], ⟨areaIndex (0,4,7), true, (166983/1000000)⟩⟩, ⟨.polynomial 44, [21, 98, 17, 127, 124, 31, 86], ⟨areaIndex (5,1,7), true, (21043/200000)⟩⟩, ⟨.polynomial 17, [135, 93, 8, 2, 6, 26, 87], ⟨areaIndex (5,6,7), true, (27601/250000)⟩⟩, ⟨.polynomial 18, [120, 94, 17, 27, 118, 37, 81], ⟨areaIndex (4,6,7), true, (131253/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,6,7), true, (131253/1000000)⟩, ⟨areaIndex (5,6,7), true, (27601/250000)⟩, ⟨areaIndex (5,1,7), true, (21043/200000)⟩, ⟨areaIndex (0,4,7), true, (166983/1000000)⟩, ⟨areaIndex (0,6,7), true, (73903/500000)⟩, ⟨areaIndex (4,7,9), true, (14121/125000)⟩, ⟨areaIndex (3,7,9), true, (148919/1000000)⟩, ⟨areaIndex (3,1,7), true, (22401/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [11, 45, 19, 6, 121, 101, 83], ⟨areaIndex (4,7,9), true, (119323/1000000)⟩⟩, ⟨.polynomial 22, [136, 10, 117], ⟨areaIndex (0,3,1), true, (41269/125000)⟩⟩, ⟨.polynomial 24, [5, 132, 34], ⟨areaIndex (0,4,5), true, (203243/500000)⟩⟩, ⟨.polynomial 25, [6, 18, 2], ⟨areaIndex (0,4,9), true, (201873/500000)⟩⟩, ⟨.polynomial 26, [134, 8, 5], ⟨areaIndex (0,5,6), true, (35121/100000)⟩⟩, ⟨.polynomial 27, [9, 20, 100], ⟨areaIndex (0,6,9), true, (179123/500000)⟩⟩, ⟨.polynomial 45, [40, 13, 8], ⟨areaIndex (3,5,1), true, (495631/1000000)⟩⟩, ⟨.polynomial 28, [14, 13, 52], ⟨areaIndex (3,1,9), true, (452147/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,1,9), true, (452147/1000000)⟩, ⟨areaIndex (3,5,1), true, (495631/1000000)⟩, ⟨areaIndex (0,6,9), true, (179123/500000)⟩, ⟨areaIndex (0,5,6), true, (35121/100000)⟩, ⟨areaIndex (0,4,9), true, (201873/500000)⟩, ⟨areaIndex (0,4,5), true, (203243/500000)⟩, ⟨areaIndex (0,3,1), true, (41269/125000)⟩, ⟨areaIndex (4,7,9), true, (119323/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 46, [40, 115, 10], ⟨areaIndex (4,5,1), true, (172359/500000)⟩⟩, ⟨.polynomial 29, [116, 8, 54], ⟨areaIndex (4,1,9), true, (336343/1000000)⟩⟩, ⟨.polynomial 30, [5, 98], ⟨areaIndex (0,4,6), true, (114323/1000000)⟩⟩, ⟨.polynomial 47, [22], ⟨areaIndex (3,5,1), false, (174843/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [104, 25, 7, 147, 10, 28], ⟨areaIndex (0,1,6), true, (144703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [105, 47, 143, 43, 145, 21], ⟨areaIndex (0,7,9), true, (117609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [106, 48, 144, 44, 141, 6, 117], ⟨areaIndex (1,7,9), true, (131107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [106, 131, 2, 150, 152, 8], ⟨areaIndex (3,5,6), true, (10477/62500)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,5,6), true, (10477/62500)⟩, ⟨areaIndex (1,7,9), true, (131107/1000000)⟩, ⟨areaIndex (0,7,9), true, (117609/1000000)⟩, ⟨areaIndex (0,1,6), true, (144703/1000000)⟩, ⟨areaIndex (3,5,1), false, (174843/200000)⟩, ⟨areaIndex (0,4,6), true, (114323/1000000)⟩, ⟨areaIndex (4,1,9), true, (336343/1000000)⟩, ⟨areaIndex (4,5,1), true, (172359/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [107, 132, 3, 151, 148, 8], ⟨areaIndex (3,6,9), true, (32301/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [108, 133, 4, 152, 14, 28, 8], ⟨areaIndex (4,5,6), true, (196189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [109, 134, 5, 153, 14, 137, 8], ⟨areaIndex (4,6,9), true, (114217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [44, 47, 23, 154, 27, 29, 120], ⟨areaIndex (5,6,9), true, (10113/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [110, 133, 146, 155, 148, 27, 117], ⟨areaIndex (1,6,7), true, (106929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [110, 4, 15, 156, 113, 29], ⟨areaIndex (0,5,6), false, (74833/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [111, 5, 16, 157, 20, 149], ⟨areaIndex (0,1,6), true, (151221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [112, 6, 17, 158, 112], ⟨areaIndex (0,6,9), false, (23393/40000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,6,9), false, (23393/40000)⟩, ⟨areaIndex (0,1,6), true, (151221/1000000)⟩, ⟨areaIndex (0,5,6), false, (74833/125000)⟩, ⟨areaIndex (1,6,7), true, (106929/1000000)⟩, ⟨areaIndex (5,6,9), true, (10113/100000)⟩, ⟨areaIndex (4,6,9), true, (114217/500000)⟩, ⟨areaIndex (4,5,6), true, (196189/1000000)⟩, ⟨areaIndex (3,6,9), true, (32301/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [113, 7, 18, 159, 113], ⟨areaIndex (3,6,9), false, (97021/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [1, 120, 11, 29, 162, 9, 35], ⟨areaIndex (3,5,7), true, (27071/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 121, 12, 30, 23, 8, 134], ⟨areaIndex (4,5,7), true, (81801/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [108, 29, 134, 0, 53, 164, 25], ⟨areaIndex (0,3,7), true, (19247/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [109, 30, 135, 1, 17, 23, 5], ⟨areaIndex (0,6,7), true, (32617/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [110, 31, 136, 2, 43, 13, 145], ⟨areaIndex (3,6,7), true, (26827/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [69, 125, 15, 9, 151, 44, 149], ⟨areaIndex (3,4,7), true, (42901/250000)⟩⟩, ⟨.polynomial 48, [28, 123], ⟨areaIndex (3,4,5), true, (32601/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,5), true, (32601/250000)⟩, ⟨areaIndex (3,4,7), true, (42901/250000)⟩, ⟨areaIndex (3,6,7), true, (26827/250000)⟩, ⟨areaIndex (0,6,7), true, (32617/200000)⟩, ⟨areaIndex (0,3,7), true, (19247/50000)⟩, ⟨areaIndex (4,5,7), true, (81801/500000)⟩, ⟨areaIndex (3,5,7), true, (27071/125000)⟩, ⟨areaIndex (3,6,9), false, (97021/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [4, 162, 6], ⟨areaIndex (0,3,5), true, (173627/250000)⟩⟩, ⟨.polynomial 32, [125, 5, 163], ⟨areaIndex (3,5,7), false, (79711/200000)⟩⟩, ⟨.polynomial 33, [169, 11, 150], ⟨areaIndex (0,3,1), true, (337221/1000000)⟩⟩, ⟨.polynomial 34, [38, 165, 8], ⟨areaIndex (0,4,5), true, (84717/200000)⟩⟩, ⟨.polynomial 35, [7, 22, 131], ⟨areaIndex (0,6,9), true, (186847/500000)⟩⟩, ⟨.polynomial 37, [44, 43, 22], ⟨areaIndex (3,1,9), true, (229617/500000)⟩⟩, ⟨.polynomial 38, [11, 145, 40], ⟨areaIndex (4,5,1), true, (361817/1000000)⟩⟩, ⟨.polynomial 39, [146, 38, 24], ⟨areaIndex (4,1,9), true, (34343/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,1,9), true, (34343/100000)⟩, ⟨areaIndex (4,5,1), true, (361817/1000000)⟩, ⟨areaIndex (3,1,9), true, (229617/500000)⟩, ⟨areaIndex (0,6,9), true, (186847/500000)⟩, ⟨areaIndex (0,4,5), true, (84717/200000)⟩, ⟨areaIndex (0,3,1), true, (337221/1000000)⟩, ⟨areaIndex (3,5,7), false, (79711/200000)⟩, ⟨areaIndex (0,3,5), true, (173627/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [19, 25, 135], ⟨areaIndex (1,6,9), true, (82759/250000)⟩⟩, ⟨.polynomial 2, [8, 168, 6, 49, 130], ⟨areaIndex (0,5,1), true, (12067/100000)⟩⟩, ⟨.polynomial 4, [9, 162, 175, 10, 135], ⟨areaIndex (3,5,8), true, (1203/10000)⟩⟩, ⟨.polynomial 7, [178, 5, 175, 159, 134], ⟨areaIndex (3,6,9), true, (162503/1000000)⟩⟩, ⟨.polynomial 41, [11, 153, 8, 1, 131], ⟨areaIndex (3,4,5), true, (32957/250000)⟩⟩, ⟨.polynomial 9, [12, 153, 53, 0, 133], ⟨areaIndex (3,5,9), true, (28599/250000)⟩⟩, ⟨.polynomial 49, [167, 5, 162, 6, 128], ⟨areaIndex (4,1,6), true, (62477/250000)⟩⟩, ⟨.polynomial 50, [0, 32, 154, 6, 127], ⟨areaIndex (1,6,7), true, (110411/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,6,7), true, (110411/1000000)⟩, ⟨areaIndex (4,1,6), true, (62477/250000)⟩, ⟨areaIndex (3,5,9), true, (28599/250000)⟩, ⟨areaIndex (3,4,5), true, (32957/250000)⟩, ⟨areaIndex (3,6,9), true, (162503/1000000)⟩, ⟨areaIndex (3,5,8), true, (1203/10000)⟩, ⟨areaIndex (0,5,1), true, (12067/100000)⟩, ⟨areaIndex (1,6,9), true, (82759/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [183, 7, 11, 164, 23], ⟨areaIndex (0,1,6), true, (2111/12500)⟩⟩, ⟨.polynomial 51, [21, 150, 179, 55, 15], ⟨areaIndex (0,7,9), true, (31143/250000)⟩⟩, ⟨.polynomial 12, [182, 153, 177, 4, 132], ⟨areaIndex (0,5,9), true, (108957/1000000)⟩⟩, ⟨.polynomial 13, [172, 181, 158, 18, 20, 9, 139], ⟨areaIndex (3,1,7), true, (90411/500000)⟩⟩, ⟨.polynomial 14, [22, 1, 147, 19, 8, 182, 30], ⟨areaIndex (3,7,9), true, (152663/1000000)⟩⟩, ⟨.polynomial 42, [53, 2, 148, 17, 34, 183, 31], ⟨areaIndex (4,7,9), true, (15647/125000)⟩⟩, ⟨.polynomial 52, [149, 15, 155, 7, 34, 161, 134], ⟨areaIndex (5,6,7), true, (5759/50000)⟩⟩, ⟨.polynomial 43, [20, 1, 182, 24, 187, 162, 137], ⟨areaIndex (0,4,7), true, (35569/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,7), true, (35569/200000)⟩, ⟨areaIndex (5,6,7), true, (5759/50000)⟩, ⟨areaIndex (4,7,9), true, (15647/125000)⟩, ⟨areaIndex (3,7,9), true, (152663/1000000)⟩, ⟨areaIndex (3,1,7), true, (90411/500000)⟩, ⟨areaIndex (0,5,9), true, (108957/1000000)⟩, ⟨areaIndex (0,7,9), true, (31143/250000)⟩, ⟨areaIndex (0,1,6), true, (2111/12500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [21, 157, 18, 186, 183, 30, 145], ⟨areaIndex (5,1,7), true, (22449/200000)⟩⟩, ⟨.polynomial 18, [178, 152, 17, 27, 176, 9, 139], ⟨areaIndex (4,6,7), true, (5531/40000)⟩⟩, ⟨.polynomial 20, [13, 43, 19, 5, 179, 159, 46], ⟨areaIndex (4,7,9), true, (16013/125000)⟩⟩, ⟨.polynomial 22, [194, 10, 175], ⟨areaIndex (0,3,1), true, (1109/3125)⟩⟩, ⟨.polynomial 53, [149, 10, 7], ⟨areaIndex (0,3,7), false, (112419/200000)⟩⟩, ⟨.polynomial 24, [5, 191, 34], ⟨areaIndex (0,4,5), true, (434447/1000000)⟩⟩, ⟨.polynomial 25, [6, 12, 3], ⟨areaIndex (0,4,9), true, (430521/1000000)⟩⟩, ⟨.polynomial 26, [193, 34, 8], ⟨areaIndex (0,5,6), true, (74253/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,5,6), true, (74253/200000)⟩, ⟨areaIndex (0,4,9), true, (430521/1000000)⟩, ⟨areaIndex (0,4,5), true, (434447/1000000)⟩, ⟨areaIndex (0,3,7), false, (112419/200000)⟩, ⟨areaIndex (0,3,1), true, (1109/3125)⟩, ⟨areaIndex (4,7,9), true, (16013/125000)⟩, ⟨areaIndex (4,6,7), true, (5531/40000)⟩, ⟨areaIndex (5,1,7), true, (22449/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [35, 14, 159], ⟨areaIndex (0,6,9), true, (380657/1000000)⟩⟩, ⟨.polynomial 45, [39, 13, 8], ⟨areaIndex (3,5,1), true, (101927/200000)⟩⟩, ⟨.polynomial 28, [14, 13, 51], ⟨areaIndex (3,1,9), true, (29037/62500)⟩⟩, ⟨.polynomial 46, [40, 174, 10], ⟨areaIndex (4,5,1), true, (368847/1000000)⟩⟩, ⟨.polynomial 29, [175, 9, 53], ⟨areaIndex (4,1,9), true, (352211/1000000)⟩⟩, ⟨.polynomial 54, [21, 54, 164], ⟨areaIndex (1,6,9), true, (167259/500000)⟩⟩, ⟨.polynomial 30, [6, 158], ⟨areaIndex (0,4,6), true, (120851/1000000)⟩⟩, ⟨.polynomial 47, [26], ⟨areaIndex (3,5,1), false, (217043/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,5,1), false, (217043/250000)⟩, ⟨areaIndex (0,4,6), true, (120851/1000000)⟩, ⟨areaIndex (1,6,9), true, (167259/500000)⟩, ⟨areaIndex (4,1,9), true, (352211/1000000)⟩, ⟨areaIndex (4,5,1), true, (368847/1000000)⟩, ⟨areaIndex (3,1,9), true, (29037/62500)⟩, ⟨areaIndex (3,5,1), true, (101927/200000)⟩, ⟨areaIndex (0,6,9), true, (380657/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [164, 46, 202, 44, 199, 5, 175], ⟨areaIndex (1,7,9), true, (132427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [164, 189, 24, 208, 40, 7], ⟨areaIndex (3,5,6), true, (169677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [165, 190, 25, 209, 206, 7], ⟨areaIndex (3,6,9), true, (81629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [166, 191, 26, 210, 13, 30, 7], ⟨areaIndex (4,5,6), true, (207869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [167, 192, 27, 211, 13, 195, 7], ⟨areaIndex (4,6,9), true, (234443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [16, 47, 48, 212, 26, 31, 178], ⟨areaIndex (5,6,9), true, (51127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [167, 3, 13, 213, 170, 27], ⟨areaIndex (0,5,6), false, (596817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [168, 4, 14, 214, 19, 206], ⟨areaIndex (0,1,6), true, (171251/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,1,6), true, (171251/1000000)⟩, ⟨areaIndex (0,5,6), false, (596817/1000000)⟩, ⟨areaIndex (5,6,9), true, (51127/500000)⟩, ⟨areaIndex (4,6,9), true, (234443/1000000)⟩, ⟨areaIndex (4,5,6), true, (207869/1000000)⟩, ⟨areaIndex (3,6,9), true, (81629/500000)⟩, ⟨areaIndex (3,5,6), true, (169677/1000000)⟩, ⟨areaIndex (1,7,9), true, (132427/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [169, 5, 15, 215, 169], ⟨areaIndex (0,6,9), false, (18221/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [170, 6, 16, 216, 170], ⟨areaIndex (3,6,9), false, (365673/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [1, 177, 32, 53, 49, 8, 36], ⟨areaIndex (3,5,7), true, (109367/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 178, 33, 54, 21, 7, 191], ⟨areaIndex (4,5,7), true, (86001/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [165, 27, 191, 0, 110, 51, 24], ⟨areaIndex (0,3,7), true, (392517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [166, 28, 192, 1, 14, 21, 5], ⟨areaIndex (0,6,7), true, (44093/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [167, 29, 193, 2, 100, 12, 202], ⟨areaIndex (3,6,7), true, (107789/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [167, 14, 28, 194, 40, 17], ⟨areaIndex (1,6,7), true, (111547/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,6,7), true, (111547/1000000)⟩, ⟨areaIndex (3,6,7), true, (107789/1000000)⟩, ⟨areaIndex (0,6,7), true, (44093/250000)⟩, ⟨areaIndex (0,3,7), true, (392517/1000000)⟩, ⟨areaIndex (4,5,7), true, (86001/500000)⟩, ⟨areaIndex (3,5,7), true, (109367/500000)⟩, ⟨areaIndex (3,6,9), false, (365673/1000000)⟩, ⟨areaIndex (0,6,9), false, (18221/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [127, 183, 15, 0, 209, 102, 207], ⟨areaIndex (3,4,7), true, (34433/200000)⟩⟩, ⟨.polynomial 31, [56, 177], ⟨areaIndex (0,3,4), true, (323169/1000000)⟩⟩, ⟨.polynomial 48, [28, 182], ⟨areaIndex (3,4,5), true, (69687/500000)⟩⟩, ⟨.polynomial 32, [6, 221, 8], ⟨areaIndex (0,3,5), true, (704251/1000000)⟩⟩, ⟨.polynomial 32, [184, 7, 222], ⟨areaIndex (3,5,7), false, (195489/500000)⟩⟩, ⟨.polynomial 33, [228, 13, 209], ⟨areaIndex (0,3,1), true, (357251/1000000)⟩⟩, ⟨.polynomial 34, [38, 224, 10], ⟨areaIndex (0,4,5), true, (442847/1000000)⟩⟩, ⟨.polynomial 35, [9, 45, 190], ⟨areaIndex (0,6,9), true, (49243/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,6,9), true, (49243/125000)⟩, ⟨areaIndex (0,4,5), true, (442847/1000000)⟩, ⟨areaIndex (0,3,1), true, (357251/1000000)⟩, ⟨areaIndex (3,5,7), false, (195489/500000)⟩, ⟨areaIndex (0,3,5), true, (704251/1000000)⟩, ⟨areaIndex (3,4,5), true, (69687/500000)⟩, ⟨areaIndex (0,3,4), true, (323169/1000000)⟩, ⟨areaIndex (3,4,7), true, (34433/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [44, 43, 23], ⟨areaIndex (3,1,9), true, (58239/125000)⟩⟩, ⟨.polynomial 38, [13, 204, 40], ⟨areaIndex (4,5,1), true, (377247/1000000)⟩⟩, ⟨.polynomial 39, [205, 39, 25], ⟨areaIndex (4,1,9), true, (353531/1000000)⟩⟩, ⟨.polynomial 40, [11, 26, 194], ⟨areaIndex (1,6,9), true, (168487/500000)⟩⟩, ⟨.polynomial 2, [8, 227, 6, 49, 189], ⟨areaIndex (0,5,1), true, (124409/1000000)⟩⟩, ⟨.polynomial 5, [11, 217, 236, 222, 192], ⟨areaIndex (3,4,6), true, (105343/1000000)⟩⟩, ⟨.polynomial 7, [237, 5, 234, 218, 193], ⟨areaIndex (3,6,9), true, (40861/250000)⟩⟩, ⟨.polynomial 9, [11, 211, 52, 12, 191], ⟨areaIndex (3,5,9), true, (116929/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,9), true, (116929/1000000)⟩, ⟨areaIndex (3,6,9), true, (40861/250000)⟩, ⟨areaIndex (3,4,6), true, (105343/1000000)⟩, ⟨areaIndex (0,5,1), true, (124409/1000000)⟩, ⟨areaIndex (1,6,9), true, (168487/500000)⟩, ⟨areaIndex (4,1,9), true, (353531/1000000)⟩, ⟨areaIndex (4,5,1), true, (377247/1000000)⟩, ⟨areaIndex (3,1,9), true, (58239/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [225, 4, 220, 5, 186], ⟨areaIndex (4,1,6), true, (127461/500000)⟩⟩, ⟨.polynomial 50, [0, 32, 212, 5, 185], ⟨areaIndex (1,6,7), true, (113097/1000000)⟩⟩, ⟨.polynomial 11, [241, 6, 10, 222, 24], ⟨areaIndex (0,1,6), true, (185891/1000000)⟩⟩, ⟨.polynomial 51, [22, 208, 237, 54, 14], ⟨areaIndex (0,7,9), true, (129679/1000000)⟩⟩, ⟨.polynomial 12, [240, 211, 235, 4, 190], ⟨areaIndex (0,5,9), true, (109299/1000000)⟩⟩, ⟨.polynomial 13, [230, 239, 216, 17, 20, 8, 197], ⟨areaIndex (3,1,7), true, (91583/500000)⟩⟩, ⟨.polynomial 14, [23, 1, 205, 18, 7, 240, 31], ⟨areaIndex (3,7,9), true, (3099/20000)⟩⟩, ⟨.polynomial 42, [53, 2, 206, 16, 34, 241, 32], ⟨areaIndex (4,7,9), true, (130863/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,7,9), true, (130863/1000000)⟩, ⟨areaIndex (3,7,9), true, (3099/20000)⟩, ⟨areaIndex (3,1,7), true, (91583/500000)⟩, ⟨areaIndex (0,5,9), true, (109299/1000000)⟩, ⟨areaIndex (0,7,9), true, (129679/1000000)⟩, ⟨areaIndex (0,1,6), true, (185891/1000000)⟩, ⟨areaIndex (1,6,7), true, (113097/1000000)⟩, ⟨areaIndex (4,1,6), true, (127461/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 55, [233, 16, 228, 49, 10, 239, 201], ⟨areaIndex (4,1,6), true, (129289/500000)⟩⟩, ⟨.polynomial 52, [208, 15, 214, 0, 35, 220, 193], ⟨areaIndex (5,6,7), true, (23851/200000)⟩⟩, ⟨.polynomial 43, [20, 2, 241, 25, 246, 221, 196], ⟨areaIndex (0,4,7), true, (92249/500000)⟩⟩, ⟨.polynomial 44, [21, 216, 18, 245, 242, 32, 204], ⟨areaIndex (5,1,7), true, (23089/200000)⟩⟩, ⟨.polynomial 20, [25, 43, 18, 5, 237, 217, 44], ⟨areaIndex (4,7,9), true, (67027/500000)⟩⟩, ⟨.polynomial 22, [252, 10, 233], ⟨areaIndex (0,3,1), true, (371891/1000000)⟩⟩, ⟨.polynomial 53, [207, 10, 7], ⟨areaIndex (0,3,7), false, (554701/1000000)⟩⟩, ⟨.polynomial 24, [4, 249, 35], ⟨areaIndex (0,4,5), true, (899/2000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,5), true, (899/2000)⟩, ⟨areaIndex (0,3,7), false, (554701/1000000)⟩, ⟨areaIndex (0,3,1), true, (371891/1000000)⟩, ⟨areaIndex (4,7,9), true, (67027/500000)⟩, ⟨areaIndex (5,1,7), true, (23089/200000)⟩, ⟨areaIndex (0,4,7), true, (92249/500000)⟩, ⟨areaIndex (5,6,7), true, (23851/200000)⟩, ⟨areaIndex (4,1,6), true, (129289/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [5, 12, 3], ⟨areaIndex (0,4,9), true, (448231/1000000)⟩⟩, ⟨.polynomial 26, [251, 35, 7], ⟨areaIndex (0,5,6), true, (388627/1000000)⟩⟩, ⟨.polynomial 27, [36, 14, 217], ⟨areaIndex (0,6,9), true, (399051/1000000)⟩⟩, ⟨.polynomial 45, [40, 13, 7], ⟨areaIndex (3,5,1), true, (103469/200000)⟩⟩, ⟨.polynomial 28, [14, 13, 51], ⟨areaIndex (3,1,9), true, (470543/1000000)⟩⟩, ⟨.polynomial 46, [41, 232, 9], ⟨areaIndex (4,5,1), true, (380447/1000000)⟩⟩, ⟨.polynomial 54, [20, 53, 221], ⟨areaIndex (1,6,9), true, (84631/250000)⟩⟩, ⟨.polynomial 30, [5, 215], ⟨areaIndex (0,4,6), true, (126503/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,6), true, (126503/1000000)⟩, ⟨areaIndex (1,6,9), true, (84631/250000)⟩, ⟨areaIndex (4,5,1), true, (380447/1000000)⟩, ⟨areaIndex (3,1,9), true, (470543/1000000)⟩, ⟨areaIndex (3,5,1), true, (103469/200000)⟩, ⟨areaIndex (0,6,9), true, (399051/1000000)⟩, ⟨areaIndex (0,5,6), true, (388627/1000000)⟩, ⟨areaIndex (0,4,9), true, (448231/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 56, [2], ⟨areaIndex (3,4,1), false, (619553/1000000)⟩⟩, ⟨.polynomial 47, [5], ⟨areaIndex (3,4,5), false, (96531/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [222, 47, 260, 45, 257, 5, 233], ⟨areaIndex (1,7,9), true, (133059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [222, 247, 24, 266, 263, 6], ⟨areaIndex (3,6,9), true, (164097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [223, 248, 25, 267, 12, 41, 6], ⟨areaIndex (4,5,6), true, (54261/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [14, 46, 47, 268, 41, 50], ⟨areaIndex (3,5,6), true, (173521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 47, 48, 269, 25, 30, 235], ⟨areaIndex (5,6,9), true, (4151/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [224, 3, 12, 270, 227, 26], ⟨areaIndex (0,5,6), false, (595903/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,6), false, (595903/1000000)⟩, ⟨areaIndex (5,6,9), true, (4151/40000)⟩, ⟨areaIndex (3,5,6), true, (173521/1000000)⟩, ⟨areaIndex (4,5,6), true, (54261/250000)⟩, ⟨areaIndex (3,6,9), true, (164097/1000000)⟩, ⟨areaIndex (1,7,9), true, (133059/1000000)⟩, ⟨areaIndex (3,4,5), false, (96531/200000)⟩, ⟨areaIndex (3,4,1), false, (619553/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [225, 4, 13, 271, 18, 263], ⟨areaIndex (0,1,6), true, (46779/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [226, 5, 14, 272, 226], ⟨areaIndex (0,6,9), false, (582233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [227, 6, 15, 273, 227], ⟨areaIndex (3,6,9), false, (347279/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [1, 234, 31, 53, 47, 5, 35], ⟨areaIndex (3,5,7), true, (111673/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 235, 32, 54, 20, 7, 248], ⟨areaIndex (4,5,7), true, (177571/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [222, 25, 248, 0, 51, 49, 23], ⟨areaIndex (0,3,7), true, (399773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [223, 26, 249, 1, 14, 20, 5], ⟨areaIndex (0,6,7), true, (37511/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [224, 27, 250, 2, 13, 14], ⟨areaIndex (3,4,7), false, (47317/100000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,7), false, (47317/100000)⟩, ⟨areaIndex (0,6,7), true, (37511/200000)⟩, ⟨areaIndex (0,3,7), true, (399773/1000000)⟩, ⟨areaIndex (4,5,7), true, (177571/1000000)⟩, ⟨areaIndex (3,5,7), true, (111673/500000)⟩, ⟨areaIndex (3,6,9), false, (347279/1000000)⟩, ⟨areaIndex (0,6,9), false, (582233/1000000)⟩, ⟨areaIndex (0,1,6), true, (46779/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [225, 28, 251, 3, 42, 10, 260], ⟨areaIndex (3,6,7), true, (21697/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [225, 14, 28, 252, 32, 18], ⟨areaIndex (1,6,7), true, (114473/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [185, 241, 15, 0, 267, 44, 265], ⟨areaIndex (3,4,7), true, (172541/1000000)⟩⟩, ⟨.polynomial 31, [55, 235], ⟨areaIndex (0,3,4), true, (327703/1000000)⟩⟩, ⟨.polynomial 48, [28, 240], ⟨areaIndex (3,4,5), true, (144203/1000000)⟩⟩, ⟨.polynomial 32, [7, 279, 9], ⟨areaIndex (0,3,5), true, (716119/1000000)⟩⟩, ⟨.polynomial 32, [242, 8, 280], ⟨areaIndex (3,5,7), false, (191861/500000)⟩⟩, ⟨.polynomial 33, [286, 14, 267], ⟨areaIndex (0,3,1), true, (93279/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,1), true, (93279/250000)⟩, ⟨areaIndex (3,5,7), false, (191861/500000)⟩, ⟨areaIndex (0,3,5), true, (716119/1000000)⟩, ⟨areaIndex (3,4,5), true, (144203/1000000)⟩, ⟨areaIndex (0,3,4), true, (327703/1000000)⟩, ⟨areaIndex (3,4,7), true, (172541/1000000)⟩, ⟨areaIndex (1,6,7), true, (114473/1000000)⟩, ⟨areaIndex (3,6,7), true, (21697/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 34, [37, 282, 11], ⟨areaIndex (0,4,5), true, (455069/1000000)⟩⟩, ⟨.polynomial 35, [10, 45, 248], ⟨areaIndex (0,6,9), true, (205117/500000)⟩⟩, ⟨.polynomial 36, [14, 44, 38], ⟨areaIndex (3,5,1), true, (521957/1000000)⟩⟩, ⟨.polynomial 37, [45, 44, 24], ⟨areaIndex (3,1,9), true, (18847/40000)⟩⟩, ⟨.polynomial 38, [15, 263, 40], ⟨areaIndex (4,5,1), true, (12063/31250)⟩⟩, ⟨.polynomial 40, [11, 26, 252], ⟨areaIndex (1,6,9), true, (85133/250000)⟩⟩, ⟨.polynomial 2, [8, 285, 6, 49, 247], ⟨areaIndex (0,5,1), true, (25587/200000)⟩⟩, ⟨.polynomial 4, [9, 279, 292, 10, 252], ⟨areaIndex (3,5,8), true, (63641/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,5,8), true, (63641/500000)⟩, ⟨areaIndex (0,5,1), true, (25587/200000)⟩, ⟨areaIndex (1,6,9), true, (85133/250000)⟩, ⟨areaIndex (4,5,1), true, (12063/31250)⟩, ⟨areaIndex (3,1,9), true, (18847/40000)⟩, ⟨areaIndex (3,5,1), true, (521957/1000000)⟩, ⟨areaIndex (0,6,9), true, (205117/500000)⟩, ⟨areaIndex (0,4,5), true, (455069/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 5, [12, 276, 295, 281, 251], ⟨areaIndex (3,4,6), true, (52991/500000)⟩⟩, ⟨.polynomial 57, [9, 1, 294, 6, 253], ⟨areaIndex (3,1,8), true, (27541/125000)⟩⟩, ⟨.polynomial 7, [297, 6, 294, 278, 253], ⟨areaIndex (3,6,9), true, (82093/500000)⟩⟩, ⟨.polynomial 58, [14, 1, 283, 8, 34], ⟨areaIndex (3,5,8), true, (4051/31250)⟩⟩, ⟨.polynomial 59, [285, 273, 284, 7, 34], ⟨areaIndex (4,1,8), true, (156157/1000000)⟩⟩, ⟨.polynomial 9, [15, 273, 56, 16, 253], ⟨areaIndex (3,5,9), true, (59681/500000)⟩⟩, ⟨.polynomial 11, [301, 8, 12, 282, 27], ⟨areaIndex (0,1,6), true, (50263/250000)⟩⟩, ⟨.polynomial 51, [25, 268, 297, 56, 16], ⟨areaIndex (0,7,9), true, (33611/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,7,9), true, (33611/250000)⟩, ⟨areaIndex (0,1,6), true, (50263/250000)⟩, ⟨areaIndex (3,5,9), true, (59681/500000)⟩, ⟨areaIndex (4,1,8), true, (156157/1000000)⟩, ⟨areaIndex (3,5,8), true, (4051/31250)⟩, ⟨areaIndex (3,6,9), true, (82093/500000)⟩, ⟨areaIndex (3,1,8), true, (27541/125000)⟩, ⟨areaIndex (3,4,6), true, (52991/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [300, 271, 295, 2, 250], ⟨areaIndex (0,5,9), true, (109627/1000000)⟩⟩, ⟨.polynomial 13, [290, 299, 276, 19, 22, 10, 257], ⟨areaIndex (3,1,7), true, (37143/200000)⟩⟩, ⟨.polynomial 14, [25, 1, 265, 20, 7, 300, 34], ⟨areaIndex (3,7,9), true, (157343/1000000)⟩⟩, ⟨.polynomial 55, [292, 17, 287, 50, 10, 298, 260], ⟨areaIndex (4,1,6), true, (16803/62500)⟩⟩, ⟨.polynomial 60, [288, 4, 27, 299, 2, 18, 261], ⟨areaIndex (1,6,7), true, (117687/1000000)⟩⟩, ⟨.polynomial 52, [268, 16, 274, 1, 38, 280, 253], ⟨areaIndex (5,6,7), true, (122577/1000000)⟩⟩, ⟨.polynomial 43, [22, 57, 301, 27, 306, 281, 256], ⟨areaIndex (0,4,7), true, (47321/250000)⟩⟩, ⟨.polynomial 44, [23, 276, 19, 305, 302, 35, 264], ⟨areaIndex (5,1,7), true, (118297/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (5,1,7), true, (118297/1000000)⟩, ⟨areaIndex (0,4,7), true, (47321/250000)⟩, ⟨areaIndex (5,6,7), true, (122577/1000000)⟩, ⟨areaIndex (1,6,7), true, (117687/1000000)⟩, ⟨areaIndex (4,1,6), true, (16803/62500)⟩, ⟨areaIndex (3,7,9), true, (157343/1000000)⟩, ⟨areaIndex (3,1,7), true, (37143/200000)⟩, ⟨areaIndex (0,5,9), true, (109627/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [28, 276, 55, 12, 308, 285, 263], ⟨areaIndex (3,4,9), true, (174699/1000000)⟩⟩, ⟨.polynomial 62, [24, 272, 44, 9, 49, 278, 41], ⟨areaIndex (4,7,9), true, (139731/1000000)⟩⟩, ⟨.polynomial 63, [59, 3, 34], ⟨areaIndex (0,3,4), false, (838587/1000000)⟩⟩, ⟨.polynomial 22, [314, 12, 295], ⟨areaIndex (0,3,1), true, (96763/250000)⟩⟩, ⟨.polynomial 53, [269, 12, 9], ⟨areaIndex (0,3,7), false, (547543/1000000)⟩⟩, ⟨.polynomial 53, [39, 270, 10], ⟨areaIndex (0,7,9), false, (141107/500000)⟩⟩, ⟨.polynomial 24, [7, 312, 41], ⟨areaIndex (0,4,5), true, (91971/200000)⟩⟩, ⟨.polynomial 25, [8, 15, 5], ⟨areaIndex (0,4,9), true, (463459/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,9), true, (463459/1000000)⟩, ⟨areaIndex (0,4,5), true, (91971/200000)⟩, ⟨areaIndex (0,7,9), false, (141107/500000)⟩, ⟨areaIndex (0,3,7), false, (547543/1000000)⟩, ⟨areaIndex (0,3,1), true, (96763/250000)⟩, ⟨areaIndex (0,3,4), false, (838587/1000000)⟩, ⟨areaIndex (4,7,9), true, (139731/1000000)⟩, ⟨areaIndex (3,4,9), true, (174699/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [314, 41, 10], ⟨areaIndex (0,5,6), true, (100783/250000)⟩⟩, ⟨.polynomial 27, [42, 17, 280], ⟨areaIndex (0,6,9), true, (414999/1000000)⟩⟩, ⟨.polynomial 45, [46, 16, 10], ⟨areaIndex (3,5,1), true, (263679/500000)⟩⟩, ⟨.polynomial 28, [17, 16, 56], ⟨areaIndex (3,1,9), true, (476117/1000000)⟩⟩, ⟨.polynomial 46, [47, 295, 12], ⟨areaIndex (4,5,1), true, (97217/250000)⟩⟩, ⟨.polynomial 54, [16, 58, 284], ⟨areaIndex (1,6,9), true, (171873/500000)⟩⟩, ⟨.polynomial 30, [5, 278], ⟨areaIndex (0,4,6), true, (16403/125000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,4,1), false, (152783/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,1), false, (152783/250000)⟩, ⟨areaIndex (0,4,6), true, (16403/125000)⟩, ⟨areaIndex (1,6,9), true, (171873/500000)⟩, ⟨areaIndex (4,5,1), true, (97217/250000)⟩, ⟨areaIndex (3,1,9), true, (476117/1000000)⟩, ⟨areaIndex (3,5,1), true, (263679/500000)⟩, ⟨areaIndex (0,6,9), true, (414999/1000000)⟩, ⟨areaIndex (0,5,6), true, (100783/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [43], ⟨areaIndex (3,5,1), false, (855797/1000000)⟩⟩, ⟨.polynomial 47, [6], ⟨areaIndex (3,4,5), false, (236321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [286, 54, 324, 52, 321, 6, 297], ⟨areaIndex (1,7,9), true, (2673/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [286, 311, 28, 330, 327, 7], ⟨areaIndex (3,6,9), true, (82441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [287, 312, 29, 331, 13, 47, 7], ⟨areaIndex (4,5,6), true, (111579/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [16, 52, 54, 332, 286, 15], ⟨areaIndex (0,6,9), false, (578407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [17, 53, 55, 333, 48, 58], ⟨areaIndex (3,5,6), true, (8991/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [18, 54, 56, 334, 30, 33, 300], ⟨areaIndex (5,6,9), true, (26331/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (5,6,9), true, (26331/250000)⟩, ⟨areaIndex (3,5,6), true, (8991/50000)⟩, ⟨areaIndex (0,6,9), false, (578407/1000000)⟩, ⟨areaIndex (4,5,6), true, (111579/500000)⟩, ⟨areaIndex (3,6,9), true, (82441/500000)⟩, ⟨areaIndex (1,7,9), true, (2673/20000)⟩, ⟨areaIndex (3,4,5), false, (236321/500000)⟩, ⟨areaIndex (3,5,1), false, (855797/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [289, 4, 14, 335, 292, 31], ⟨areaIndex (0,5,6), false, (595047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [290, 5, 15, 336, 21, 328], ⟨areaIndex (0,1,6), true, (201679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [291, 6, 16, 337, 291], ⟨areaIndex (3,6,9), false, (331331/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [5, 298, 35, 60, 53, 4, 37], ⟨areaIndex (3,5,7), true, (45873/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,1, false⟩, [6, 299, 36, 61, 24, 320, 286], ⟨areaIndex (3,1,7), false, (167413/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 300, 37, 62, 22, 8, 313], ⟨areaIndex (4,5,7), true, (182239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 30, 36, 2, 326, 315, 41], ⟨areaIndex (4,7,8), true, (54963/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [288, 31, 314, 1, 59, 57, 27], ⟨areaIndex (0,3,7), true, (102313/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,7), true, (102313/250000)⟩, ⟨areaIndex (4,7,8), true, (54963/500000)⟩, ⟨areaIndex (4,5,7), true, (182239/1000000)⟩, ⟨areaIndex (3,1,7), false, (167413/500000)⟩, ⟨areaIndex (3,5,7), true, (45873/200000)⟩, ⟨areaIndex (3,6,9), false, (331331/1000000)⟩, ⟨areaIndex (0,1,6), true, (201679/1000000)⟩, ⟨areaIndex (0,5,6), false, (595047/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [289, 32, 315, 2, 17, 23, 6], ⟨areaIndex (0,6,7), true, (24683/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [290, 33, 316, 3, 15, 17], ⟨areaIndex (3,4,7), false, (28947/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [291, 34, 317, 4, 49, 11, 326], ⟨areaIndex (3,6,7), true, (1714/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [291, 16, 33, 318, 39, 21], ⟨areaIndex (1,6,7), true, (117967/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [251, 307, 17, 0, 333, 51, 35], ⟨areaIndex (3,4,7), true, (139/800)⟩⟩, ⟨.polynomial 31, [63, 301], ⟨areaIndex (0,3,4), true, (13329/40000)⟩⟩, ⟨.polynomial 48, [31, 306], ⟨areaIndex (3,4,5), true, (5901/40000)⟩⟩, ⟨.polynomial 32, [7, 345, 11], ⟨areaIndex (0,3,5), true, (731617/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,5), true, (731617/1000000)⟩, ⟨areaIndex (3,4,5), true, (5901/40000)⟩, ⟨areaIndex (0,3,4), true, (13329/40000)⟩, ⟨areaIndex (3,4,7), true, (139/800)⟩, ⟨areaIndex (1,6,7), true, (117967/1000000)⟩, ⟨areaIndex (3,6,7), true, (1714/15625)⟩, ⟨areaIndex (3,4,7), false, (28947/62500)⟩, ⟨areaIndex (0,6,7), true, (24683/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [308, 8, 346], ⟨areaIndex (3,5,7), false, (374243/1000000)⟩⟩, ⟨.polynomial 33, [352, 15, 333], ⟨areaIndex (0,3,1), true, (387679/1000000)⟩⟩, ⟨.polynomial 64, [10, 50, 47], ⟨areaIndex (0,3,9), true, (701039/1000000)⟩⟩, ⟨.polynomial 34, [44, 349, 13], ⟨areaIndex (0,4,5), true, (464523/1000000)⟩⟩, ⟨.polynomial 35, [11, 52, 315], ⟨areaIndex (0,6,9), true, (106227/250000)⟩⟩, ⟨.polynomial 36, [17, 51, 45], ⟨areaIndex (3,5,1), true, (533377/1000000)⟩⟩, ⟨.polynomial 37, [52, 51, 27], ⟨areaIndex (3,1,9), true, (119177/250000)⟩⟩, ⟨.polynomial 38, [17, 330, 47], ⟨areaIndex (4,5,1), true, (6149/15625)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,5,1), true, (6149/15625)⟩, ⟨areaIndex (3,1,9), true, (119177/250000)⟩, ⟨areaIndex (3,5,1), true, (533377/1000000)⟩, ⟨areaIndex (0,6,9), true, (106227/250000)⟩, ⟨areaIndex (0,4,5), true, (464523/1000000)⟩, ⟨areaIndex (0,3,9), true, (701039/1000000)⟩, ⟨areaIndex (0,3,1), true, (387679/1000000)⟩, ⟨areaIndex (3,5,7), false, (374243/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 39, [331, 46, 29], ⟨areaIndex (4,1,9), true, (366381/1000000)⟩⟩, ⟨.polynomial 40, [13, 30, 320], ⟨areaIndex (1,6,9), true, (344617/1000000)⟩⟩, ⟨.polynomial 2, [10, 353, 8, 57, 315], ⟨areaIndex (0,5,1), true, (1317/10000)⟩⟩, ⟨.polynomial 4, [11, 347, 360, 12, 48], ⟨areaIndex (3,5,8), true, (65109/500000)⟩⟩, ⟨.polynomial 5, [14, 344, 363, 349, 319], ⟨areaIndex (3,4,6), true, (2669/25000)⟩⟩, ⟨.polynomial 57, [11, 1, 362, 7, 321], ⟨areaIndex (3,1,8), true, (227377/1000000)⟩⟩, ⟨.polynomial 65, [365, 59, 11, 19, 49], ⟨areaIndex (3,6,9), true, (41793/250000)⟩⟩, ⟨.polynomial 58, [16, 1, 351, 9, 39], ⟨areaIndex (3,5,8), true, (27211/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,5,8), true, (27211/200000)⟩, ⟨areaIndex (3,6,9), true, (41793/250000)⟩, ⟨areaIndex (3,1,8), true, (227377/1000000)⟩, ⟨areaIndex (3,4,6), true, (2669/25000)⟩, ⟨areaIndex (3,5,8), true, (65109/500000)⟩, ⟨areaIndex (0,5,1), true, (1317/10000)⟩, ⟨areaIndex (1,6,9), true, (344617/1000000)⟩, ⟨areaIndex (4,1,9), true, (366381/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [353, 341, 352, 8, 38], ⟨areaIndex (4,1,8), true, (32189/200000)⟩⟩, ⟨.polynomial 41, [17, 342, 13, 1, 320], ⟨areaIndex (3,4,5), true, (74867/500000)⟩⟩, ⟨.polynomial 9, [18, 342, 65, 0, 322], ⟨areaIndex (3,5,9), true, (61199/500000)⟩⟩, ⟨.polynomial 11, [370, 9, 14, 351, 32], ⟨areaIndex (0,1,6), true, (107997/500000)⟩⟩, ⟨.polynomial 51, [28, 337, 366, 65, 19], ⟨areaIndex (0,7,9), true, (140799/1000000)⟩⟩, ⟨.polynomial 12, [18, 340, 364, 2, 319], ⟨areaIndex (0,5,9), true, (13873/125000)⟩⟩, ⟨.polynomial 13, [359, 368, 345, 22, 25, 11, 326], ⟨areaIndex (3,1,7), true, (188977/1000000)⟩⟩, ⟨.polynomial 14, [28, 1, 334, 23, 8, 369, 38], ⟨areaIndex (3,7,9), true, (160931/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,7,9), true, (160931/1000000)⟩, ⟨areaIndex (3,1,7), true, (188977/1000000)⟩, ⟨areaIndex (0,5,9), true, (13873/125000)⟩, ⟨areaIndex (0,7,9), true, (140799/1000000)⟩, ⟨areaIndex (0,1,6), true, (107997/500000)⟩, ⟨areaIndex (3,5,9), true, (61199/500000)⟩, ⟨areaIndex (3,4,5), true, (74867/500000)⟩, ⟨areaIndex (4,1,8), true, (32189/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [361, 19, 356, 56, 11, 367, 329], ⟨areaIndex (4,1,6), true, (139021/500000)⟩⟩, ⟨.polynomial 60, [357, 4, 30, 368, 2, 20, 330], ⟨areaIndex (1,6,7), true, (3857/31250)⟩⟩, ⟨.polynomial 52, [337, 18, 343, 1, 42, 349, 322], ⟨areaIndex (5,6,7), true, (15691/125000)⟩⟩, ⟨.polynomial 66, [27, 36, 11, 68, 376, 37, 330], ⟨areaIndex (3,4,7), true, (179147/1000000)⟩⟩, ⟨.polynomial 43, [26, 66, 371, 0, 25, 351, 326], ⟨areaIndex (0,4,7), true, (98571/500000)⟩⟩, ⟨.polynomial 44, [27, 346, 22, 375, 372, 41, 334], ⟨areaIndex (5,1,7), true, (12119/100000)⟩⟩, ⟨.polynomial 61, [32, 346, 62, 14, 27, 355, 333], ⟨areaIndex (3,4,9), true, (181681/1000000)⟩⟩, ⟨.polynomial 18, [368, 342, 22, 36, 0, 5, 329], ⟨areaIndex (4,6,7), true, (147949/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,6,7), true, (147949/1000000)⟩, ⟨areaIndex (3,4,9), true, (181681/1000000)⟩, ⟨areaIndex (5,1,7), true, (12119/100000)⟩, ⟨areaIndex (0,4,7), true, (98571/500000)⟩, ⟨areaIndex (3,4,7), true, (179147/1000000)⟩, ⟨areaIndex (5,6,7), true, (15691/125000)⟩, ⟨areaIndex (1,6,7), true, (3857/31250)⟩, ⟨areaIndex (4,1,6), true, (139021/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [28, 343, 51, 11, 57, 349, 47], ⟨areaIndex (4,7,9), true, (18239/125000)⟩⟩, ⟨.polynomial 63, [68, 4, 39], ⟨areaIndex (0,3,4), false, (813553/1000000)⟩⟩, ⟨.polynomial 22, [385, 14, 366], ⟨areaIndex (0,3,1), true, (200997/500000)⟩⟩, ⟨.polynomial 53, [340, 14, 11], ⟨areaIndex (0,3,7), false, (336/625)⟩⟩, ⟨.polynomial 53, [44, 341, 12], ⟨areaIndex (0,7,9), false, (269147/1000000)⟩⟩, ⟨.polynomial 53, [45, 16, 13], ⟨areaIndex (0,3,9), true, (355491/500000)⟩⟩, ⟨.polynomial 24, [9, 384, 48], ⟨areaIndex (0,4,5), true, (472381/1000000)⟩⟩, ⟨.polynomial 25, [10, 18, 6], ⟨areaIndex (0,4,9), true, (483853/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,9), true, (483853/1000000)⟩, ⟨areaIndex (0,4,5), true, (472381/1000000)⟩, ⟨areaIndex (0,3,9), true, (355491/500000)⟩, ⟨areaIndex (0,7,9), false, (269147/1000000)⟩, ⟨areaIndex (0,3,7), false, (336/625)⟩, ⟨areaIndex (0,3,1), true, (200997/500000)⟩, ⟨areaIndex (0,3,4), false, (813553/1000000)⟩, ⟨areaIndex (4,7,9), true, (18239/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 26, [386, 47, 13], ⟨areaIndex (0,5,6), true, (51999/125000)⟩⟩, ⟨.polynomial 27, [48, 20, 352], ⟨areaIndex (0,6,9), true, (431263/1000000)⟩⟩, ⟨.polynomial 67, [379, 53, 365], ⟨areaIndex (3,4,7), true, (2853/15625)⟩⟩, ⟨.polynomial 45, [55, 20, 13], ⟨areaIndex (3,5,1), true, (134883/250000)⟩⟩, ⟨.polynomial 28, [21, 20, 65], ⟨areaIndex (3,1,9), true, (241779/500000)⟩⟩, ⟨.polynomial 46, [55, 368, 15], ⟨areaIndex (4,5,1), true, (396429/1000000)⟩⟩, ⟨.polynomial 30, [5, 350], ⟨areaIndex (0,4,6), true, (13541/100000)⟩⟩, ⟨.polynomial 56, [1], ⟨areaIndex (3,4,1), false, (603571/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,4,1), false, (603571/1000000)⟩, ⟨areaIndex (0,4,6), true, (13541/100000)⟩, ⟨areaIndex (4,5,1), true, (396429/1000000)⟩, ⟨areaIndex (3,1,9), true, (241779/500000)⟩, ⟨areaIndex (3,5,1), true, (134883/250000)⟩, ⟨areaIndex (3,4,7), true, (2853/15625)⟩, ⟨areaIndex (0,6,9), true, (431263/1000000)⟩, ⟨areaIndex (0,5,6), true, (51999/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 47, [30], ⟨areaIndex (3,5,1), false, (425133/500000)⟩⟩, ⟨.polynomial 47, [5], ⟨areaIndex (3,4,5), false, (115117/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [358, 62, 396, 58, 393, 5, 369], ⟨areaIndex (1,7,9), true, (134439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [358, 383, 31, 402, 12, 33, 5], ⟨areaIndex (4,5,6), true, (5749/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [16, 57, 59, 403, 357, 15], ⟨areaIndex (0,6,9), false, (56943/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [17, 58, 60, 404, 53, 65], ⟨areaIndex (3,5,6), true, (94481/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [18, 59, 61, 405, 16, 30], ⟨areaIndex (3,6,9), true, (172913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [19, 60, 62, 406, 401, 54], ⟨areaIndex (5,6,7), false, (214163/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (5,6,7), false, (214163/1000000)⟩, ⟨areaIndex (3,6,9), true, (172913/1000000)⟩, ⟨areaIndex (3,5,6), true, (94481/500000)⟩, ⟨areaIndex (0,6,9), false, (56943/100000)⟩, ⟨areaIndex (4,5,6), true, (5749/25000)⟩, ⟨areaIndex (1,7,9), true, (134439/1000000)⟩, ⟨areaIndex (3,4,5), false, (115117/250000)⟩, ⟨areaIndex (3,5,1), false, (425133/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [361, 1, 14, 407, 364, 34], ⟨areaIndex (0,5,6), false, (58651/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [362, 2, 15, 408, 22, 400], ⟨areaIndex (0,1,6), true, (27107/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [363, 3, 16, 409, 363], ⟨areaIndex (3,6,9), false, (315067/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [6, 370, 38, 66, 59, 5, 40], ⟨areaIndex (3,5,7), true, (47671/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,1, false⟩, [7, 371, 39, 67, 25, 392, 358], ⟨areaIndex (3,1,7), false, (9939/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 372, 40, 68, 22, 9, 385], ⟨areaIndex (4,5,7), true, (94413/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 32, 39, 2, 398, 387, 45], ⟨areaIndex (4,7,8), true, (112047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [360, 33, 386, 1, 65, 63, 28], ⟨areaIndex (0,3,7), true, (84031/200000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,7), true, (84031/200000)⟩, ⟨areaIndex (4,7,8), true, (112047/1000000)⟩, ⟨areaIndex (4,5,7), true, (94413/500000)⟩, ⟨areaIndex (3,1,7), false, (9939/31250)⟩, ⟨areaIndex (3,5,7), true, (47671/200000)⟩, ⟨areaIndex (3,6,9), false, (315067/1000000)⟩, ⟨areaIndex (0,1,6), true, (27107/125000)⟩, ⟨areaIndex (0,5,6), false, (58651/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [361, 34, 387, 2, 17, 23, 6], ⟨areaIndex (0,6,7), true, (25933/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [362, 35, 388, 3, 15, 17], ⟨areaIndex (3,4,7), false, (226683/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [363, 36, 389, 4, 53, 12, 398], ⟨areaIndex (3,6,7), true, (55701/500000)⟩⟩, ⟨.polynomial 31, [67, 371], ⟨areaIndex (0,3,4), true, (340437/1000000)⟩⟩, ⟨.polynomial 48, [29, 376], ⟨areaIndex (3,4,5), true, (151543/1000000)⟩⟩, ⟨.polynomial 32, [5, 415, 9], ⟨areaIndex (0,3,5), true, (75151/100000)⟩⟩, ⟨.polynomial 32, [378, 6, 416], ⟨areaIndex (3,5,7), false, (18167/50000)⟩⟩, ⟨.polynomial 33, [422, 13, 403], ⟨areaIndex (0,3,1), true, (50357/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,1), true, (50357/125000)⟩, ⟨areaIndex (3,5,7), false, (18167/50000)⟩, ⟨areaIndex (0,3,5), true, (75151/100000)⟩, ⟨areaIndex (3,4,5), true, (151543/1000000)⟩, ⟨areaIndex (0,3,4), true, (340437/1000000)⟩, ⟨areaIndex (3,6,7), true, (55701/500000)⟩, ⟨areaIndex (3,4,7), false, (226683/500000)⟩, ⟨areaIndex (0,6,7), true, (25933/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 64, [8, 51, 48], ⟨areaIndex (0,3,9), true, (144377/200000)⟩⟩, ⟨.polynomial 34, [44, 419, 11], ⟨areaIndex (0,4,5), true, (59871/125000)⟩⟩, ⟨.polynomial 35, [9, 53, 385], ⟨areaIndex (0,6,9), true, (441263/1000000)⟩⟩, ⟨.polynomial 36, [15, 52, 45], ⟨areaIndex (3,5,1), true, (274261/500000)⟩⟩, ⟨.polynomial 37, [53, 52, 25], ⟨areaIndex (3,1,9), true, (484347/1000000)⟩⟩, ⟨.polynomial 38, [15, 400, 47], ⟨areaIndex (4,5,1), true, (50377/125000)⟩⟩, ⟨.polynomial 39, [401, 45, 27], ⟨areaIndex (4,1,9), true, (373351/1000000)⟩⟩, ⟨.polynomial 40, [53, 28, 390], ⟨areaIndex (1,6,9), true, (350863/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (1,6,9), true, (350863/1000000)⟩, ⟨areaIndex (4,1,9), true, (373351/1000000)⟩, ⟨areaIndex (4,5,1), true, (50377/125000)⟩, ⟨areaIndex (3,1,9), true, (484347/1000000)⟩, ⟨areaIndex (3,5,1), true, (274261/500000)⟩, ⟨areaIndex (0,6,9), true, (441263/1000000)⟩, ⟨areaIndex (0,4,5), true, (59871/125000)⟩, ⟨areaIndex (0,3,9), true, (144377/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 2, [10, 423, 8, 58, 385], ⟨areaIndex (0,5,1), true, (68269/500000)⟩⟩, ⟨.polynomial 4, [11, 417, 430, 12, 47], ⟨areaIndex (3,5,8), true, (137877/1000000)⟩⟩, ⟨.polynomial 57, [10, 0, 431, 6, 390], ⟨areaIndex (3,1,8), true, (237973/1000000)⟩⟩, ⟨.polynomial 65, [434, 59, 10, 16, 47], ⟨areaIndex (3,6,9), true, (177429/1000000)⟩⟩, ⟨.polynomial 58, [15, 1, 420, 8, 36], ⟨areaIndex (3,5,8), true, (144267/1000000)⟩⟩, ⟨.polynomial 59, [422, 410, 421, 7, 35], ⟨areaIndex (4,1,8), true, (33423/200000)⟩⟩, ⟨.polynomial 41, [16, 411, 12, 1, 389], ⟨areaIndex (3,4,5), true, (79287/500000)⟩⟩, ⟨.polynomial 9, [17, 411, 65, 0, 391], ⟨areaIndex (3,5,9), true, (31699/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,5,9), true, (31699/250000)⟩, ⟨areaIndex (3,4,5), true, (79287/500000)⟩, ⟨areaIndex (4,1,8), true, (33423/200000)⟩, ⟨areaIndex (3,5,8), true, (144267/1000000)⟩, ⟨areaIndex (3,6,9), true, (177429/1000000)⟩, ⟨areaIndex (3,1,8), true, (237973/1000000)⟩, ⟨areaIndex (3,5,8), true, (137877/1000000)⟩, ⟨areaIndex (0,5,1), true, (68269/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [439, 8, 13, 420, 29], ⟨areaIndex (0,1,6), true, (29227/125000)⟩⟩, ⟨.polynomial 51, [25, 406, 435, 65, 18], ⟨areaIndex (0,7,9), true, (148733/1000000)⟩⟩, ⟨.polynomial 68, [28, 401, 58, 407, 34], ⟨areaIndex (4,7,9), true, (36561/250000)⟩⟩, ⟨.polynomial 12, [18, 410, 434, 3, 389], ⟨areaIndex (0,5,9), true, (114387/1000000)⟩⟩, ⟨.polynomial 13, [429, 438, 415, 22, 49, 11, 396], ⟨areaIndex (3,1,7), true, (97313/500000)⟩⟩, ⟨.polynomial 14, [26, 1, 404, 23, 9, 439, 36], ⟨areaIndex (3,7,9), true, (2641/15625)⟩⟩, ⟨.polynomial 60, [426, 4, 27, 437, 1, 19, 399], ⟨areaIndex (1,6,7), true, (16393/125000)⟩⟩, ⟨.polynomial 69, [25, 418, 14, 52, 23, 33, 46], ⟨areaIndex (0,4,7), true, (40197/200000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,7), true, (40197/200000)⟩, ⟨areaIndex (1,6,7), true, (16393/125000)⟩, ⟨areaIndex (3,7,9), true, (2641/15625)⟩, ⟨areaIndex (3,1,7), true, (97313/500000)⟩, ⟨areaIndex (0,5,9), true, (114387/1000000)⟩, ⟨areaIndex (4,7,9), true, (36561/250000)⟩, ⟨areaIndex (0,7,9), true, (148733/1000000)⟩, ⟨areaIndex (0,1,6), true, (29227/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [26, 33, 11, 0, 445, 34, 399], ⟨areaIndex (3,4,7), true, (23657/125000)⟩⟩, ⟨.polynomial 43, [25, 6, 440, 0, 24, 420, 395], ⟨areaIndex (0,4,7), true, (20819/100000)⟩⟩, ⟨.polynomial 44, [26, 415, 21, 444, 441, 38, 403], ⟨areaIndex (5,1,7), true, (62357/500000)⟩⟩, ⟨.polynomial 61, [31, 415, 59, 14, 26, 424, 402], ⟨areaIndex (3,4,9), true, (192357/1000000)⟩⟩, ⟨.polynomial 17, [30, 411, 12, 35, 8, 33, 405], ⟨areaIndex (5,6,7), true, (2028/15625)⟩⟩, ⟨.polynomial 18, [438, 412, 22, 34, 1, 6, 399], ⟨areaIndex (4,6,7), true, (77021/500000)⟩⟩, ⟨.polynomial 62, [28, 413, 50, 12, 55, 419, 45], ⟨areaIndex (4,7,9), true, (77867/500000)⟩⟩, ⟨.polynomial 63, [67, 5, 37], ⟨areaIndex (0,3,4), false, (97847/125000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,4), false, (97847/125000)⟩, ⟨areaIndex (4,7,9), true, (77867/500000)⟩, ⟨areaIndex (4,6,7), true, (77021/500000)⟩, ⟨areaIndex (5,6,7), true, (2028/15625)⟩, ⟨areaIndex (3,4,9), true, (192357/1000000)⟩, ⟨areaIndex (5,1,7), true, (62357/500000)⟩, ⟨areaIndex (0,4,7), true, (20819/100000)⟩, ⟨areaIndex (3,4,7), true, (23657/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 22, [455, 15, 436], ⟨areaIndex (0,3,1), true, (52477/125000)⟩⟩, ⟨.polynomial 53, [410, 15, 11], ⟨areaIndex (0,3,7), false, (521573/1000000)⟩⟩, ⟨.polynomial 53, [42, 411, 12], ⟨areaIndex (0,7,9), false, (250151/1000000)⟩⟩, ⟨.polynomial 53, [43, 17, 13], ⟨areaIndex (0,3,9), true, (92239/125000)⟩⟩, ⟨.polynomial 24, [10, 454, 46], ⟨areaIndex (0,4,5), true, (15313/31250)⟩⟩, ⟨.polynomial 25, [11, 19, 6], ⟨areaIndex (0,4,9), true, (512657/1000000)⟩⟩, ⟨.polynomial 27, [45, 20, 421], ⟨areaIndex (0,6,9), true, (449197/1000000)⟩⟩, ⟨.polynomial 67, [448, 50, 434], ⟨areaIndex (3,4,7), true, (19937/100000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,4,7), true, (19937/100000)⟩, ⟨areaIndex (0,6,9), true, (449197/1000000)⟩, ⟨areaIndex (0,4,9), true, (512657/1000000)⟩, ⟨areaIndex (0,4,5), true, (15313/31250)⟩, ⟨areaIndex (0,3,9), true, (92239/125000)⟩, ⟨areaIndex (0,7,9), false, (250151/1000000)⟩, ⟨areaIndex (0,3,7), false, (521573/1000000)⟩, ⟨areaIndex (0,3,1), true, (52477/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [52, 19, 13], ⟨areaIndex (3,5,1), true, (111539/200000)⟩⟩, ⟨.polynomial 46, [51, 436, 14], ⟨areaIndex (4,5,1), true, (20327/50000)⟩⟩, ⟨.polynomial 29, [437, 11, 63], ⟨areaIndex (4,1,9), true, (383173/1000000)⟩⟩, ⟨.polynomial 54, [20, 64, 426], ⟨areaIndex (1,6,9), true, (358583/1000000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,4,1), false, (29673/50000)⟩⟩, ⟨.polynomial 47, [30], ⟨areaIndex (3,5,1), false, (420713/500000)⟩⟩, ⟨.polynomial 47, [5], ⟨areaIndex (3,4,5), false, (88461/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [426, 451, 30, 470, 10, 32, 5], ⟨areaIndex (4,5,6), true, (240219/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,5,6), true, (240219/1000000)⟩, ⟨areaIndex (3,4,5), false, (88461/200000)⟩, ⟨areaIndex (3,5,1), false, (420713/500000)⟩, ⟨areaIndex (3,4,1), false, (29673/50000)⟩, ⟨areaIndex (1,6,9), true, (358583/1000000)⟩, ⟨areaIndex (4,1,9), true, (383173/1000000)⟩, ⟨areaIndex (4,5,1), true, (20327/50000)⟩, ⟨areaIndex (3,5,1), true, (111539/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [427, 452, 31, 471, 10, 20, 5], ⟨areaIndex (4,6,9), true, (264379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [15, 54, 56, 472, 426, 14], ⟨areaIndex (0,6,9), false, (138751/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [16, 55, 57, 473, 54, 10], ⟨areaIndex (3,4,6), true, (54131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [17, 56, 58, 474, 53, 63], ⟨areaIndex (3,5,6), true, (101507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [18, 57, 59, 475, 16, 30], ⟨areaIndex (3,6,9), true, (187747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [19, 58, 60, 476, 471, 54], ⟨areaIndex (5,6,7), false, (100543/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [431, 1, 15, 477, 434, 34], ⟨areaIndex (0,5,6), false, (285321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [432, 2, 16, 478, 22, 470], ⟨areaIndex (0,1,6), true, (29373/125000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,1,6), true, (29373/125000)⟩, ⟨areaIndex (0,5,6), false, (285321/500000)⟩, ⟨areaIndex (5,6,7), false, (100543/500000)⟩, ⟨areaIndex (3,6,9), true, (187747/1000000)⟩, ⟨areaIndex (3,5,6), true, (101507/500000)⟩, ⟨areaIndex (3,4,6), true, (54131/500000)⟩, ⟨areaIndex (0,6,9), false, (138751/250000)⟩, ⟨areaIndex (4,6,9), true, (264379/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [433, 3, 17, 479, 433], ⟨areaIndex (3,6,9), false, (297133/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 28, 64, 475, 472, 448, 13], ⟨areaIndex (1,7,9), true, (136283/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,6, true⟩, [8, 441, 40, 65, 8], ⟨areaIndex (0,6,7), false, (313271/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [9, 442, 41, 66, 473, 432], ⟨areaIndex (0,7,8), false, (469813/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [10, 443, 42, 67, 62, 8, 44], ⟨areaIndex (3,5,7), true, (125951/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,1, false⟩, [11, 444, 43, 68, 28, 465, 431], ⟨areaIndex (3,1,7), false, (1471/5000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [12, 445, 44, 69, 26, 9], ⟨areaIndex (3,7,9), true, (86981/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [13, 446, 45, 70, 26, 15, 459], ⟨areaIndex (4,5,7), true, (198979/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,5,7), true, (198979/1000000)⟩, ⟨areaIndex (3,7,9), true, (86981/500000)⟩, ⟨areaIndex (3,1,7), false, (1471/5000)⟩, ⟨areaIndex (3,5,7), true, (125951/500000)⟩, ⟨areaIndex (0,7,8), false, (469813/1000000)⟩, ⟨areaIndex (0,6,7), false, (313271/1000000)⟩, ⟨areaIndex (1,7,9), true, (136283/1000000)⟩, ⟨areaIndex (3,6,9), false, (297133/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [14, 447, 46, 71, 26, 15], ⟨areaIndex (4,7,9), true, (156753/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 38, 44, 4, 473, 462, 51], ⟨areaIndex (4,7,8), true, (28797/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [435, 39, 461, 2, 70, 68, 33], ⟨areaIndex (0,3,7), true, (434297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [436, 40, 462, 3, 16, 15, 471], ⟨areaIndex (3,6,7), true, (57041/500000)⟩⟩, ⟨.polynomial 31, [70, 444], ⟨areaIndex (0,3,4), true, (174847/500000)⟩⟩, ⟨.polynomial 32, [2, 487, 8], ⟨areaIndex (0,3,5), true, (779199/1000000)⟩⟩, ⟨.polynomial 32, [450, 3, 488], ⟨areaIndex (3,5,7), false, (174599/500000)⟩⟩, ⟨.polynomial 33, [494, 15, 475], ⟨areaIndex (0,3,1), true, (52623/125000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,3,1), true, (52623/125000)⟩, ⟨areaIndex (3,5,7), false, (174599/500000)⟩, ⟨areaIndex (0,3,5), true, (779199/1000000)⟩, ⟨areaIndex (0,3,4), true, (174847/500000)⟩, ⟨areaIndex (3,6,7), true, (57041/500000)⟩, ⟨areaIndex (0,3,7), true, (434297/1000000)⟩, ⟨areaIndex (4,7,8), true, (28797/250000)⟩, ⟨areaIndex (4,7,9), true, (156753/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [5, 54, 9], ⟨areaIndex (0,3,9), true, (11828/15625)⟩⟩, ⟨.polynomial 64, [450, 55, 10], ⟨areaIndex (0,3,7), false, (103327/200000)⟩⟩, ⟨.polynomial 64, [451, 7, 56], ⟨areaIndex (3,7,9), false, (2563/10000)⟩⟩, ⟨.polynomial 34, [49, 493, 11], ⟨areaIndex (0,4,5), true, (500169/1000000)⟩⟩, ⟨.polynomial 36, [15, 55, 49], ⟨areaIndex (3,5,1), true, (285621/500000)⟩⟩, ⟨.polynomial 37, [56, 14, 19], ⟨areaIndex (3,1,9), true, (504871/1000000)⟩⟩, ⟨.polynomial 39, [473, 13, 20], ⟨areaIndex (4,1,9), true, (96509/250000)⟩⟩, ⟨.polynomial 70, [7, 61, 12, 494, 456], ⟨areaIndex (0,1,7), true, (122721/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,1,7), true, (122721/1000000)⟩, ⟨areaIndex (4,1,9), true, (96509/250000)⟩, ⟨areaIndex (3,1,9), true, (504871/1000000)⟩, ⟨areaIndex (3,5,1), true, (285621/500000)⟩, ⟨areaIndex (0,4,5), true, (500169/1000000)⟩, ⟨areaIndex (3,7,9), false, (2563/10000)⟩, ⟨areaIndex (0,3,7), false, (103327/200000)⟩, ⟨areaIndex (0,3,9), true, (11828/15625)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 4, [10, 488, 501, 65, 48], ⟨areaIndex (3,5,8), true, (74547/500000)⟩⟩, ⟨.polynomial 71, [12, 13, 504, 41, 7], ⟨areaIndex (3,4,6), true, (113107/1000000)⟩⟩, ⟨.polynomial 57, [10, 1, 503, 5, 462], ⟨areaIndex (3,1,8), true, (63361/250000)⟩⟩, ⟨.polynomial 72, [504, 67, 10, 2, 463], ⟨areaIndex (3,8,9), true, (169127/1000000)⟩⟩, ⟨.polynomial 65, [507, 21, 11, 16, 10], ⟨areaIndex (3,6,9), true, (24809/125000)⟩⟩, ⟨.polynomial 58, [70, 2, 493, 8, 40], ⟨areaIndex (3,5,8), true, (157239/1000000)⟩⟩, ⟨.polynomial 73, [17, 483, 10, 494, 39], ⟨areaIndex (0,4,8), true, (89347/500000)⟩⟩, ⟨.polynomial 41, [17, 484, 11, 1, 462], ⟨areaIndex (3,4,5), true, (43101/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (3,4,5), true, (43101/250000)⟩, ⟨areaIndex (0,4,8), true, (89347/500000)⟩, ⟨areaIndex (3,5,8), true, (157239/1000000)⟩, ⟨areaIndex (3,6,9), true, (24809/125000)⟩, ⟨areaIndex (3,8,9), true, (169127/1000000)⟩, ⟨areaIndex (3,1,8), true, (63361/250000)⟩, ⟨areaIndex (3,4,6), true, (113107/1000000)⟩, ⟨areaIndex (3,5,8), true, (74547/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 9, [18, 484, 68, 0, 464], ⟨areaIndex (3,5,9), true, (133603/1000000)⟩⟩, ⟨.polynomial 74, [22, 484, 9, 49, 27], ⟨areaIndex (0,4,7), true, (4409/20000)⟩⟩, ⟨.polynomial 51, [23, 479, 508, 27, 19], ⟨areaIndex (0,7,9), true, (80997/500000)⟩⟩, ⟨.polynomial 75, [24, 474, 0, 23, 16], ⟨areaIndex (0,6,7), true, (57423/250000)⟩⟩, ⟨.polynomial 75, [25, 475, 1, 24, 33], ⟨areaIndex (3,7,9), true, (187921/1000000)⟩⟩, ⟨.polynomial 68, [29, 476, 63, 482, 39], ⟨areaIndex (4,7,9), true, (40817/250000)⟩⟩, ⟨.polynomial 76, [5, 477, 9, 483, 19], ⟨areaIndex (5,6,9), true, (24099/200000)⟩⟩, ⟨.polynomial 77, [492, 28, 9, 5, 503, 513, 35], ⟨areaIndex (3,4,5), true, (2227/12500)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,4,5), true, (2227/12500)⟩, ⟨areaIndex (5,6,9), true, (24099/200000)⟩, ⟨areaIndex (4,7,9), true, (40817/250000)⟩, ⟨areaIndex (3,7,9), true, (187921/1000000)⟩, ⟨areaIndex (0,6,7), true, (57423/250000)⟩, ⟨areaIndex (0,7,9), true, (80997/500000)⟩, ⟨areaIndex (0,4,7), true, (4409/20000)⟩, ⟨areaIndex (3,5,9), true, (133603/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 78, [505, 5, 491, 23, 56, 511, 34], ⟨areaIndex (0,4,9), true, (134003/250000)⟩⟩, ⟨.polynomial 79, [18, 520, 512, 15, 0, 501, 40], ⟨areaIndex (0,4,1), true, (161997/500000)⟩⟩, ⟨.polynomial 80, [40, 521, 7, 502, 513, 30, 41], ⟨areaIndex (0,1,7), true, (16133/125000)⟩⟩, ⟨.polynomial 81, [23, 15, 496, 26, 12, 10, 474], ⟨areaIndex (3,4,9), true, (20407/100000)⟩⟩, ⟨.polynomial 16, [2, 7, 495, 27, 1, 0, 470], ⟨areaIndex (0,4,7), true, (5711/25000)⟩⟩, ⟨.polynomial 66, [31, 35, 15, 0, 522, 37, 476], ⟨areaIndex (3,4,7), true, (646/3125)⟩⟩, ⟨.polynomial 43, [30, 8, 517, 0, 29, 497, 472], ⟨areaIndex (0,4,7), true, (3586/15625)⟩⟩, ⟨.polynomial 44, [31, 492, 25, 521, 518, 42, 480], ⟨areaIndex (5,1,7), true, (65249/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (5,1,7), true, (65249/500000)⟩, ⟨areaIndex (0,4,7), true, (3586/15625)⟩, ⟨areaIndex (3,4,7), true, (646/3125)⟩, ⟨areaIndex (0,4,7), true, (5711/25000)⟩, ⟨areaIndex (3,4,9), true, (20407/100000)⟩, ⟨areaIndex (0,1,7), true, (16133/125000)⟩, ⟨areaIndex (0,4,1), true, (161997/500000)⟩, ⟨areaIndex (0,4,9), true, (134003/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 19, [34, 487, 522, 19, 37, 9, 54], ⟨areaIndex (3,5,7), true, (258113/1000000)⟩⟩, ⟨.polynomial 82, [38, 523, 0], ⟨areaIndex (0,3,5), true, (78541/100000)⟩⟩, ⟨.polynomial 23, [529, 14, 38], ⟨areaIndex (0,3,7), true, (218387/500000)⟩⟩, ⟨.polynomial 53, [484, 16, 14], ⟨areaIndex (0,3,7), false, (97883/200000)⟩⟩, ⟨.polynomial 53, [1, 485, 15], ⟨areaIndex (0,7,9), false, (42927/200000)⟩⟩, ⟨.polynomial 53, [2, 18, 16], ⟨areaIndex (0,3,9), true, (786689/1000000)⟩⟩, ⟨.polynomial 24, [7, 528, 46], ⟨areaIndex (0,4,5), true, (521483/1000000)⟩⟩, ⟨.polynomial 27, [19, 20, 494], ⟨areaIndex (0,6,9), true, (242343/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,6,9), true, (242343/500000)⟩, ⟨areaIndex (0,4,5), true, (521483/1000000)⟩, ⟨areaIndex (0,3,9), true, (786689/1000000)⟩, ⟨areaIndex (0,7,9), false, (42927/200000)⟩, ⟨areaIndex (0,3,7), false, (97883/200000)⟩, ⟨areaIndex (0,3,7), true, (218387/500000)⟩, ⟨areaIndex (0,3,5), true, (78541/100000)⟩, ⟨areaIndex (3,5,7), true, (258113/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [521, 50, 507], ⟨areaIndex (3,4,7), true, (111609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [5, 45, 21, 536, 490, 4], ⟨areaIndex (0,6,9), false, (524977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [6, 46, 22, 537, 45, 1], ⟨areaIndex (3,4,6), true, (123929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [7, 47, 23, 538, 9, 10], ⟨areaIndex (3,5,6), true, (1857/8000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [8, 48, 24, 539, 6, 23], ⟨areaIndex (3,6,9), true, (43817/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 49, 25, 540, 6, 21, 53], ⟨areaIndex (4,5,6), true, (4096/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [495, 1, 6, 541, 495], ⟨areaIndex (3,6,9), false, (65411/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,6, false⟩, [5, 502, 28, 27, 542, 0], ⟨areaIndex (3,6,7), false, (118083/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,6,7), false, (118083/1000000)⟩, ⟨areaIndex (3,6,9), false, (65411/250000)⟩, ⟨areaIndex (4,5,6), true, (4096/15625)⟩, ⟨areaIndex (3,6,9), true, (43817/200000)⟩, ⟨areaIndex (3,5,6), true, (1857/8000)⟩, ⟨areaIndex (3,4,6), true, (123929/1000000)⟩, ⟨areaIndex (0,6,9), false, (524977/1000000)⟩, ⟨areaIndex (3,4,7), true, (111609/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 503, 29, 28, 9, 2, 516], ⟨areaIndex (4,5,7), true, (221099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [490, 17, 516, 0, 6, 5, 525], ⟨areaIndex (3,6,7), true, (122491/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,6,7), true, (122491/1000000)⟩, ⟨areaIndex (4,5,7), true, (221099/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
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
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 0) (u := 2) (low := (122491/1000000)) (high := (118083/1000000))
    hstate61 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmpp
