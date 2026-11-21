module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/RE route rmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmpppm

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

open UpperSigns.AB_RE (base)

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,7,0) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (1,7,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf2 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (1,6,4) true) :: tb2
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
  have hf4 : SFact.Holds W (Bracket.fact (1,7,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,7,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (1,7,4) true
    change 0 < sarea (W 1) (W 7) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (1,7,4) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb6 := (Bracket.fact (7,0,9) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (0,7,4)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb8 := (Bracket.fact (7,9,4) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb9 := (Bracket.fact (3,6,5) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb10 := (Bracket.fact (6,2,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb11 := (Bracket.fact (7,2,5) false) :: tb10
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
  have hf12 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,8,5) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb14 := (Bracket.fact (5,6,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 7) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (5,7,0) false
    exact h
  let tb15 := (Bracket.fact (5,7,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,9,2) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,3) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb18 := (Bracket.fact (2,4,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,6,7,8⟩) ht18
      (by decide : Plucker.infer ⟨0,2,6,7,8⟩ tb18 = some (Bracket.fact (0,7,8) false))
  let tb19 := (Bracket.fact (0,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 5 1 0 3 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 5 6 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (3,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,0,2,3,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,0,2,3,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 7 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 4 7 2 3 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 6 7 0 2 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 0 7 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 2 4 0 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 0 4 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 0 4 2 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.affine (0,2,3,4)
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C116

namespace C117
def rel : Relation := Relation.six 4 7 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.six 0 6 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C122

namespace C123
def rel : Relation := Relation.six 2 4 0 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.supportPent (3,6,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C128

namespace C129
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C129

namespace C130
def rel : Relation := Relation.six 5 1 0 2 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C130

namespace C131
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.supportPent (2,0,1,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C138

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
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
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    equation_clause hs C113.rel true (by decide) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel false (by decide) (by decide +kernel),
    equation_clause hs C117.rel true (by decide) (by decide +kernel),
    equation_clause hs C118.rel false (by decide) (by decide +kernel),
    equation_clause hs C119.rel false (by decide) (by decide +kernel),
    equation_clause hs C120.rel false (by decide) (by decide +kernel),
    equation_clause hs C121.rel true (by decide) (by decide +kernel),
    equation_clause hs C122.rel false (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel true (by decide) (by decide +kernel),
    equation_clause hs C125.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,6,1,0,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C127.rel true (by decide) (by decide +kernel),
    equation_clause hs C128.rel false (by decide) (by decide +kernel),
    equation_clause hs C129.rel false (by decide) (by decide +kernel),
    equation_clause hs C130.rel true (by decide) (by decide +kernel),
    equation_clause hs C131.rel true (by decide) (by decide +kernel),
    equation_clause hs C132.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,6,3) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C134.rel false (by decide) (by decide +kernel),
    equation_clause hs C135.rel false (by decide) (by decide +kernel),
    equation_clause hs C136.rel true (by decide) (by decide +kernel),
    equation_clause hs C137.rel false (by decide) (by decide +kernel),
    equation_clause hs C138.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 53, 26], ⟨areaIndex (0,4,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 0, [15, 62, 27], ⟨areaIndex (0,7,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [14, 50, 40], ⟨areaIndex (2,3,7), false, (47399/100000)⟩⟩, ⟨.polynomial 2, [75, 65, 73, 69, 23], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [65, 58, 64, 59, 2], ⟨areaIndex (0,4,6), true, (129087/1000000)⟩⟩, ⟨.polynomial 4, [77, 45, 1, 57, 22], ⟨areaIndex (2,3,1), true, (28039/250000)⟩⟩, ⟨.polynomial 5, [72, 39, 2, 45, 9], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [78, 45, 73, 55, 19], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,7), true, (68553/500000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (2,3,1), true, (28039/250000)⟩, ⟨areaIndex (0,4,6), true, (129087/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,3,7), false, (47399/100000)⟩, ⟨areaIndex (0,7,8), false, (566989/1000000)⟩, ⟨areaIndex (0,4,7), false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [71, 47, 3, 49, 25], ⟨areaIndex (4,5,6), true, (96317/1000000)⟩⟩, ⟨.polynomial 8, [61, 40, 58, 50, 12], ⟨areaIndex (2,4,5), true, (174411/1000000)⟩⟩, ⟨.polynomial 9, [59, 48, 58, 50, 22], ⟨areaIndex (4,1,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 10, [7, 39, 67, 51, 11], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩, ⟨.polynomial 11, [80, 50, 76, 60, 11], ⟨areaIndex (2,3,7), true, (8513/62500)⟩⟩, ⟨.polynomial 12, [3, 6, 4, 85, 59, 79, 29], ⟨areaIndex (2,4,6), true, (105227/1000000)⟩⟩, ⟨.polynomial 13, [42, 86, 57, 80, 61, 10, 23], ⟨areaIndex (0,3,9), true, (29317/250000)⟩⟩, ⟨.polynomial 14, [56, 72, 46, 8, 50, 10, 18], ⟨areaIndex (0,5,6), true, (107243/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6), true, (107243/1000000)⟩, ⟨areaIndex (0,3,9), true, (29317/250000)⟩, ⟨areaIndex (2,4,6), true, (105227/1000000)⟩, ⟨areaIndex (2,3,7), true, (8513/62500)⟩, ⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (4,1,7), true, (157597/1000000)⟩, ⟨areaIndex (2,4,5), true, (174411/1000000)⟩, ⟨areaIndex (4,5,6), true, (96317/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [57, 72, 47, 1, 56, 74, 17], ⟨areaIndex (0,4,9), true, (119763/1000000)⟩⟩, ⟨.polynomial 16, [10, 65, 72, 69, 81, 3, 37], ⟨areaIndex (3,6,7), true, (23657/250000)⟩⟩, ⟨.polynomial 17, [84, 61, 54, 88, 1, 12, 27], ⟨areaIndex (0,3,9), true, (29641/250000)⟩⟩, ⟨.polynomial 18, [85, 65, 60, 88, 82, 70, 35], ⟨areaIndex (2,4,6), true, (120287/1000000)⟩⟩, ⟨.polynomial 19, [49, 7, 65, 58, 67, 54, 30], ⟨areaIndex (3,7,9), true, (93567/1000000)⟩⟩, ⟨.polynomial 20, [60, 80, 16, 56, 14, 52, 38], ⟨areaIndex (5,1,6), true, (13999/125000)⟩⟩, ⟨.polynomial 21, [88, 46, 58, 81, 3, 53, 23], ⟨areaIndex (0,4,9), true, (59973/500000)⟩⟩, ⟨.polynomial 22, [95, 14, 75, 7, 89, 69, 43], ⟨areaIndex (3,5,6), true, (37471/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,6), true, (37471/250000)⟩, ⟨areaIndex (0,4,9), true, (59973/500000)⟩, ⟨areaIndex (5,1,6), true, (13999/125000)⟩, ⟨areaIndex (3,7,9), true, (93567/1000000)⟩, ⟨areaIndex (2,4,6), true, (120287/1000000)⟩, ⟨areaIndex (0,3,9), true, (29641/250000)⟩, ⟨areaIndex (3,6,7), true, (23657/250000)⟩, ⟨areaIndex (0,4,9), true, (119763/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [64, 79, 12, 6, 20, 51, 41], ⟨areaIndex (1,6,7), true, (100807/1000000)⟩⟩, ⟨.polynomial 24, [94, 9, 71], ⟨areaIndex (0,2,5), true, (293243/1000000)⟩⟩, ⟨.polynomial 25, [43, 18, 64], ⟨areaIndex (0,3,7), false, (76153/125000)⟩⟩, ⟨.polynomial 26, [20, 82, 9], ⟨areaIndex (0,3,7), true, (295029/1000000)⟩⟩, ⟨.polynomial 27, [20, 42, 54], ⟨areaIndex (0,7,8), false, (522883/1000000)⟩⟩, ⟨.polynomial 28, [16, 77, 67], ⟨areaIndex (2,3,4), true, (10069/31250)⟩⟩, ⟨.polynomial 29, [76, 74, 8], ⟨areaIndex (2,5,1), true, (37249/125000)⟩⟩, ⟨.polynomial 30, [69, 10, 56], ⟨areaIndex (3,4,9), true, (279567/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,9), true, (279567/1000000)⟩, ⟨areaIndex (2,5,1), true, (37249/125000)⟩, ⟨areaIndex (2,3,4), true, (10069/31250)⟩, ⟨areaIndex (0,7,8), false, (522883/1000000)⟩, ⟨areaIndex (0,3,7), true, (295029/1000000)⟩, ⟨areaIndex (0,3,7), false, (76153/125000)⟩, ⟨areaIndex (0,2,5), true, (293243/1000000)⟩, ⟨areaIndex (1,6,7), true, (100807/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [65, 14, 7], ⟨areaIndex (3,1,7), true, (57687/200000)⟩⟩, ⟨.polynomial 32, [3], ⟨areaIndex (2,3,1), true, (10069/31250)⟩⟩, ⟨.polynomial 33, [74], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.polynomial 34, [76], ⟨areaIndex (3,5,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [55, 82, 20, 105, 102, 6, 77], ⟨areaIndex (3,4,6), true, (6833/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [56, 83, 21, 106, 9, 24, 71], ⟨areaIndex (3,6,7), true, (25389/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [55, 1, 33, 31, 98, 75], ⟨areaIndex (4,6,8), true, (74199/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [56, 77, 31, 11, 98, 74, 70], ⟨areaIndex (5,1,7), true, (7893/50000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,1,7), true, (7893/50000)⟩, ⟨areaIndex (4,6,8), true, (74199/250000)⟩, ⟨areaIndex (3,6,7), true, (25389/200000)⟩, ⟨areaIndex (3,4,6), true, (6833/20000)⟩, ⟨areaIndex (3,5,1), false, (721/1000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (10069/31250)⟩, ⟨areaIndex (3,1,7), true, (57687/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,4, true⟩, [13, 2, 95, 33, 106, 32], ⟨areaIndex (0,4,6), true, (130111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [14, 3, 96, 34, 104, 82, 71], ⟨areaIndex (4,5,6), true, (67747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [15, 4, 97, 35, 30, 82, 31], ⟨areaIndex (4,1,6), true, (206087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [16, 5, 98, 36, 20, 11, 68], ⟨areaIndex (4,6,9), true, (63547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [17, 6, 99, 37, 103, 79, 4], ⟨areaIndex (5,1,6), true, (77513/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [59, 6, 99, 4, 117, 15, 95], ⟨areaIndex (2,3,6), true, (121309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [60, 7, 100, 5, 63, 83], ⟨areaIndex (3,4,6), false, (287283/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [61, 8, 101, 6, 61], ⟨areaIndex (4,6,8), false, (264939/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,8), false, (264939/500000)⟩, ⟨areaIndex (3,4,6), false, (287283/500000)⟩, ⟨areaIndex (2,3,6), true, (121309/1000000)⟩, ⟨areaIndex (5,1,6), true, (77513/500000)⟩, ⟨areaIndex (4,6,9), true, (63547/500000)⟩, ⟨areaIndex (4,1,6), true, (206087/1000000)⟩, ⟨areaIndex (4,5,6), true, (67747/500000)⟩, ⟨areaIndex (0,4,6), true, (130111/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [62, 74, 101, 40, 120, 18, 98], ⟨areaIndex (2,3,7), true, (177927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [20, 72, 103, 104, 41, 109], ⟨areaIndex (0,4,6), true, (7391/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [62, 88, 98, 1, 71, 70], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [63, 89, 99, 2, 25, 116, 114], ⟨areaIndex (0,5,7), true, (54129/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [64, 90, 100, 3, 18, 55], ⟨areaIndex (3,1,7), false, (146019/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [65, 91, 101, 4, 22, 88, 84], ⟨areaIndex (5,1,7), true, (95247/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 92, 102, 5, 100, 30, 12], ⟨areaIndex (5,6,7), true, (112471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 12, 99, 35, 100, 84, 79], ⟨areaIndex (5,6,9), true, (136733/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,9), true, (136733/1000000)⟩, ⟨areaIndex (5,6,7), true, (112471/1000000)⟩, ⟨areaIndex (5,1,7), true, (95247/500000)⟩, ⟨areaIndex (3,1,7), false, (146019/250000)⟩, ⟨areaIndex (0,5,7), true, (54129/250000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (0,4,6), true, (7391/50000)⟩, ⟨areaIndex (2,3,7), true, (177927/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 12, 98, 36, 126, 44, 112], ⟨areaIndex (0,1,6), true, (47287/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [63, 12, 101, 103, 8, 91, 24], ⟨areaIndex (3,6,7), true, (6517/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [64, 13, 102, 104, 106, 88, 47], ⟨areaIndex (4,6,7), true, (100157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [63, 89, 93, 97, 13, 39, 105], ⟨areaIndex (2,6,7), true, (50991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [63, 17, 93, 23, 26, 109], ⟨areaIndex (2,1,6), true, (15099/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [64, 18, 94, 24, 102, 25], ⟨areaIndex (3,5,6), false, (44537/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [65, 19, 95, 25, 65], ⟨areaIndex (4,1,6), false, (88369/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [16, 4, 5, 101, 59, 51, 6], ⟨areaIndex (0,1,7), true, (49793/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,7), true, (49793/500000)⟩, ⟨areaIndex (4,1,6), false, (88369/200000)⟩, ⟨areaIndex (3,5,6), false, (44537/100000)⟩, ⟨areaIndex (2,1,6), true, (15099/125000)⟩, ⟨areaIndex (2,6,7), true, (50991/500000)⟩, ⟨areaIndex (4,6,7), true, (100157/1000000)⟩, ⟨areaIndex (3,6,7), true, (6517/50000)⟩, ⟨areaIndex (0,1,6), true, (47287/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [17, 5, 6, 102, 97, 1], ⟨areaIndex (1,6,7), false, (55419/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [12, 40, 7, 98, 137, 135, 133], ⟨areaIndex (0,2,6), true, (15327/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [18, 89, 92, 7, 16, 126], ⟨areaIndex (0,4,7), true, (157123/1000000)⟩⟩, ⟨.polynomial 35, [33, 72], ⟨areaIndex (2,3,9), true, (221939/1000000)⟩⟩, ⟨.polynomial 36, [108, 68], ⟨areaIndex (3,4,9), true, (322933/1000000)⟩⟩, ⟨.polynomial 37, [3, 19, 49], ⟨areaIndex (0,2,4), true, (390723/1000000)⟩⟩, ⟨.polynomial 38, [4, 125, 10], ⟨areaIndex (0,2,7), true, (158799/500000)⟩⟩, ⟨.polynomial 39, [88, 4, 109], ⟨areaIndex (0,3,7), false, (589207/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,7), false, (589207/1000000)⟩, ⟨areaIndex (0,2,7), true, (158799/500000)⟩, ⟨areaIndex (0,2,4), true, (390723/1000000)⟩, ⟨areaIndex (3,4,9), true, (322933/1000000)⟩, ⟨areaIndex (2,3,9), true, (221939/1000000)⟩, ⟨areaIndex (0,4,7), true, (157123/1000000)⟩, ⟨areaIndex (0,2,6), true, (15327/125000)⟩, ⟨areaIndex (1,6,7), false, (55419/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [86, 22, 126], ⟨areaIndex (4,6,8), false, (512169/1000000)⟩⟩, ⟨.polynomial 0, [87, 6, 99], ⟨areaIndex (0,7,8), false, (251433/500000)⟩⟩, ⟨.polynomial 1, [25, 122, 112], ⟨areaIndex (2,3,4), true, (363927/1000000)⟩⟩, ⟨.polynomial 41, [55, 14, 32], ⟨areaIndex (2,4,1), true, (223583/500000)⟩⟩, ⟨.polynomial 42, [122, 118, 20], ⟨areaIndex (2,5,9), true, (322733/1000000)⟩⟩, ⟨.polynomial 43, [110, 19, 52], ⟨areaIndex (3,1,7), true, (324147/1000000)⟩⟩, ⟨.polynomial 2, [150, 66, 148, 144, 98], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [12, 133, 139, 134, 5], ⟨areaIndex (0,4,6), true, (78703/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,6), true, (78703/500000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (3,1,7), true, (324147/1000000)⟩, ⟨areaIndex (2,5,9), true, (322733/1000000)⟩, ⟨areaIndex (2,4,1), true, (223583/500000)⟩, ⟨areaIndex (2,3,4), true, (363927/1000000)⟩, ⟨areaIndex (0,7,8), false, (251433/500000)⟩, ⟨areaIndex (4,6,8), false, (512169/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [146, 113, 1, 43, 83], ⟨areaIndex (0,3,6), true, (57881/500000)⟩⟩, ⟨.polynomial 44, [6, 116, 47, 122, 84], ⟨areaIndex (2,3,5), true, (4356/15625)⟩⟩, ⟨.polynomial 45, [7, 115, 48, 45, 85], ⟨areaIndex (2,3,6), true, (10263/62500)⟩⟩, ⟨.polynomial 46, [13, 124, 146, 8, 100], ⟨areaIndex (2,4,5), true, (39909/200000)⟩⟩, ⟨.polynomial 47, [14, 121, 144, 9, 101], ⟨areaIndex (2,4,8), true, (172103/500000)⟩⟩, ⟨.polynomial 48, [18, 122, 145, 123, 102], ⟨areaIndex (4,7,8), true, (47153/500000)⟩⟩, ⟨.polynomial 49, [6, 0, 146, 27, 13], ⟨areaIndex (0,4,7), true, (82349/500000)⟩⟩, ⟨.polynomial 9, [11, 125, 135, 127, 99], ⟨areaIndex (4,1,7), true, (160803/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,1,7), true, (160803/1000000)⟩, ⟨areaIndex (0,4,7), true, (82349/500000)⟩, ⟨areaIndex (4,7,8), true, (47153/500000)⟩, ⟨areaIndex (2,4,8), true, (172103/500000)⟩, ⟨areaIndex (2,4,5), true, (39909/200000)⟩, ⟨areaIndex (2,3,6), true, (10263/62500)⟩, ⟨areaIndex (2,3,5), true, (4356/15625)⟩, ⟨areaIndex (0,3,6), true, (57881/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [129, 112, 123, 117, 53], ⟨areaIndex (3,5,9), true, (213783/1000000)⟩⟩, ⟨.polynomial 51, [159, 129, 77, 55, 98], ⟨areaIndex (0,3,1), true, (113277/1000000)⟩⟩, ⟨.polynomial 52, [0, 121, 149, 130, 54], ⟨areaIndex (0,4,1), true, (108921/1000000)⟩⟩, ⟨.polynomial 53, [57, 119, 134, 131, 100], ⟨areaIndex (3,1,9), true, (6739/62500)⟩⟩, ⟨.polynomial 54, [132, 116, 0, 123, 56], ⟨areaIndex (4,1,9), true, (107987/1000000)⟩⟩, ⟨.polynomial 55, [10, 51, 139, 56, 31], ⟨areaIndex (2,4,6), true, (60649/500000)⟩⟩, ⟨.polynomial 56, [12, 14, 140, 160, 11, 157, 114], ⟨areaIndex (3,5,6), true, (195373/1000000)⟩⟩, ⟨.polynomial 57, [119, 161, 3, 158, 6, 4, 59], ⟨areaIndex (0,4,9), true, (145841/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,9), true, (145841/1000000)⟩, ⟨areaIndex (3,5,6), true, (195373/1000000)⟩, ⟨areaIndex (2,4,6), true, (60649/500000)⟩, ⟨areaIndex (4,1,9), true, (107987/1000000)⟩, ⟨areaIndex (3,1,9), true, (6739/62500)⟩, ⟨areaIndex (0,4,1), true, (108921/1000000)⟩, ⟨areaIndex (0,3,1), true, (113277/1000000)⟩, ⟨areaIndex (3,5,9), true, (213783/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [62, 151, 129, 25, 13, 32, 24], ⟨areaIndex (2,1,6), true, (6437/50000)⟩⟩, ⟨.polynomial 59, [22, 153, 137, 164, 63, 1, 106], ⟨areaIndex (0,3,9), true, (165863/1000000)⟩⟩, ⟨.polynomial 60, [153, 13, 151, 4, 152, 146, 118], ⟨areaIndex (6,7,8), true, (53987/500000)⟩⟩, ⟨.polynomial 61, [140, 28, 162, 50, 164, 147, 116], ⟨areaIndex (2,5,7), true, (93329/500000)⟩⟩, ⟨.polynomial 62, [45, 10, 155, 135, 48, 133, 47], ⟨areaIndex (0,5,6), true, (61933/500000)⟩⟩, ⟨.polynomial 63, [17, 134, 59, 67, 147, 141, 65], ⟨areaIndex (2,4,6), true, (175807/1000000)⟩⟩, ⟨.polynomial 64, [148, 24, 47, 68, 2, 135, 66], ⟨areaIndex (2,6,7), true, (116149/1000000)⟩⟩, ⟨.polynomial 65, [127, 141, 10, 137, 132, 25, 68], ⟨areaIndex (3,7,9), true, (159599/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,7,9), true, (159599/1000000)⟩, ⟨areaIndex (2,6,7), true, (116149/1000000)⟩, ⟨areaIndex (2,4,6), true, (175807/1000000)⟩, ⟨areaIndex (0,5,6), true, (61933/500000)⟩, ⟨areaIndex (2,5,7), true, (93329/500000)⟩, ⟨areaIndex (6,7,8), true, (53987/500000)⟩, ⟨areaIndex (0,3,9), true, (165863/1000000)⟩, ⟨areaIndex (2,1,6), true, (6437/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [15, 152, 27, 142, 36, 134, 115], ⟨areaIndex (4,7,9), true, (3747/40000)⟩⟩, ⟨.polynomial 21, [171, 129, 36, 164, 7, 136, 69], ⟨areaIndex (0,4,9), true, (159583/1000000)⟩⟩, ⟨.polynomial 67, [176, 128, 149, 161, 162, 3, 41], ⟨areaIndex (0,2,9), true, (3169/31250)⟩⟩, ⟨.polynomial 23, [147, 162, 16, 49, 17, 48, 124], ⟨areaIndex (1,6,7), true, (1677/15625)⟩⟩, ⟨.polynomial 68, [42, 28, 6], ⟨areaIndex (0,2,4), true, (455829/1000000)⟩⟩, ⟨.polynomial 24, [43, 8, 155], ⟨areaIndex (0,2,5), true, (169741/500000)⟩⟩, ⟨.polynomial 69, [44, 165, 7], ⟨areaIndex (0,2,7), true, (66353/200000)⟩⟩, ⟨.polynomial 25, [128, 24, 149], ⟨areaIndex (0,3,7), false, (9088/15625)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,7), false, (9088/15625)⟩, ⟨areaIndex (0,2,7), true, (66353/200000)⟩, ⟨areaIndex (0,2,5), true, (169741/500000)⟩, ⟨areaIndex (0,2,4), true, (455829/1000000)⟩, ⟨areaIndex (1,6,7), true, (1677/15625)⟩, ⟨areaIndex (0,2,9), true, (3169/31250)⟩, ⟨areaIndex (0,4,9), true, (159583/1000000)⟩, ⟨areaIndex (4,7,9), true, (3747/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [31, 11, 17], ⟨areaIndex (0,3,5), true, (435001/1000000)⟩⟩, ⟨.polynomial 26, [32, 168, 55], ⟨areaIndex (0,3,7), true, (169551/500000)⟩⟩, ⟨.polynomial 71, [34, 128, 168], ⟨areaIndex (4,6,8), false, (502583/1000000)⟩⟩, ⟨.polynomial 27, [28, 129, 29], ⟨areaIndex (0,7,8), false, (98797/200000)⟩⟩, ⟨.polynomial 72, [171, 170, 17], ⟨areaIndex (0,7,8), true, (146987/500000)⟩⟩, ⟨.polynomial 73, [15, 20, 74], ⟨areaIndex (2,4,1), true, (255317/500000)⟩⟩, ⟨.polynomial 74, [16, 160, 74], ⟨areaIndex (2,4,9), true, (395901/1000000)⟩⟩, ⟨.polynomial 29, [165, 22, 74], ⟨areaIndex (2,5,1), true, (188383/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,1), true, (188383/500000)⟩, ⟨areaIndex (2,4,9), true, (395901/1000000)⟩, ⟨areaIndex (2,4,1), true, (255317/500000)⟩, ⟨areaIndex (0,7,8), true, (146987/500000)⟩, ⟨areaIndex (0,7,8), false, (98797/200000)⟩, ⟨areaIndex (4,6,8), false, (502583/1000000)⟩, ⟨areaIndex (0,3,7), true, (169551/500000)⟩, ⟨areaIndex (0,3,5), true, (435001/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [158, 16, 15], ⟨areaIndex (3,4,9), true, (173137/500000)⟩⟩, ⟨.polynomial 75, [26, 154, 76], ⟨areaIndex (3,5,1), true, (443399/1000000)⟩⟩, ⟨.polynomial 76, [11, 6], ⟨areaIndex (0,2,8), true, (85781/500000)⟩⟩, ⟨.polynomial 77, [46, 142], ⟨areaIndex (0,5,9), true, (105053/1000000)⟩⟩, ⟨.polynomial 32, [49], ⟨areaIndex (2,3,1), true, (363927/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨areaIndex (3,4,5), false, (556601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [145, 172, 25, 60, 192, 51, 167], ⟨areaIndex (3,4,6), true, (17509/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [146, 173, 26, 61, 13, 78, 161], ⟨areaIndex (3,6,7), true, (17677/125000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,6,7), true, (17677/125000)⟩, ⟨areaIndex (3,4,6), true, (17509/50000)⟩, ⟨areaIndex (3,4,5), false, (556601/1000000)⟩, ⟨areaIndex (2,3,1), true, (363927/1000000)⟩, ⟨areaIndex (0,5,9), true, (105053/1000000)⟩, ⟨areaIndex (0,2,8), true, (85781/500000)⟩, ⟨areaIndex (3,5,1), true, (443399/1000000)⟩, ⟨areaIndex (3,4,9), true, (173137/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [147, 174, 27, 62, 41, 176, 158], ⟨areaIndex (4,6,7), true, (102663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [78, 26, 184, 63, 23, 10, 24], ⟨areaIndex (4,6,9), true, (39481/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [147, 3, 50, 49, 190, 167], ⟨areaIndex (4,6,8), true, (306987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [148, 169, 44, 17, 191, 168], ⟨areaIndex (4,7,8), true, (47573/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [20, 4, 187, 51, 195, 173, 162], ⟨areaIndex (4,5,6), true, (139193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [21, 5, 188, 52, 42, 173, 45], ⟨areaIndex (4,1,6), true, (106399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [22, 6, 189, 53, 193, 12, 80], ⟨areaIndex (5,1,6), true, (168431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [149, 4, 189, 55, 152, 172], ⟨areaIndex (3,4,6), false, (54077/100000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,6), false, (54077/100000)⟩, ⟨areaIndex (5,1,6), true, (168431/1000000)⟩, ⟨areaIndex (4,1,6), true, (106399/500000)⟩, ⟨areaIndex (4,5,6), true, (139193/1000000)⟩, ⟨areaIndex (4,7,8), true, (47573/500000)⟩, ⟨areaIndex (4,6,8), true, (306987/1000000)⟩, ⟨areaIndex (4,6,9), true, (39481/250000)⟩, ⟨areaIndex (4,6,7), true, (102663/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [150, 4, 19, 49, 150], ⟨areaIndex (0,7,8), false, (98629/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [151, 5, 20, 50, 209, 62, 187], ⟨areaIndex (2,3,7), true, (49693/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 39, 192, 193, 51, 198], ⟨areaIndex (0,4,6), true, (161937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [151, 177, 187, 1, 29, 26, 202], ⟨areaIndex (0,5,7), true, (224523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [152, 178, 188, 2, 15, 143], ⟨areaIndex (3,1,7), false, (578197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [153, 179, 189, 3, 22, 20], ⟨areaIndex (4,7,9), true, (5229/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [154, 180, 190, 4, 22, 20, 173], ⟨areaIndex (5,1,7), true, (204269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [155, 181, 191, 5, 189, 48, 10], ⟨areaIndex (5,6,7), true, (121337/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,6,7), true, (121337/1000000)⟩, ⟨areaIndex (5,1,7), true, (204269/1000000)⟩, ⟨areaIndex (4,7,9), true, (5229/50000)⟩, ⟨areaIndex (3,1,7), false, (578197/1000000)⟩, ⟨areaIndex (0,5,7), true, (224523/1000000)⟩, ⟨areaIndex (0,4,6), true, (161937/1000000)⟩, ⟨areaIndex (2,3,7), true, (49693/250000)⟩, ⟨areaIndex (0,7,8), false, (98629/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [153, 10, 47, 42, 67, 173, 168], ⟨areaIndex (5,6,9), true, (5951/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [19, 175, 179, 183, 20, 27, 25], ⟨areaIndex (2,1,7), true, (48823/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [149, 12, 179, 19, 218, 37, 216], ⟨areaIndex (0,2,6), true, (131497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [150, 13, 180, 20, 213, 57], ⟨areaIndex (0,3,6), true, (118893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [151, 14, 181, 21, 23, 30], ⟨areaIndex (2,1,6), true, (28507/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [152, 15, 182, 22, 152], ⟨areaIndex (4,1,6), false, (86663/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [14, 21, 22, 188, 183, 0], ⟨areaIndex (1,6,7), false, (258877/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [36, 52, 19, 22, 12, 211], ⟨areaIndex (0,4,7), true, (8621/50000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,7), true, (8621/50000)⟩, ⟨areaIndex (1,6,7), false, (258877/1000000)⟩, ⟨areaIndex (4,1,6), false, (86663/200000)⟩, ⟨areaIndex (2,1,6), true, (28507/200000)⟩, ⟨areaIndex (0,3,6), true, (118893/1000000)⟩, ⟨areaIndex (0,2,6), true, (131497/1000000)⟩, ⟨areaIndex (2,1,7), true, (48823/125000)⟩, ⟨areaIndex (5,6,9), true, (5951/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [5, 13, 50], ⟨areaIndex (0,2,4), true, (469241/1000000)⟩⟩, ⟨.polynomial 39, [170, 1, 191], ⟨areaIndex (0,3,7), false, (57391/100000)⟩⟩, ⟨.polynomial 78, [6, 209, 26], ⟨areaIndex (0,3,7), true, (353309/1000000)⟩⟩, ⟨.polynomial 40, [169, 16, 209], ⟨areaIndex (4,6,8), false, (124513/250000)⟩⟩, ⟨.polynomial 0, [170, 4, 24], ⟨areaIndex (0,7,8), false, (485423/1000000)⟩⟩, ⟨.polynomial 1, [19, 205, 195], ⟨areaIndex (2,3,4), true, (96193/250000)⟩⟩, ⟨.polynomial 41, [56, 9, 24], ⟨areaIndex (2,4,1), true, (26557/50000)⟩⟩, ⟨.polynomial 79, [57, 201, 29], ⟨areaIndex (2,4,9), true, (426731/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,9), true, (426731/1000000)⟩, ⟨areaIndex (2,4,1), true, (26557/50000)⟩, ⟨areaIndex (2,3,4), true, (96193/250000)⟩, ⟨areaIndex (0,7,8), false, (485423/1000000)⟩, ⟨areaIndex (4,6,8), false, (124513/250000)⟩, ⟨areaIndex (0,3,7), true, (353309/1000000)⟩, ⟨areaIndex (0,3,7), false, (57391/100000)⟩, ⟨areaIndex (0,2,4), true, (469241/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [206, 202, 15], ⟨areaIndex (2,5,9), true, (13391/40000)⟩⟩, ⟨.polynomial 80, [199, 57, 19], ⟨areaIndex (3,4,9), true, (357179/1000000)⟩⟩, ⟨.polynomial 81, [67, 195, 27], ⟨areaIndex (3,5,1), true, (114201/250000)⟩⟩, ⟨.polynomial 43, [196, 35, 55], ⟨areaIndex (3,1,7), true, (21359/62500)⟩⟩, ⟨.polynomial 82, [234, 224, 41, 73, 184], ⟨areaIndex (0,1,8), true, (120621/1000000)⟩⟩, ⟨.polynomial 3, [13, 219, 225, 220, 8], ⟨areaIndex (0,4,6), true, (165993/1000000)⟩⟩, ⟨.polynomial 44, [8, 3, 41, 207, 169], ⟨areaIndex (2,3,5), true, (2531/8000)⟩⟩, ⟨.polynomial 45, [9, 200, 42, 40, 170], ⟨areaIndex (2,3,6), true, (186223/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,6), true, (186223/1000000)⟩, ⟨areaIndex (2,3,5), true, (2531/8000)⟩, ⟨areaIndex (0,4,6), true, (165993/1000000)⟩, ⟨areaIndex (0,1,8), true, (120621/1000000)⟩, ⟨areaIndex (3,1,7), true, (21359/62500)⟩, ⟨areaIndex (3,5,1), true, (114201/250000)⟩, ⟨areaIndex (3,4,9), true, (357179/1000000)⟩, ⟨areaIndex (2,5,9), true, (13391/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [15, 209, 231, 10, 185], ⟨areaIndex (2,4,5), true, (45927/200000)⟩⟩, ⟨.polynomial 47, [16, 206, 229, 11, 186], ⟨areaIndex (2,4,8), true, (185071/500000)⟩⟩, ⟨.polynomial 48, [18, 207, 230, 208, 187], ⟨areaIndex (4,7,8), true, (96001/1000000)⟩⟩, ⟨.polynomial 49, [5, 0, 231, 42, 15], ⟨areaIndex (0,4,7), true, (175049/1000000)⟩⟩, ⟨.polynomial 9, [13, 210, 220, 212, 184], ⟨areaIndex (4,1,7), true, (43159/250000)⟩⟩, ⟨.polynomial 83, [221, 11, 13, 211, 185], ⟨areaIndex (4,7,9), true, (110461/1000000)⟩⟩, ⟨.polynomial 51, [244, 214, 83, 49, 183], ⟨areaIndex (0,3,1), true, (118861/1000000)⟩⟩, ⟨.polynomial 10, [0, 82, 231, 215, 175], ⟨areaIndex (0,4,1), true, (112141/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,1), true, (112141/1000000)⟩, ⟨areaIndex (0,3,1), true, (118861/1000000)⟩, ⟨areaIndex (4,7,9), true, (110461/1000000)⟩, ⟨areaIndex (4,1,7), true, (43159/250000)⟩, ⟨areaIndex (0,4,7), true, (175049/1000000)⟩, ⟨areaIndex (4,7,8), true, (96001/1000000)⟩, ⟨areaIndex (2,4,8), true, (185071/500000)⟩, ⟨areaIndex (2,4,5), true, (45927/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [51, 83, 219, 216, 185], ⟨areaIndex (3,1,9), true, (118473/1000000)⟩⟩, ⟨.polynomial 54, [217, 201, 0, 208, 141], ⟨areaIndex (4,1,9), true, (109811/1000000)⟩⟩, ⟨.polynomial 56, [11, 12, 224, 244, 10, 241, 198], ⟨areaIndex (3,5,6), true, (53253/250000)⟩⟩, ⟨.polynomial 84, [54, 13, 212, 26, 11, 3, 196], ⟨areaIndex (2,1,6), true, (148847/1000000)⟩⟩, ⟨.polynomial 85, [30, 26, 220, 235, 213, 8, 53], ⟨areaIndex (0,1,7), false, (1498/3125)⟩⟩, ⟨.polynomial 59, [23, 237, 221, 74, 56, 75, 190], ⟨areaIndex (0,3,9), true, (9369/50000)⟩⟩, ⟨.polynomial 15, [223, 238, 213, 0, 222, 58, 146], ⟨areaIndex (0,4,9), true, (42301/250000)⟩⟩, ⟨.polynomial 16, [35, 231, 238, 25, 28, 81, 203], ⟨areaIndex (3,6,7), true, (31581/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,6,7), true, (31581/200000)⟩, ⟨areaIndex (0,4,9), true, (42301/250000)⟩, ⟨areaIndex (0,3,9), true, (9369/50000)⟩, ⟨areaIndex (0,1,7), false, (1498/3125)⟩, ⟨areaIndex (2,1,6), true, (148847/1000000)⟩, ⟨areaIndex (3,5,6), true, (53253/250000)⟩, ⟨areaIndex (4,1,9), true, (109811/1000000)⟩, ⟨areaIndex (3,1,9), true, (118473/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [239, 14, 67, 82, 238, 232, 204], ⟨areaIndex (6,7,8), true, (5493/40000)⟩⟩, ⟨.polynomial 86, [226, 5, 216, 17, 225, 231, 149], ⟨areaIndex (2,4,6), true, (35803/200000)⟩⟩, ⟨.polynomial 87, [227, 40, 217, 48, 23, 234, 189], ⟨areaIndex (2,5,7), true, (40161/200000)⟩⟩, ⟨.polynomial 88, [34, 220, 1, 12, 21, 62, 190], ⟨areaIndex (0,2,6), true, (71493/500000)⟩⟩, ⟨.polynomial 62, [44, 13, 243, 25, 48, 221, 47], ⟨areaIndex (0,5,6), true, (134531/1000000)⟩⟩, ⟨.polynomial 63, [20, 222, 56, 64, 235, 229, 153], ⟨areaIndex (2,4,6), true, (37879/200000)⟩⟩, ⟨.polynomial 64, [236, 26, 46, 65, 3, 223, 154], ⟨areaIndex (2,6,7), true, (131227/1000000)⟩⟩, ⟨.polynomial 65, [215, 229, 13, 225, 220, 27, 156], ⟨areaIndex (3,7,9), true, (82751/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,7,9), true, (82751/500000)⟩, ⟨areaIndex (2,6,7), true, (131227/1000000)⟩, ⟨areaIndex (2,4,6), true, (37879/200000)⟩, ⟨areaIndex (0,5,6), true, (134531/1000000)⟩, ⟨areaIndex (0,2,6), true, (71493/500000)⟩, ⟨areaIndex (2,5,7), true, (40161/200000)⟩, ⟨areaIndex (2,4,6), true, (35803/200000)⟩, ⟨areaIndex (6,7,8), true, (5493/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 89, [262, 62, 235, 26, 248, 2, 42], ⟨areaIndex (0,2,9), true, (110169/1000000)⟩⟩, ⟨.polynomial 90, [33, 248, 10, 2, 0, 64, 213], ⟨areaIndex (6,7,9), true, (106087/1000000)⟩⟩, ⟨.polynomial 67, [264, 0, 237, 249, 250, 3, 43], ⟨areaIndex (0,2,9), true, (118663/1000000)⟩⟩, ⟨.polynomial 23, [235, 250, 19, 11, 20, 66, 212], ⟨areaIndex (1,6,7), true, (28133/250000)⟩⟩, ⟨.polynomial 91, [268, 25, 38, 79, 43, 228, 213], ⟨areaIndex (2,7,8), true, (49349/250000)⟩⟩, ⟨.polynomial 24, [9, 8, 243], ⟨areaIndex (0,2,5), true, (370517/1000000)⟩⟩, ⟨.polynomial 69, [10, 253, 7], ⟨areaIndex (0,2,7), true, (367213/1000000)⟩⟩, ⟨.polynomial 25, [216, 27, 237], ⟨areaIndex (0,3,7), false, (571281/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,3,7), false, (571281/1000000)⟩, ⟨areaIndex (0,2,7), true, (367213/1000000)⟩, ⟨areaIndex (0,2,5), true, (370517/1000000)⟩, ⟨areaIndex (2,7,8), true, (49349/250000)⟩, ⟨areaIndex (1,6,7), true, (28133/250000)⟩, ⟨areaIndex (0,2,9), true, (118663/1000000)⟩, ⟨areaIndex (6,7,9), true, (106087/1000000)⟩, ⟨areaIndex (0,2,9), true, (110169/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [52, 11, 21], ⟨areaIndex (0,3,5), true, (116609/250000)⟩⟩, ⟨.polynomial 26, [53, 256, 17], ⟨areaIndex (0,3,7), true, (184899/500000)⟩⟩, ⟨.polynomial 71, [36, 216, 256], ⟨areaIndex (4,6,8), false, (123499/250000)⟩⟩, ⟨.polynomial 27, [31, 217, 32], ⟨areaIndex (0,7,8), false, (481939/1000000)⟩⟩, ⟨.polynomial 72, [259, 258, 19], ⟨areaIndex (0,7,8), true, (12933/40000)⟩⟩, ⟨.polynomial 73, [15, 25, 71], ⟨areaIndex (2,4,1), true, (1722/3125)⟩⟩, ⟨.polynomial 74, [16, 248, 76], ⟨areaIndex (2,4,9), true, (440319/1000000)⟩⟩, ⟨.polynomial 92, [255, 10, 36], ⟨areaIndex (2,4,8), true, (386397/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,4,8), true, (386397/1000000)⟩, ⟨areaIndex (2,4,9), true, (440319/1000000)⟩, ⟨areaIndex (2,4,1), true, (1722/3125)⟩, ⟨areaIndex (0,7,8), true, (12933/40000)⟩, ⟨areaIndex (0,7,8), false, (481939/1000000)⟩, ⟨areaIndex (4,6,8), false, (123499/250000)⟩, ⟨areaIndex (0,3,7), true, (184899/500000)⟩, ⟨areaIndex (0,3,5), true, (116609/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [254, 28, 73], ⟨areaIndex (2,5,1), true, (205139/500000)⟩⟩, ⟨.polynomial 30, [247, 17, 35], ⟨areaIndex (3,4,9), true, (368963/1000000)⟩⟩, ⟨.polynomial 75, [31, 243, 75], ⟨areaIndex (3,5,1), true, (474443/1000000)⟩⟩, ⟨.polynomial 31, [244, 27, 15], ⟨areaIndex (3,1,7), true, (363437/1000000)⟩⟩, ⟨.polynomial 93, [83, 41, 27], ⟨areaIndex (4,6,8), true, (335989/1000000)⟩⟩, ⟨.polynomial 76, [14, 9], ⟨areaIndex (0,2,8), true, (194217/1000000)⟩⟩, ⟨.polynomial 77, [53, 233], ⟨areaIndex (0,5,9), true, (108973/1000000)⟩⟩, ⟨.polynomial 32, [57], ⟨areaIndex (2,3,1), true, (96193/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,1), true, (96193/250000)⟩, ⟨areaIndex (0,5,9), true, (108973/1000000)⟩, ⟨areaIndex (0,2,8), true, (194217/1000000)⟩, ⟨areaIndex (4,6,8), true, (335989/1000000)⟩, ⟨areaIndex (3,1,7), true, (363437/1000000)⟩, ⟨areaIndex (3,5,1), true, (474443/1000000)⟩, ⟨areaIndex (3,4,9), true, (368963/1000000)⟩, ⟨areaIndex (2,5,1), true, (205139/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [5], ⟨areaIndex (3,4,5), false, (525557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [237, 27, 51, 29, 2, 56, 246], ⟨areaIndex (5,6,9), true, (38887/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [237, 264, 29, 30, 284, 60, 259], ⟨areaIndex (3,4,6), true, (355557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [238, 265, 30, 31, 47, 267, 249], ⟨areaIndex (4,6,7), true, (52029/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [169, 29, 275, 32, 37, 13, 46], ⟨areaIndex (4,6,9), true, (179423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [238, 2, 55, 73, 277, 44, 43], ⟨areaIndex (1,6,9), true, (100419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [239, 260, 50, 20, 282, 259], ⟨areaIndex (4,7,8), true, (24073/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [23, 39, 278, 75, 286, 264, 253], ⟨areaIndex (4,5,6), true, (141983/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,5,6), true, (141983/1000000)⟩, ⟨areaIndex (4,7,8), true, (24073/250000)⟩, ⟨areaIndex (1,6,9), true, (100419/1000000)⟩, ⟨areaIndex (4,6,9), true, (179423/1000000)⟩, ⟨areaIndex (4,6,7), true, (52029/500000)⟩, ⟨areaIndex (3,4,6), true, (355557/1000000)⟩, ⟨areaIndex (5,6,9), true, (38887/250000)⟩, ⟨areaIndex (3,4,5), false, (525557/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [24, 40, 279, 76, 48, 264, 51], ⟨areaIndex (4,1,6), true, (219453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 41, 280, 77, 284, 14, 82], ⟨areaIndex (5,1,6), true, (44563/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [240, 13, 280, 60, 243, 263], ⟨areaIndex (3,4,6), false, (265069/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [241, 4, 22, 55, 241], ⟨areaIndex (0,7,8), false, (30103/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [242, 5, 23, 56, 300, 70, 278], ⟨areaIndex (2,3,7), true, (218283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 44, 283, 284, 57, 289], ⟨areaIndex (0,4,6), true, (83901/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,4, true⟩, [2, 45, 284, 285, 250, 278, 22], ⟨areaIndex (2,4,6), false, (13239/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [243, 269, 279, 2, 33, 30, 294], ⟨areaIndex (0,5,7), true, (116663/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,5,7), true, (116663/500000)⟩, ⟨areaIndex (2,4,6), false, (13239/40000)⟩, ⟨areaIndex (0,4,6), true, (83901/500000)⟩, ⟨areaIndex (2,3,7), true, (218283/1000000)⟩, ⟨areaIndex (0,7,8), false, (30103/62500)⟩, ⟨areaIndex (3,4,6), false, (265069/500000)⟩, ⟨areaIndex (5,1,6), true, (44563/250000)⟩, ⟨areaIndex (4,1,6), true, (219453/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [244, 270, 280, 3, 16, 235], ⟨areaIndex (3,1,7), false, (28763/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [245, 271, 281, 4, 26, 23], ⟨areaIndex (4,7,9), true, (114037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [246, 272, 282, 5, 25, 23, 265], ⟨areaIndex (5,1,7), true, (106683/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [247, 273, 283, 6, 281, 56, 11], ⟨areaIndex (5,6,7), true, (126111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [243, 15, 278, 46, 306, 60, 292], ⟨areaIndex (0,1,6), true, (9503/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [20, 267, 271, 275, 21, 31, 28], ⟨areaIndex (2,1,7), true, (418707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [241, 13, 271, 19, 304, 63], ⟨areaIndex (0,3,6), true, (121853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [242, 14, 272, 20, 23, 33], ⟨areaIndex (2,1,6), true, (30961/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,1,6), true, (30961/200000)⟩, ⟨areaIndex (0,3,6), true, (121853/1000000)⟩, ⟨areaIndex (2,1,7), true, (418707/1000000)⟩, ⟨areaIndex (0,1,6), true, (9503/100000)⟩, ⟨areaIndex (5,6,7), true, (126111/1000000)⟩, ⟨areaIndex (5,1,7), true, (106683/500000)⟩, ⟨areaIndex (4,7,9), true, (114037/1000000)⟩, ⟨areaIndex (3,1,7), false, (28763/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [243, 15, 273, 21, 243], ⟨areaIndex (4,1,6), false, (213969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [14, 21, 57, 279, 274, 0], ⟨areaIndex (1,6,7), false, (50123/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [15, 22, 58, 280, 65, 64, 20], ⟨areaIndex (1,7,9), true, (2669/25000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [40, 58, 20, 23, 13, 303], ⟨areaIndex (0,4,7), true, (11181/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,1, true⟩, [41, 59, 21, 24, 68, 7, 79], ⟨areaIndex (0,1,7), true, (105177/1000000)⟩⟩, ⟨.polynomial 37, [57, 15, 55], ⟨areaIndex (0,2,4), true, (500183/1000000)⟩⟩, ⟨.polynomial 39, [263, 2, 284], ⟨areaIndex (0,3,7), false, (283717/500000)⟩⟩, ⟨.polynomial 94, [8, 58, 68], ⟨areaIndex (0,3,5), true, (117349/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,5), true, (117349/250000)⟩, ⟨areaIndex (0,3,7), false, (283717/500000)⟩, ⟨areaIndex (0,2,4), true, (500183/1000000)⟩, ⟨areaIndex (0,1,7), true, (105177/1000000)⟩, ⟨areaIndex (0,4,7), true, (11181/62500)⟩, ⟨areaIndex (1,7,9), true, (2669/25000)⟩, ⟨areaIndex (1,6,7), false, (50123/200000)⟩, ⟨areaIndex (4,1,6), false, (213969/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 78, [9, 303, 64], ⟨areaIndex (0,3,7), true, (186379/500000)⟩⟩, ⟨.polynomial 40, [263, 19, 303], ⟨areaIndex (4,6,8), false, (492187/1000000)⟩⟩, ⟨.polynomial 0, [264, 6, 27], ⟨areaIndex (0,7,8), false, (477801/1000000)⟩⟩, ⟨.polynomial 1, [22, 299, 289], ⟨areaIndex (2,3,4), true, (404283/1000000)⟩⟩, ⟨.polynomial 41, [62, 12, 27], ⟨areaIndex (2,4,1), true, (563653/1000000)⟩⟩, ⟨.polynomial 79, [63, 295, 32], ⟨areaIndex (2,4,9), true, (230909/500000)⟩⟩, ⟨.polynomial 42, [300, 296, 36], ⟨areaIndex (2,5,9), true, (85387/250000)⟩⟩, ⟨.polynomial 80, [293, 63, 21], ⟨areaIndex (3,4,9), true, (372539/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,9), true, (372539/1000000)⟩, ⟨areaIndex (2,5,9), true, (85387/250000)⟩, ⟨areaIndex (2,4,9), true, (230909/500000)⟩, ⟨areaIndex (2,4,1), true, (563653/1000000)⟩, ⟨areaIndex (2,3,4), true, (404283/1000000)⟩, ⟨areaIndex (0,7,8), false, (477801/1000000)⟩, ⟨areaIndex (4,6,8), false, (492187/1000000)⟩, ⟨areaIndex (0,3,7), true, (186379/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 81, [77, 289, 30], ⟨areaIndex (3,5,1), true, (60533/125000)⟩⟩, ⟨.polynomial 95, [37, 34, 72], ⟨areaIndex (4,6,8), true, (13507/40000)⟩⟩, ⟨.polynomial 82, [328, 318, 44, 82, 278], ⟨areaIndex (0,1,8), true, (125103/1000000)⟩⟩, ⟨.polynomial 3, [15, 313, 319, 314, 8], ⟨areaIndex (0,4,6), true, (169901/1000000)⟩⟩, ⟨.polynomial 44, [8, 3, 44, 301, 263], ⟨areaIndex (2,3,5), true, (69169/200000)⟩⟩, ⟨.polynomial 45, [9, 294, 45, 42, 264], ⟨areaIndex (2,3,6), true, (99491/500000)⟩⟩, ⟨.polynomial 96, [46, 299, 312, 302, 274], ⟨areaIndex (3,1,8), true, (152011/1000000)⟩⟩, ⟨.polynomial 46, [17, 304, 326, 11, 280], ⟨areaIndex (2,4,5), true, (48731/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,5), true, (48731/200000)⟩, ⟨areaIndex (3,1,8), true, (152011/1000000)⟩, ⟨areaIndex (2,3,6), true, (99491/500000)⟩, ⟨areaIndex (2,3,5), true, (69169/200000)⟩, ⟨areaIndex (0,4,6), true, (169901/1000000)⟩, ⟨areaIndex (0,1,8), true, (125103/1000000)⟩, ⟨areaIndex (4,6,8), true, (13507/40000)⟩, ⟨areaIndex (3,5,1), true, (60533/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 47, [18, 301, 324, 12, 281], ⟨areaIndex (2,4,8), true, (389703/1000000)⟩⟩, ⟨.polynomial 48, [21, 302, 325, 303, 282], ⟨areaIndex (4,7,8), true, (96719/1000000)⟩⟩, ⟨.polynomial 49, [6, 0, 326, 46, 16], ⟨areaIndex (0,4,7), true, (11257/62500)⟩⟩, ⟨.polynomial 9, [14, 305, 315, 307, 279], ⟨areaIndex (4,1,7), true, (177217/1000000)⟩⟩, ⟨.polynomial 83, [316, 12, 14, 306, 280], ⟨areaIndex (4,7,9), true, (11757/100000)⟩⟩, ⟨.polynomial 51, [339, 309, 93, 53, 278], ⟨areaIndex (0,3,1), true, (24573/200000)⟩⟩, ⟨.polynomial 97, [340, 27, 326, 32, 89], ⟨areaIndex (2,1,9), true, (20389/200000)⟩⟩, ⟨.polynomial 10, [1, 93, 327, 311, 271], ⟨areaIndex (0,4,1), true, (28273/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,1), true, (28273/250000)⟩, ⟨areaIndex (2,1,9), true, (20389/200000)⟩, ⟨areaIndex (0,3,1), true, (24573/200000)⟩, ⟨areaIndex (4,7,9), true, (11757/100000)⟩, ⟨areaIndex (4,1,7), true, (177217/1000000)⟩, ⟨areaIndex (0,4,7), true, (11257/62500)⟩, ⟨areaIndex (4,7,8), true, (96719/1000000)⟩, ⟨areaIndex (2,4,8), true, (389703/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [56, 94, 1, 312, 281], ⟨areaIndex (3,1,9), true, (5157/40000)⟩⟩, ⟨.polynomial 54, [313, 297, 0, 304, 237], ⟨areaIndex (4,1,9), true, (111601/1000000)⟩⟩, ⟨.polynomial 56, [13, 14, 320, 340, 12, 337, 294], ⟨areaIndex (3,5,6), true, (225031/1000000)⟩⟩, ⟨.polynomial 58, [59, 330, 308, 76, 13, 30, 28], ⟨areaIndex (2,1,6), true, (160129/1000000)⟩⟩, ⟨.polynomial 85, [35, 29, 316, 331, 309, 9, 57], ⟨areaIndex (0,1,7), false, (454313/1000000)⟩⟩, ⟨.polynomial 59, [25, 333, 317, 82, 61, 94, 286], ⟨areaIndex (0,3,9), true, (211131/1000000)⟩⟩, ⟨.polynomial 15, [319, 334, 309, 0, 318, 63, 242], ⟨areaIndex (0,4,9), true, (88523/500000)⟩⟩, ⟨.polynomial 98, [9, 89, 312, 33, 42, 27, 288], ⟨areaIndex (0,3,6), true, (123453/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,6), true, (123453/1000000)⟩, ⟨areaIndex (0,4,9), true, (88523/500000)⟩, ⟨areaIndex (0,3,9), true, (211131/1000000)⟩, ⟨areaIndex (0,1,7), false, (454313/1000000)⟩, ⟨areaIndex (2,1,6), true, (160129/1000000)⟩, ⟨areaIndex (3,5,6), true, (225031/1000000)⟩, ⟨areaIndex (4,1,9), true, (111601/1000000)⟩, ⟨areaIndex (3,1,9), true, (5157/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 16, [0, 328, 335, 28, 31, 90, 300], ⟨areaIndex (3,6,7), true, (86723/500000)⟩⟩, ⟨.polynomial 99, [44, 329, 336, 28, 36, 91, 301], ⟨areaIndex (1,6,7), true, (7353/62500)⟩⟩, ⟨.polynomial 60, [337, 17, 77, 92, 336, 330, 302], ⟨areaIndex (6,7,8), true, (153807/1000000)⟩⟩, ⟨.polynomial 100, [324, 325, 312, 21, 27, 329, 52], ⟨areaIndex (3,5,9), true, (119493/500000)⟩⟩, ⟨.polynomial 61, [325, 85, 347, 55, 36, 332, 301], ⟨areaIndex (2,5,7), true, (10793/50000)⟩⟩, ⟨.polynomial 88, [39, 318, 95, 15, 25, 69, 288], ⟨areaIndex (0,2,6), true, (30841/200000)⟩⟩, ⟨.polynomial 62, [50, 16, 341, 29, 54, 319, 53], ⟨areaIndex (0,5,6), true, (4467/31250)⟩⟩, ⟨.polynomial 63, [23, 320, 63, 71, 333, 327, 251], ⟨areaIndex (2,4,6), true, (196717/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,4,6), true, (196717/1000000)⟩, ⟨areaIndex (0,5,6), true, (4467/31250)⟩, ⟨areaIndex (0,2,6), true, (30841/200000)⟩, ⟨areaIndex (2,5,7), true, (10793/50000)⟩, ⟨areaIndex (3,5,9), true, (119493/500000)⟩, ⟨areaIndex (6,7,8), true, (153807/1000000)⟩, ⟨areaIndex (1,6,7), true, (7353/62500)⟩, ⟨areaIndex (3,6,7), true, (86723/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 101, [0, 25, 30, 72, 23, 321, 291], ⟨areaIndex (2,6,8), true, (223701/1000000)⟩⟩, ⟨.polynomial 64, [335, 77, 53, 73, 4, 322, 253], ⟨areaIndex (2,6,7), true, (142023/1000000)⟩⟩, ⟨.polynomial 65, [314, 328, 16, 324, 319, 78, 255], ⟨areaIndex (3,7,9), true, (172639/1000000)⟩⟩, ⟨.polynomial 89, [361, 70, 20, 31, 347, 3, 50], ⟨areaIndex (0,2,9), true, (122217/1000000)⟩⟩, ⟨.polynomial 90, [38, 347, 13, 2, 0, 72, 312], ⟨areaIndex (6,7,9), true, (117117/1000000)⟩⟩, ⟨.polynomial 67, [363, 0, 22, 348, 349, 3, 51], ⟨areaIndex (0,2,9), true, (133993/1000000)⟩⟩, ⟨.polynomial 91, [366, 28, 42, 89, 48, 326, 311], ⟨areaIndex (2,7,8), true, (71/320)⟩⟩, ⟨.polynomial 24, [9, 8, 341], ⟨areaIndex (0,2,5), true, (390149/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,2,5), true, (390149/1000000)⟩, ⟨areaIndex (2,7,8), true, (71/320)⟩, ⟨areaIndex (0,2,9), true, (133993/1000000)⟩, ⟨areaIndex (6,7,9), true, (117117/1000000)⟩, ⟨areaIndex (0,2,9), true, (122217/1000000)⟩, ⟨areaIndex (3,7,9), true, (172639/1000000)⟩, ⟨areaIndex (2,6,7), true, (142023/1000000)⟩, ⟨areaIndex (2,6,8), true, (223701/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [10, 351, 6], ⟨areaIndex (0,2,7), true, (97307/250000)⟩⟩, ⟨.polynomial 25, [314, 30, 335], ⟨areaIndex (0,3,7), false, (283109/500000)⟩⟩, ⟨.polynomial 70, [18, 11, 23], ⟨areaIndex (0,3,5), true, (122857/250000)⟩⟩, ⟨.polynomial 26, [19, 354, 18], ⟨areaIndex (0,3,7), true, (389899/1000000)⟩⟩, ⟨.polynomial 71, [40, 314, 354], ⟨areaIndex (4,6,8), false, (61261/125000)⟩⟩, ⟨.polynomial 27, [34, 315, 35], ⟨areaIndex (0,7,8), false, (238079/500000)⟩⟩, ⟨.polynomial 72, [357, 356, 19], ⟨areaIndex (0,7,8), true, (339807/1000000)⟩⟩, ⟨.polynomial 73, [15, 27, 78], ⟨areaIndex (2,4,1), true, (576299/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,1), true, (576299/1000000)⟩, ⟨areaIndex (0,7,8), true, (339807/1000000)⟩, ⟨areaIndex (0,7,8), false, (238079/500000)⟩, ⟨areaIndex (4,6,8), false, (61261/125000)⟩, ⟨areaIndex (0,3,7), true, (389899/1000000)⟩, ⟨areaIndex (0,3,5), true, (122857/250000)⟩, ⟨areaIndex (0,3,7), false, (283109/500000)⟩, ⟨areaIndex (0,2,7), true, (97307/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [16, 346, 83], ⟨areaIndex (2,4,9), true, (23457/50000)⟩⟩, ⟨.polynomial 92, [353, 10, 39], ⟨areaIndex (2,4,8), true, (205797/500000)⟩⟩, ⟨.polynomial 29, [352, 30, 80], ⟨areaIndex (2,5,1), true, (431381/1000000)⟩⟩, ⟨.polynomial 102, [345, 26, 87], ⟨areaIndex (3,4,6), true, (46313/125000)⟩⟩, ⟨.polynomial 30, [346, 17, 39], ⟨areaIndex (3,4,9), true, (383209/1000000)⟩⟩, ⟨.polynomial 75, [34, 342, 83], ⟨areaIndex (3,5,1), true, (496283/1000000)⟩⟩, ⟨.polynomial 31, [343, 29, 28], ⟨areaIndex (3,1,7), true, (192047/500000)⟩⟩, ⟨.polynomial 93, [91, 45, 28], ⟨areaIndex (4,6,8), true, (44323/125000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,6,8), true, (44323/125000)⟩, ⟨areaIndex (3,1,7), true, (192047/500000)⟩, ⟨areaIndex (3,5,1), true, (496283/1000000)⟩, ⟨areaIndex (3,4,9), true, (383209/1000000)⟩, ⟨areaIndex (3,4,6), true, (46313/125000)⟩, ⟨areaIndex (2,5,1), true, (431381/1000000)⟩, ⟨areaIndex (2,4,8), true, (205797/500000)⟩, ⟨areaIndex (2,4,9), true, (23457/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 76, [15, 10], ⟨areaIndex (0,2,8), true, (10403/50000)⟩⟩, ⟨.polynomial 77, [58, 332], ⟨areaIndex (0,5,9), true, (55589/500000)⟩⟩, ⟨.polynomial 32, [62], ⟨areaIndex (2,3,1), true, (404283/1000000)⟩⟩, ⟨.polynomial 34, [5], ⟨areaIndex (3,4,5), false, (503717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [336, 28, 56, 30, 2, 61, 345], ⟨areaIndex (5,6,9), true, (159383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [336, 363, 30, 31, 50, 365, 347], ⟨areaIndex (4,6,7), true, (104741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [267, 28, 373, 32, 39, 13, 49], ⟨areaIndex (4,6,9), true, (95743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [336, 11, 59, 39, 375, 46, 45], ⟨areaIndex (1,6,9), true, (3219/31250)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,6,9), true, (3219/31250)⟩, ⟨areaIndex (4,6,9), true, (95743/500000)⟩, ⟨areaIndex (4,6,7), true, (104741/1000000)⟩, ⟨areaIndex (5,6,9), true, (159383/1000000)⟩, ⟨areaIndex (3,4,5), false, (503717/1000000)⟩, ⟨areaIndex (2,3,1), true, (404283/1000000)⟩, ⟨areaIndex (0,5,9), true, (55589/500000)⟩, ⟨areaIndex (0,2,8), true, (10403/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [337, 358, 53, 20, 380, 357], ⟨areaIndex (4,7,8), true, (96853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [23, 40, 376, 41, 384, 362, 351], ⟨areaIndex (4,5,6), true, (144279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [24, 41, 377, 42, 50, 362, 54], ⟨areaIndex (4,1,6), true, (111243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 42, 378, 43, 382, 13, 88], ⟨areaIndex (5,1,6), true, (185481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [338, 12, 378, 64, 341, 361], ⟨areaIndex (3,4,6), false, (525299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [339, 4, 22, 58, 339], ⟨areaIndex (0,7,8), false, (59503/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [340, 5, 23, 59, 398, 74, 376], ⟨areaIndex (2,3,7), true, (9339/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 44, 381, 382, 60, 387], ⟨areaIndex (0,4,6), true, (170773/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,4,6), true, (170773/1000000)⟩, ⟨areaIndex (2,3,7), true, (9339/40000)⟩, ⟨areaIndex (0,7,8), false, (59503/125000)⟩, ⟨areaIndex (3,4,6), false, (525299/1000000)⟩, ⟨areaIndex (5,1,6), true, (185481/1000000)⟩, ⟨areaIndex (4,1,6), true, (111243/500000)⟩, ⟨areaIndex (4,5,6), true, (144279/1000000)⟩, ⟨areaIndex (4,7,8), true, (96853/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,4, true⟩, [2, 45, 382, 383, 348, 376, 22], ⟨areaIndex (2,4,6), false, (321811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [341, 367, 377, 2, 33, 30, 392], ⟨areaIndex (0,5,7), true, (119807/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [342, 368, 378, 3, 15, 333], ⟨areaIndex (3,1,7), false, (572511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [343, 369, 379, 4, 26, 22], ⟨areaIndex (4,7,9), true, (24021/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [344, 370, 380, 5, 25, 22, 363], ⟨areaIndex (5,1,7), true, (219417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [345, 371, 381, 6, 379, 58, 11], ⟨areaIndex (5,6,7), true, (8109/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [346, 372, 382, 7, 79, 50, 363], ⟨areaIndex (5,7,9), true, (74297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [342, 16, 377, 47, 405, 63, 391], ⟨areaIndex (0,1,6), true, (95131/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,1,6), true, (95131/1000000)⟩, ⟨areaIndex (5,7,9), true, (74297/500000)⟩, ⟨areaIndex (5,6,7), true, (8109/62500)⟩, ⟨areaIndex (5,1,7), true, (219417/1000000)⟩, ⟨areaIndex (4,7,9), true, (24021/200000)⟩, ⟨areaIndex (3,1,7), false, (572511/1000000)⟩, ⟨areaIndex (0,5,7), true, (119807/500000)⟩, ⟨areaIndex (2,4,6), false, (321811/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [20, 366, 370, 374, 21, 32, 29], ⟨areaIndex (2,1,7), true, (110261/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [340, 14, 370, 29, 403, 67], ⟨areaIndex (0,3,6), true, (31393/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [341, 15, 371, 30, 23, 34], ⟨areaIndex (2,1,6), true, (163769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [342, 16, 372, 31, 342], ⟨areaIndex (4,1,6), false, (412991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [15, 22, 59, 378, 373, 0], ⟨areaIndex (1,6,7), false, (29873/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [16, 23, 60, 379, 68, 67, 21], ⟨areaIndex (1,7,9), true, (27753/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [41, 59, 21, 24, 14, 402], ⟨areaIndex (0,4,7), true, (182069/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,1, true⟩, [42, 60, 22, 25, 71, 7, 84], ⟨areaIndex (0,1,7), true, (107173/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,1,7), true, (107173/1000000)⟩, ⟨areaIndex (0,4,7), true, (182069/1000000)⟩, ⟨areaIndex (1,7,9), true, (27753/250000)⟩, ⟨areaIndex (1,6,7), false, (29873/125000)⟩, ⟨areaIndex (4,1,6), false, (412991/1000000)⟩, ⟨areaIndex (2,1,6), true, (163769/1000000)⟩, ⟨areaIndex (0,3,6), true, (31393/250000)⟩, ⟨areaIndex (2,1,7), true, (110261/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [58, 16, 56], ⟨areaIndex (0,2,4), true, (104339/200000)⟩⟩, ⟨.polynomial 39, [362, 2, 383], ⟨areaIndex (0,3,7), false, (564261/1000000)⟩⟩, ⟨.polynomial 94, [8, 59, 71], ⟨areaIndex (0,3,5), true, (493547/1000000)⟩⟩, ⟨.polynomial 78, [9, 402, 66], ⟨areaIndex (0,3,7), true, (196009/500000)⟩⟩, ⟨.polynomial 40, [362, 20, 402], ⟨areaIndex (4,6,8), false, (7644/15625)⟩⟩, ⟨.polynomial 0, [363, 6, 28], ⟨areaIndex (0,7,8), false, (474067/1000000)⟩⟩, ⟨.polynomial 1, [23, 398, 388], ⟨areaIndex (2,3,4), true, (16779/40000)⟩⟩, ⟨.polynomial 41, [63, 12, 28], ⟨areaIndex (2,4,1), true, (145743/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,4,1), true, (145743/250000)⟩, ⟨areaIndex (2,3,4), true, (16779/40000)⟩, ⟨areaIndex (0,7,8), false, (474067/1000000)⟩, ⟨areaIndex (4,6,8), false, (7644/15625)⟩, ⟨areaIndex (0,3,7), true, (196009/500000)⟩, ⟨areaIndex (0,3,5), true, (493547/1000000)⟩, ⟨areaIndex (0,3,7), false, (564261/1000000)⟩, ⟨areaIndex (0,2,4), true, (104339/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 103, [400, 57, 31], ⟨areaIndex (2,4,8), true, (25733/62500)⟩⟩, ⟨.polynomial 79, [65, 395, 34], ⟨areaIndex (2,4,9), true, (481203/1000000)⟩⟩, ⟨.polynomial 42, [400, 396, 37], ⟨areaIndex (2,5,9), true, (345383/1000000)⟩⟩, ⟨.polynomial 104, [393, 74, 37], ⟨areaIndex (3,4,6), true, (371187/1000000)⟩⟩, ⟨.polynomial 80, [394, 65, 24], ⟨areaIndex (3,4,9), true, (24109/62500)⟩⟩, ⟨.polynomial 81, [82, 390, 33], ⟨areaIndex (3,5,1), true, (62939/125000)⟩⟩, ⟨.polynomial 95, [40, 37, 75], ⟨areaIndex (4,6,8), true, (355401/1000000)⟩⟩, ⟨.polynomial 82, [429, 419, 46, 87, 379], ⟨areaIndex (0,1,8), true, (3191/25000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,1,8), true, (3191/25000)⟩, ⟨areaIndex (4,6,8), true, (355401/1000000)⟩, ⟨areaIndex (3,5,1), true, (62939/125000)⟩, ⟨areaIndex (3,4,9), true, (24109/62500)⟩, ⟨areaIndex (3,4,6), true, (371187/1000000)⟩, ⟨areaIndex (2,5,9), true, (345383/1000000)⟩, ⟨areaIndex (2,4,9), true, (481203/1000000)⟩, ⟨areaIndex (2,4,8), true, (25733/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 3, [17, 414, 420, 415, 10], ⟨areaIndex (0,4,6), true, (85931/500000)⟩⟩, ⟨.polynomial 44, [10, 3, 46, 402, 364], ⟨areaIndex (2,3,5), true, (18483/50000)⟩⟩, ⟨.polynomial 45, [11, 395, 47, 6, 365], ⟨areaIndex (2,3,6), true, (107859/500000)⟩⟩, ⟨.polynomial 96, [48, 400, 413, 403, 375], ⟨areaIndex (3,1,8), true, (3869/25000)⟩⟩, ⟨.polynomial 105, [6, 396, 398, 0, 33], ⟨areaIndex (3,5,8), true, (106931/1000000)⟩⟩, ⟨.polynomial 46, [20, 406, 428, 14, 382], ⟨areaIndex (2,4,5), true, (126857/500000)⟩⟩, ⟨.polynomial 48, [23, 403, 426, 404, 383], ⟨areaIndex (4,7,8), true, (9707/100000)⟩⟩, ⟨.polynomial 49, [6, 0, 427, 49, 18], ⟨areaIndex (0,4,7), true, (36537/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,4,7), true, (36537/200000)⟩, ⟨areaIndex (4,7,8), true, (9707/100000)⟩, ⟨areaIndex (2,4,5), true, (126857/500000)⟩, ⟨areaIndex (3,5,8), true, (106931/1000000)⟩, ⟨areaIndex (3,1,8), true, (3869/25000)⟩, ⟨areaIndex (2,3,6), true, (107859/500000)⟩, ⟨areaIndex (2,3,5), true, (18483/50000)⟩, ⟨areaIndex (0,4,6), true, (85931/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 9, [16, 406, 416, 408, 380], ⟨areaIndex (4,1,7), true, (179939/1000000)⟩⟩, ⟨.polynomial 83, [417, 12, 15, 407, 381], ⟨areaIndex (4,7,9), true, (61081/500000)⟩⟩, ⟨.polynomial 51, [440, 410, 98, 55, 379], ⟨areaIndex (0,3,1), true, (629/5000)⟩⟩, ⟨.polynomial 97, [441, 29, 427, 34, 94], ⟨areaIndex (2,1,9), true, (7063/62500)⟩⟩, ⟨.polynomial 10, [1, 98, 428, 412, 372], ⟨areaIndex (0,4,1), true, (56943/500000)⟩⟩, ⟨.polynomial 53, [58, 99, 1, 413, 382], ⟨areaIndex (3,1,9), true, (70477/500000)⟩⟩, ⟨.polynomial 54, [414, 398, 0, 405, 338], ⟨areaIndex (4,1,9), true, (56831/500000)⟩⟩, ⟨.polynomial 56, [13, 14, 421, 441, 12, 438, 395], ⟨areaIndex (3,5,6), true, (235843/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,6), true, (235843/1000000)⟩, ⟨areaIndex (4,1,9), true, (56831/500000)⟩, ⟨areaIndex (3,1,9), true, (70477/500000)⟩, ⟨areaIndex (0,4,1), true, (56943/500000)⟩, ⟨areaIndex (2,1,9), true, (7063/62500)⟩, ⟨areaIndex (0,3,1), true, (629/5000)⟩, ⟨areaIndex (4,7,9), true, (61081/500000)⟩, ⟨areaIndex (4,1,7), true, (179939/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 106, [14, 436, 11, 31, 426, 439, 393], ⟨areaIndex (2,5,8), true, (2437/6250)⟩⟩, ⟨.polynomial 107, [423, 437, 88, 440, 0, 16, 397], ⟨areaIndex (5,6,8), true, (60687/250000)⟩⟩, ⟨.polynomial 58, [63, 433, 411, 81, 15, 34, 32], ⟨areaIndex (2,1,6), true, (42939/250000)⟩⟩, ⟨.polynomial 85, [39, 33, 419, 434, 412, 11, 23], ⟨areaIndex (0,1,7), false, (408159/1000000)⟩⟩, ⟨.polynomial 59, [29, 436, 420, 86, 65, 101, 389], ⟨areaIndex (0,3,9), true, (46453/200000)⟩⟩, ⟨.polynomial 15, [422, 437, 412, 0, 421, 67, 345], ⟨areaIndex (0,4,9), true, (45697/250000)⟩⟩, ⟨.polynomial 98, [11, 94, 415, 37, 46, 31, 391], ⟨areaIndex (0,3,6), true, (32279/250000)⟩⟩, ⟨.polynomial 16, [0, 431, 438, 32, 35, 95, 403], ⟨areaIndex (3,6,7), true, (185703/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,6,7), true, (185703/1000000)⟩, ⟨areaIndex (0,3,6), true, (32279/250000)⟩, ⟨areaIndex (0,4,9), true, (45697/250000)⟩, ⟨areaIndex (0,3,9), true, (46453/200000)⟩, ⟨areaIndex (0,1,7), false, (408159/1000000)⟩, ⟨areaIndex (2,1,6), true, (42939/250000)⟩, ⟨areaIndex (5,6,8), true, (60687/250000)⟩, ⟨areaIndex (2,5,8), true, (2437/6250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 99, [48, 432, 439, 32, 40, 96, 404], ⟨areaIndex (1,6,7), true, (121951/1000000)⟩⟩, ⟨.polynomial 60, [440, 32, 82, 97, 439, 433, 405], ⟨areaIndex (6,7,8), true, (82453/500000)⟩⟩, ⟨.polynomial 100, [427, 428, 415, 23, 29, 432, 57], ⟨areaIndex (3,5,9), true, (63611/250000)⟩⟩, ⟨.polynomial 61, [428, 90, 450, 60, 40, 435, 404], ⟨areaIndex (2,5,7), true, (114381/500000)⟩⟩, ⟨.polynomial 88, [43, 421, 100, 17, 27, 73, 391], ⟨areaIndex (0,2,6), true, (162859/1000000)⟩⟩, ⟨.polynomial 62, [55, 18, 444, 31, 59, 422, 58], ⟨areaIndex (0,5,6), true, (18653/125000)⟩⟩, ⟨.polynomial 63, [24, 423, 68, 75, 436, 430, 354], ⟨areaIndex (2,4,6), true, (25393/125000)⟩⟩, ⟨.polynomial 101, [0, 27, 32, 76, 38, 424, 394], ⟨areaIndex (2,6,8), true, (243483/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,6,8), true, (243483/1000000)⟩, ⟨areaIndex (2,4,6), true, (25393/125000)⟩, ⟨areaIndex (0,5,6), true, (18653/125000)⟩, ⟨areaIndex (0,2,6), true, (162859/1000000)⟩, ⟨areaIndex (2,5,7), true, (114381/500000)⟩, ⟨areaIndex (3,5,9), true, (63611/250000)⟩, ⟨areaIndex (6,7,8), true, (82453/500000)⟩, ⟨areaIndex (1,6,7), true, (121951/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [438, 81, 58, 77, 4, 425, 356], ⟨areaIndex (2,6,7), true, (151801/1000000)⟩⟩, ⟨.polynomial 65, [417, 431, 18, 427, 422, 82, 358], ⟨areaIndex (3,7,9), true, (179543/1000000)⟩⟩, ⟨.polynomial 89, [464, 75, 22, 33, 450, 3, 54], ⟨areaIndex (0,2,9), true, (33973/250000)⟩⟩, ⟨.polynomial 90, [41, 450, 13, 2, 0, 77, 415], ⟨areaIndex (6,7,9), true, (125699/1000000)⟩⟩, ⟨.polynomial 67, [466, 0, 24, 451, 452, 3, 55], ⟨areaIndex (0,2,9), true, (30393/200000)⟩⟩, ⟨.polynomial 91, [469, 30, 46, 94, 52, 429, 414], ⟨areaIndex (2,7,8), true, (238387/1000000)⟩⟩, ⟨.polynomial 108, [53, 415, 47], ⟨areaIndex (0,2,3), true, (1273/12500)⟩⟩, ⟨.polynomial 24, [10, 9, 445], ⟨areaIndex (0,2,5), true, (405083/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,2,5), true, (405083/1000000)⟩, ⟨areaIndex (0,2,3), true, (1273/12500)⟩, ⟨areaIndex (2,7,8), true, (238387/1000000)⟩, ⟨areaIndex (0,2,9), true, (30393/200000)⟩, ⟨areaIndex (6,7,9), true, (125699/1000000)⟩, ⟨areaIndex (0,2,9), true, (33973/250000)⟩, ⟨areaIndex (3,7,9), true, (179543/1000000)⟩, ⟨areaIndex (2,6,7), true, (151801/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [11, 455, 7], ⟨areaIndex (0,2,7), true, (20383/50000)⟩⟩, ⟨.polynomial 25, [418, 33, 439], ⟨areaIndex (0,3,7), false, (112729/200000)⟩⟩, ⟨.polynomial 70, [19, 12, 26], ⟨areaIndex (0,3,5), true, (514183/1000000)⟩⟩, ⟨.polynomial 26, [20, 458, 19], ⟨areaIndex (0,3,7), true, (407819/1000000)⟩⟩, ⟨.polynomial 71, [43, 418, 458], ⟨areaIndex (4,6,8), false, (488127/1000000)⟩⟩, ⟨.polynomial 72, [460, 459, 19], ⟨areaIndex (0,7,8), true, (175453/500000)⟩⟩, ⟨.polynomial 73, [15, 27, 83], ⟨areaIndex (2,4,1), true, (298693/500000)⟩⟩, ⟨.polynomial 74, [16, 449, 88], ⟨areaIndex (2,4,9), true, (48763/100000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,4,9), true, (48763/100000)⟩, ⟨areaIndex (2,4,1), true, (298693/500000)⟩, ⟨areaIndex (0,7,8), true, (175453/500000)⟩, ⟨areaIndex (4,6,8), false, (488127/1000000)⟩, ⟨areaIndex (0,3,7), true, (407819/1000000)⟩, ⟨areaIndex (0,3,5), true, (514183/1000000)⟩, ⟨areaIndex (0,3,7), false, (112729/200000)⟩, ⟨areaIndex (0,2,7), true, (20383/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 74, [17, 415, 450], ⟨areaIndex (4,6,9), false, (580351/1000000)⟩⟩, ⟨.polynomial 29, [455, 30, 85], ⟨areaIndex (2,5,1), true, (450237/1000000)⟩⟩, ⟨.polynomial 102, [448, 26, 92], ⟨areaIndex (3,4,6), true, (95861/250000)⟩⟩, ⟨.polynomial 30, [449, 17, 41], ⟨areaIndex (3,4,9), true, (78941/200000)⟩⟩, ⟨.polynomial 75, [36, 445, 88], ⟨areaIndex (3,5,1), true, (128581/250000)⟩⟩, ⟨.polynomial 31, [446, 29, 28], ⟨areaIndex (3,1,7), true, (200327/500000)⟩⟩, ⟨.polynomial 93, [96, 47, 28], ⟨areaIndex (4,6,8), true, (366717/1000000)⟩⟩, ⟨.polynomial 77, [60, 434], ⟨areaIndex (0,5,9), true, (56213/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,5,9), true, (56213/500000)⟩, ⟨areaIndex (4,6,8), true, (366717/1000000)⟩, ⟨areaIndex (3,1,7), true, (200327/500000)⟩, ⟨areaIndex (3,5,1), true, (128581/250000)⟩, ⟨areaIndex (3,4,9), true, (78941/200000)⟩, ⟨areaIndex (3,4,6), true, (95861/250000)⟩, ⟨areaIndex (2,5,1), true, (450237/1000000)⟩, ⟨areaIndex (4,6,9), false, (580351/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 32, [65], ⟨areaIndex (2,3,1), true, (16779/40000)⟩⟩, ⟨.polynomial 34, [4], ⟨areaIndex (3,4,5), false, (121419/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [438, 27, 57, 29, 488, 427], ⟨areaIndex (2,1,6), false, (372751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [438, 465, 29, 30, 51, 467, 449], ⟨areaIndex (4,6,7), true, (105087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [369, 27, 475, 31, 38, 12, 50], ⟨areaIndex (4,6,9), true, (99879/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [370, 28, 476, 32, 5, 66, 86], ⟨areaIndex (5,6,9), true, (161931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [439, 460, 54, 18, 482, 459], ⟨areaIndex (4,7,8), true, (97139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [21, 39, 478, 40, 486, 464, 453], ⟨areaIndex (4,5,6), true, (2281/15625)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,5,6), true, (2281/15625)⟩, ⟨areaIndex (4,7,8), true, (97139/1000000)⟩, ⟨areaIndex (5,6,9), true, (161931/1000000)⟩, ⟨areaIndex (4,6,9), true, (99879/500000)⟩, ⟨areaIndex (4,6,7), true, (105087/1000000)⟩, ⟨areaIndex (2,1,6), false, (372751/1000000)⟩, ⟨areaIndex (3,4,5), false, (121419/250000)⟩, ⟨areaIndex (2,3,1), true, (16779/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [22, 40, 479, 41, 51, 464, 55], ⟨areaIndex (4,1,6), true, (112367/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [23, 41, 480, 42, 484, 12, 92], ⟨areaIndex (5,1,6), true, (47869/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [440, 11, 480, 65, 443, 463], ⟨areaIndex (3,4,6), false, (522871/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [441, 4, 21, 59, 441], ⟨areaIndex (0,4,7), false, (19059/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [442, 5, 22, 60, 442], ⟨areaIndex (0,7,8), false, (94633/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [443, 6, 23, 61, 30, 78, 479], ⟨areaIndex (2,3,7), true, (246283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 44, 484, 485, 62, 490], ⟨areaIndex (0,4,6), true, (172311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [443, 469, 479, 1, 31, 28, 494], ⟨areaIndex (0,5,7), true, (61231/250000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,5,7), true, (61231/250000)⟩, ⟨areaIndex (0,4,6), true, (172311/1000000)⟩, ⟨areaIndex (2,3,7), true, (246283/1000000)⟩, ⟨areaIndex (0,7,8), false, (94633/200000)⟩, ⟨areaIndex (0,4,7), false, (19059/62500)⟩, ⟨areaIndex (3,4,6), false, (522871/1000000)⟩, ⟨areaIndex (5,1,6), true, (47869/250000)⟩, ⟨areaIndex (4,1,6), true, (112367/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [444, 470, 480, 2, 15, 435], ⟨areaIndex (3,1,7), false, (57037/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [445, 471, 481, 3, 25, 21], ⟨areaIndex (4,7,9), true, (12433/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [446, 472, 482, 4, 24, 21, 465], ⟨areaIndex (5,1,7), true, (28077/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [447, 473, 483, 5, 80, 48, 464], ⟨areaIndex (5,7,9), true, (9457/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [448, 474, 484, 6, 64, 62, 61], ⟨areaIndex (1,7,9), true, (117189/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [445, 14, 39, 485, 483, 13, 59], ⟨areaIndex (5,6,7), true, (66619/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [445, 17, 480, 47, 508, 65, 494], ⟨areaIndex (0,1,6), true, (5951/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [21, 469, 473, 477, 22, 32, 29], ⟨areaIndex (2,1,7), true, (57429/125000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,1,7), true, (57429/125000)⟩, ⟨areaIndex (0,1,6), true, (5951/62500)⟩, ⟨areaIndex (5,6,7), true, (66619/500000)⟩, ⟨areaIndex (1,7,9), true, (117189/1000000)⟩, ⟨areaIndex (5,7,9), true, (9457/62500)⟩, ⟨areaIndex (5,1,7), true, (28077/125000)⟩, ⟨areaIndex (4,7,9), true, (12433/100000)⟩, ⟨areaIndex (3,1,7), false, (57037/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [443, 15, 473, 29, 455, 453, 496], ⟨areaIndex (0,6,9), false, (431459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [444, 16, 474, 30, 444], ⟨areaIndex (4,1,6), false, (400051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [15, 22, 58, 480, 475, 0], ⟨areaIndex (1,6,7), false, (229803/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [38, 57, 20, 23, 12, 503], ⟨areaIndex (0,4,7), true, (183699/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,1, true⟩, [39, 58, 21, 24, 71, 5, 84], ⟨areaIndex (0,1,7), true, (108503/1000000)⟩⟩, ⟨.polynomial 37, [56, 14, 54], ⟨areaIndex (0,2,4), true, (269157/500000)⟩⟩, ⟨.polynomial 39, [463, 2, 484], ⟨areaIndex (0,3,7), false, (562631/1000000)⟩⟩, ⟨.polynomial 40, [461, 16, 501], ⟨areaIndex (4,6,8), false, (243839/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,6,8), false, (243839/500000)⟩, ⟨areaIndex (0,3,7), false, (562631/1000000)⟩, ⟨areaIndex (0,2,4), true, (269157/500000)⟩, ⟨areaIndex (0,1,7), true, (108503/1000000)⟩, ⟨areaIndex (0,4,7), true, (183699/1000000)⟩, ⟨areaIndex (1,6,7), false, (229803/1000000)⟩, ⟨areaIndex (4,1,6), false, (400051/1000000)⟩, ⟨areaIndex (0,6,9), false, (431459/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 0, [462, 4, 25], ⟨areaIndex (0,7,8), false, (472151/1000000)⟩⟩, ⟨.polynomial 1, [19, 497, 487], ⟨areaIndex (2,3,4), true, (432283/1000000)⟩⟩, ⟨.polynomial 41, [59, 71, 25], ⟨areaIndex (2,4,1), true, (299817/500000)⟩⟩, ⟨.polynomial 103, [499, 53, 28], ⟨areaIndex (2,4,8), true, (214263/500000)⟩⟩, ⟨.polynomial 79, [61, 494, 31], ⟨areaIndex (2,4,9), true, (247951/500000)⟩⟩, ⟨.polynomial 42, [499, 495, 31], ⟨areaIndex (2,5,9), true, (347931/1000000)⟩⟩, ⟨.polynomial 109, [43, 487, 29], ⟨areaIndex (3,4,1), true, (350589/500000)⟩⟩, ⟨.polynomial 104, [493, 71, 35], ⟨areaIndex (3,4,6), true, (38379/100000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (3,4,6), true, (38379/100000)⟩, ⟨areaIndex (3,4,1), true, (350589/500000)⟩, ⟨areaIndex (2,5,9), true, (347931/1000000)⟩, ⟨areaIndex (2,4,9), true, (247951/500000)⟩, ⟨areaIndex (2,4,8), true, (214263/500000)⟩, ⟨areaIndex (2,4,1), true, (299817/500000)⟩, ⟨areaIndex (2,3,4), true, (432283/1000000)⟩, ⟨areaIndex (0,7,8), false, (472151/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 80, [494, 62, 22], ⟨areaIndex (3,4,9), true, (396873/1000000)⟩⟩, ⟨.polynomial 81, [81, 490, 31], ⟨areaIndex (3,5,1), true, (520319/1000000)⟩⟩, ⟨.polynomial 110, [12, 514, 528, 76, 476], ⟨areaIndex (0,4,1), true, (3641/31250)⟩⟩, ⟨.polynomial 3, [15, 513, 519, 514, 10], ⟨areaIndex (0,4,6), true, (172881/1000000)⟩⟩, ⟨.polynomial 44, [10, 2, 43, 501, 463], ⟨areaIndex (2,3,5), true, (390143/1000000)⟩⟩, ⟨.polynomial 45, [11, 494, 44, 5, 464], ⟨areaIndex (2,3,6), true, (114771/500000)⟩⟩, ⟨.polynomial 111, [45, 494, 512, 48, 459], ⟨areaIndex (3,1,8), true, (80457/500000)⟩⟩, ⟨.polynomial 105, [5, 495, 497, 0, 30], ⟨areaIndex (3,5,8), true, (27769/250000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,5,8), true, (27769/250000)⟩, ⟨areaIndex (3,1,8), true, (80457/500000)⟩, ⟨areaIndex (2,3,6), true, (114771/500000)⟩, ⟨areaIndex (2,3,5), true, (390143/1000000)⟩, ⟨areaIndex (0,4,6), true, (172881/1000000)⟩, ⟨areaIndex (0,4,1), true, (3641/31250)⟩, ⟨areaIndex (3,5,1), true, (520319/1000000)⟩, ⟨areaIndex (3,4,9), true, (396873/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 46, [18, 505, 527, 14, 481], ⟨areaIndex (2,4,5), true, (26169/100000)⟩⟩, ⟨.polynomial 48, [21, 502, 525, 503, 482], ⟨areaIndex (4,7,8), true, (97251/1000000)⟩⟩, ⟨.polynomial 49, [6, 0, 526, 46, 18], ⟨areaIndex (0,4,7), true, (184021/1000000)⟩⟩, ⟨.polynomial 9, [16, 505, 515, 12, 479], ⟨areaIndex (4,1,7), true, (183299/1000000)⟩⟩, ⟨.polynomial 83, [516, 11, 15, 506, 480], ⟨areaIndex (4,7,9), true, (62901/500000)⟩⟩, ⟨.polynomial 112, [539, 502, 30, 52, 50], ⟨areaIndex (0,3,1), true, (65177/500000)⟩⟩, ⟨.polynomial 97, [540, 33, 526, 30, 90], ⟨areaIndex (2,1,9), true, (16423/125000)⟩⟩, ⟨.polynomial 53, [54, 96, 0, 16, 480], ⟨areaIndex (3,1,9), true, (159501/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,1,9), true, (159501/1000000)⟩, ⟨areaIndex (2,1,9), true, (16423/125000)⟩, ⟨areaIndex (0,3,1), true, (65177/500000)⟩, ⟨areaIndex (4,7,9), true, (62901/500000)⟩, ⟨areaIndex (4,1,7), true, (183299/1000000)⟩, ⟨areaIndex (0,4,7), true, (184021/1000000)⟩, ⟨areaIndex (4,7,8), true, (97251/1000000)⟩, ⟨areaIndex (2,4,5), true, (26169/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 54, [17, 496, 0, 503, 436], ⟨areaIndex (4,1,9), true, (23553/200000)⟩⟩, ⟨.polynomial 11, [72, 511, 69, 521, 45], ⟨areaIndex (2,3,7), true, (248699/1000000)⟩⟩, ⟨.polynomial 56, [13, 14, 520, 540, 12, 537, 494], ⟨areaIndex (3,5,6), true, (12237/50000)⟩⟩, ⟨.polynomial 106, [14, 535, 11, 29, 525, 538, 492], ⟨areaIndex (2,5,8), true, (25727/62500)⟩⟩, ⟨.polynomial 107, [522, 536, 84, 539, 0, 16, 496], ⟨areaIndex (5,6,8), true, (25337/100000)⟩⟩, ⟨.polynomial 58, [60, 532, 510, 76, 15, 32, 30], ⟨areaIndex (2,1,6), true, (45247/250000)⟩⟩, ⟨.polynomial 85, [36, 31, 23, 533, 511, 11, 22], ⟨areaIndex (0,1,7), false, (5812/15625)⟩⟩, ⟨.polynomial 59, [29, 535, 24, 82, 62, 97, 488], ⟨areaIndex (0,3,9), true, (50983/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,3,9), true, (50983/200000)⟩, ⟨areaIndex (0,1,7), false, (5812/15625)⟩, ⟨areaIndex (2,1,6), true, (45247/250000)⟩, ⟨areaIndex (5,6,8), true, (25337/100000)⟩, ⟨areaIndex (2,5,8), true, (25727/62500)⟩, ⟨areaIndex (3,5,6), true, (12237/50000)⟩, ⟨areaIndex (2,3,7), true, (248699/1000000)⟩, ⟨areaIndex (4,1,9), true, (23553/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 15, [521, 536, 511, 0, 25, 64, 444], ⟨areaIndex (0,4,9), true, (188989/1000000)⟩⟩, ⟨.polynomial 98, [11, 90, 514, 35, 42, 31, 490], ⟨areaIndex (0,3,6), true, (134289/1000000)⟩⟩, ⟨.polynomial 16, [0, 530, 537, 32, 78, 91, 502], ⟨areaIndex (3,6,7), true, (19643/100000)⟩⟩, ⟨.polynomial 99, [44, 531, 538, 32, 38, 92, 503], ⟨areaIndex (1,6,7), true, (62799/500000)⟩⟩, ⟨.polynomial 60, [539, 32, 78, 93, 538, 532, 504], ⟨areaIndex (6,7,8), true, (173603/1000000)⟩⟩, ⟨.polynomial 61, [526, 84, 548, 11, 82, 533, 502], ⟨areaIndex (2,5,7), true, (24009/100000)⟩⟩, ⟨.polynomial 88, [40, 519, 95, 16, 26, 69, 489], ⟨areaIndex (0,2,6), true, (170067/1000000)⟩⟩, ⟨.polynomial 62, [49, 17, 542, 29, 55, 520, 54], ⟨areaIndex (0,5,6), true, (6209/40000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,5,6), true, (6209/40000)⟩, ⟨areaIndex (0,2,6), true, (170067/1000000)⟩, ⟨areaIndex (2,5,7), true, (24009/100000)⟩, ⟨areaIndex (6,7,8), true, (173603/1000000)⟩, ⟨areaIndex (1,6,7), true, (62799/500000)⟩, ⟨areaIndex (3,6,7), true, (19643/100000)⟩, ⟨areaIndex (0,3,6), true, (134289/1000000)⟩, ⟨areaIndex (0,4,9), true, (188989/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [23, 521, 64, 71, 534, 33, 452], ⟨areaIndex (2,4,6), true, (20913/100000)⟩⟩, ⟨.polynomial 64, [535, 75, 51, 72, 3, 522, 453], ⟨areaIndex (2,6,7), true, (32033/200000)⟩⟩, ⟨.polynomial 65, [514, 528, 17, 524, 519, 76, 455], ⟨areaIndex (3,7,9), true, (185823/1000000)⟩⟩, ⟨.polynomial 90, [38, 546, 10, 1, 94, 71, 511], ⟨areaIndex (6,7,9), true, (133851/1000000)⟩⟩, ⟨.polynomial 67, [562, 0, 21, 547, 548, 2, 49], ⟨areaIndex (0,2,9), true, (172157/1000000)⟩⟩, ⟨.polynomial 91, [94, 27, 43, 87, 47, 525, 510], ⟨areaIndex (2,7,8), true, (10087/40000)⟩⟩, ⟨.polynomial 108, [48, 511, 44], ⟨areaIndex (0,2,3), true, (131267/1000000)⟩⟩, ⟨.polynomial 24, [8, 7, 541], ⟨areaIndex (0,2,5), true, (104573/250000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,2,5), true, (104573/250000)⟩, ⟨areaIndex (0,2,3), true, (131267/1000000)⟩, ⟨areaIndex (2,7,8), true, (10087/40000)⟩, ⟨areaIndex (0,2,9), true, (172157/1000000)⟩, ⟨areaIndex (6,7,9), true, (133851/1000000)⟩, ⟨areaIndex (3,7,9), true, (185823/1000000)⟩, ⟨areaIndex (2,6,7), true, (32033/200000)⟩, ⟨areaIndex (2,4,6), true, (20913/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 69, [9, 551, 6], ⟨areaIndex (0,2,7), true, (6613/15625)⟩⟩, ⟨.polynomial 25, [514, 30, 535], ⟨areaIndex (0,3,7), false, (562309/1000000)⟩⟩, ⟨.polynomial 70, [16, 10, 23], ⟨areaIndex (0,3,5), true, (267127/500000)⟩⟩, ⟨.polynomial 26, [17, 554, 16], ⟨areaIndex (0,3,7), true, (423719/1000000)⟩⟩, ⟨.polynomial 71, [40, 514, 554], ⟨areaIndex (4,6,8), false, (121777/250000)⟩⟩, ⟨.polynomial 113, [41, 60, 92], ⟨areaIndex (0,4,9), false, (838929/1000000)⟩⟩, ⟨.polynomial 72, [557, 556, 17], ⟨areaIndex (0,7,8), true, (359603/1000000)⟩⟩, ⟨.polynomial 28, [29, 551, 541], ⟨areaIndex (2,3,4), true, (434699/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,3,4), true, (434699/1000000)⟩, ⟨areaIndex (0,7,8), true, (359603/1000000)⟩, ⟨areaIndex (0,4,9), false, (838929/1000000)⟩, ⟨areaIndex (4,6,8), false, (121777/250000)⟩, ⟨areaIndex (0,3,7), true, (423719/1000000)⟩, ⟨areaIndex (0,3,5), true, (267127/500000)⟩, ⟨areaIndex (0,3,7), false, (562309/1000000)⟩, ⟨areaIndex (0,2,7), true, (6613/15625)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 73, [15, 26, 79], ⟨areaIndex (2,4,1), true, (153713/250000)⟩⟩, ⟨.polynomial 74, [16, 547, 84], ⟨areaIndex (2,4,9), true, (7842/15625)⟩⟩, ⟨.polynomial 74, [17, 513, 548], ⟨areaIndex (4,6,9), false, (114873/200000)⟩⟩, ⟨.polynomial 29, [553, 29, 81], ⟨areaIndex (2,5,1), true, (58183/125000)⟩⟩, ⟨.polynomial 114, [52, 541, 83], ⟨areaIndex (3,4,1), true, (175381/250000)⟩⟩, ⟨.polynomial 102, [547, 26, 89], ⟨areaIndex (3,4,6), true, (394517/1000000)⟩⟩, ⟨.polynomial 30, [548, 19, 41], ⟨areaIndex (3,4,9), true, (3237/8000)⟩⟩, ⟨.polynomial 75, [36, 544, 85], ⟨areaIndex (3,5,1), true, (8269/15625)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (3,5,1), true, (8269/15625)⟩, ⟨areaIndex (3,4,9), true, (3237/8000)⟩, ⟨areaIndex (3,4,6), true, (394517/1000000)⟩, ⟨areaIndex (3,4,1), true, (175381/250000)⟩, ⟨areaIndex (2,5,1), true, (58183/125000)⟩, ⟨areaIndex (4,6,9), false, (114873/200000)⟩, ⟨areaIndex (2,4,9), true, (7842/15625)⟩, ⟨areaIndex (2,4,1), true, (153713/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 31, [545, 29, 28], ⟨areaIndex (3,1,7), true, (103757/250000)⟩⟩, ⟨.polynomial 93, [93, 47, 28], ⟨areaIndex (4,6,8), true, (375941/1000000)⟩⟩, ⟨.polynomial 77, [60, 533], ⟨areaIndex (0,5,9), true, (14157/125000)⟩⟩, ⟨.polynomial 32, [11], ⟨areaIndex (2,3,1), true, (434699/1000000)⟩⟩, ⟨.polynomial 33, [7], ⟨areaIndex (4,5,1), false, (74619/250000)⟩⟩, ⟨.polynomial 34, [5], ⟨areaIndex (3,4,5), false, (7356/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [538, 29, 58, 31, 588, 527], ⟨areaIndex (2,1,6), false, (181523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [538, 565, 31, 32, 52, 567, 549], ⟨areaIndex (4,6,7), true, (26317/250000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,6,7), true, (26317/250000)⟩, ⟨areaIndex (2,1,6), false, (181523/500000)⟩, ⟨areaIndex (3,4,5), false, (7356/15625)⟩, ⟨areaIndex (4,5,1), false, (74619/250000)⟩, ⟨areaIndex (2,3,1), true, (434699/1000000)⟩, ⟨areaIndex (0,5,9), true, (14157/125000)⟩, ⟨areaIndex (4,6,8), true, (375941/1000000)⟩, ⟨areaIndex (3,1,7), true, (103757/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [469, 30, 575, 33, 39, 14, 51], ⟨areaIndex (4,6,9), true, (10341/50000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [470, 31, 576, 34, 6, 67, 85], ⟨areaIndex (5,6,9), true, (164093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [539, 560, 55, 22, 582, 559], ⟨areaIndex (4,7,8), true, (97287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [25, 40, 578, 41, 544, 520], ⟨areaIndex (2,3,6), false, (381421/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [26, 41, 579, 42, 587, 565, 554], ⟨areaIndex (4,5,6), true, (147401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [27, 42, 580, 43, 66, 16, 57], ⟨areaIndex (4,1,6), true, (7163/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [28, 43, 581, 44, 585, 14, 91], ⟨areaIndex (5,1,6), true, (196577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [541, 13, 581, 67, 544, 564], ⟨areaIndex (3,4,6), false, (52161/100000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,4,6), false, (52161/100000)⟩, ⟨areaIndex (5,1,6), true, (196577/1000000)⟩, ⟨areaIndex (4,1,6), true, (7163/31250)⟩, ⟨areaIndex (4,5,6), true, (147401/1000000)⟩, ⟨areaIndex (2,3,6), false, (381421/1000000)⟩, ⟨areaIndex (4,7,8), true, (97287/1000000)⟩, ⟨areaIndex (5,6,9), true, (164093/1000000)⟩, ⟨areaIndex (4,6,9), true, (10341/50000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [542, 5, 25, 61, 542], ⟨areaIndex (0,4,7), false, (296099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [543, 6, 26, 62, 543], ⟨areaIndex (0,7,8), false, (471681/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [544, 7, 27, 63, 35, 26, 580], ⟨areaIndex (2,3,7), true, (32641/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 46, 585, 586, 64, 591], ⟨areaIndex (0,4,6), true, (43279/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [544, 570, 580, 1, 36, 33, 595], ⟨areaIndex (0,5,7), true, (124807/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [545, 571, 581, 2, 17, 536], ⟨areaIndex (3,1,7), false, (22729/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [546, 572, 582, 3, 28, 23], ⟨areaIndex (4,7,9), true, (127737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [547, 573, 583, 4, 27, 23, 566], ⟨areaIndex (5,1,7), true, (11443/50000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (5,1,7), true, (11443/50000)⟩, ⟨areaIndex (4,7,9), true, (127737/1000000)⟩, ⟨areaIndex (3,1,7), false, (22729/40000)⟩, ⟨areaIndex (0,5,7), true, (124807/500000)⟩, ⟨areaIndex (0,4,6), true, (43279/250000)⟩, ⟨areaIndex (2,3,7), true, (32641/125000)⟩, ⟨areaIndex (0,7,8), false, (471681/1000000)⟩, ⟨areaIndex (0,4,7), false, (296099/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [548, 574, 584, 5, 65, 64, 63], ⟨areaIndex (1,7,9), true, (25113/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [545, 14, 43, 585, 583, 12, 60], ⟨areaIndex (5,6,7), true, (136383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [545, 17, 580, 49, 608, 79, 594], ⟨areaIndex (0,1,6), true, (47747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [21, 569, 573, 577, 23, 34, 31], ⟨areaIndex (2,1,7), true, (119091/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [543, 14, 573, 30, 555, 38, 596], ⟨areaIndex (0,6,9), false, (419639/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [544, 15, 574, 31, 544], ⟨areaIndex (4,1,6), false, (194489/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [14, 22, 59, 580, 72, 83, 3], ⟨areaIndex (0,1,7), true, (27611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [15, 23, 60, 581, 576, 1], ⟨areaIndex (1,6,7), false, (55589/250000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (1,6,7), false, (55589/250000)⟩, ⟨areaIndex (0,1,7), true, (27611/250000)⟩, ⟨areaIndex (4,1,6), false, (194489/500000)⟩, ⟨areaIndex (0,6,9), false, (419639/1000000)⟩, ⟨areaIndex (2,1,7), true, (119091/250000)⟩, ⟨areaIndex (0,1,6), true, (47747/500000)⟩, ⟨areaIndex (5,6,7), true, (136383/1000000)⟩, ⟨areaIndex (1,7,9), true, (25113/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [43, 59, 21, 24, 12, 604], ⟨areaIndex (0,4,7), true, (92277/500000)⟩⟩, ⟨.polynomial 37, [58, 13, 56], ⟨areaIndex (0,2,4), true, (552313/1000000)⟩⟩, ⟨.polynomial 115, [64, 14, 36], ⟨areaIndex (0,3,4), true, (350961/500000)⟩⟩, ⟨.polynomial 39, [564, 2, 585], ⟨areaIndex (0,3,7), false, (35111/62500)⟩⟩, ⟨.polynomial 40, [562, 16, 602], ⟨areaIndex (4,6,8), false, (486873/1000000)⟩⟩, ⟨.polynomial 0, [563, 4, 26], ⟨areaIndex (0,7,8), false, (117787/250000)⟩⟩, ⟨.polynomial 1, [19, 598, 588], ⟨areaIndex (2,3,4), true, (55891/125000)⟩⟩, ⟨.polynomial 41, [62, 73, 25], ⟨areaIndex (2,4,1), true, (309667/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,4,1), true, (309667/500000)⟩, ⟨areaIndex (2,3,4), true, (55891/125000)⟩, ⟨areaIndex (0,7,8), false, (117787/250000)⟩, ⟨areaIndex (4,6,8), false, (486873/1000000)⟩, ⟨areaIndex (0,3,7), false, (35111/62500)⟩, ⟨areaIndex (0,3,4), true, (350961/500000)⟩, ⟨areaIndex (0,2,4), true, (552313/1000000)⟩, ⟨areaIndex (0,4,7), true, (92277/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 103, [600, 58, 29], ⟨areaIndex (2,4,8), true, (221231/500000)⟩⟩, ⟨.polynomial 79, [64, 595, 32], ⟨areaIndex (2,4,9), true, (10179/20000)⟩⟩, ⟨.polynomial 42, [600, 596, 32], ⟨areaIndex (2,5,9), true, (350093/1000000)⟩⟩, ⟨.polynomial 109, [45, 588, 29], ⟨areaIndex (3,4,1), true, (716733/1000000)⟩⟩, ⟨.polynomial 104, [594, 73, 36], ⟨areaIndex (3,4,6), true, (197349/500000)⟩⟩, ⟨.polynomial 80, [595, 66, 22], ⟨areaIndex (3,4,9), true, (2541/6250)⟩⟩, ⟨.polynomial 81, [83, 591, 31], ⟨areaIndex (3,5,1), true, (534317/1000000)⟩⟩, ⟨.polynomial 3, [14, 613, 619, 614, 9], ⟨areaIndex (0,4,6), true, (173417/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,4,6), true, (173417/1000000)⟩, ⟨areaIndex (3,5,1), true, (534317/1000000)⟩, ⟨areaIndex (3,4,9), true, (2541/6250)⟩, ⟨areaIndex (3,4,6), true, (197349/500000)⟩, ⟨areaIndex (3,4,1), true, (716733/1000000)⟩, ⟨areaIndex (2,5,9), true, (350093/1000000)⟩, ⟨areaIndex (2,4,9), true, (10179/20000)⟩, ⟨areaIndex (2,4,8), true, (221231/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 44, [9, 1, 44, 601, 563], ⟨areaIndex (2,3,5), true, (410943/1000000)⟩⟩, ⟨.polynomial 45, [10, 594, 45, 4, 564], ⟨areaIndex (2,3,6), true, (243193/1000000)⟩⟩, ⟨.polynomial 46, [16, 603, 625, 11, 579], ⟨areaIndex (2,4,5), true, (53837/200000)⟩⟩, ⟨.polynomial 48, [18, 600, 623, 601, 580], ⟨areaIndex (4,7,8), true, (48673/500000)⟩⟩, ⟨.polynomial 49, [4, 0, 624, 44, 15], ⟨areaIndex (0,4,7), true, (46181/250000)⟩⟩, ⟨.polynomial 83, [613, 7, 11, 603, 577], ⟨areaIndex (4,7,9), true, (25801/200000)⟩⟩, ⟨.polynomial 112, [636, 599, 27, 50, 47], ⟨areaIndex (0,3,1), true, (34541/250000)⟩⟩, ⟨.polynomial 97, [637, 30, 623, 27, 88], ⟨areaIndex (2,1,9), true, (30099/200000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,1,9), true, (30099/200000)⟩, ⟨areaIndex (0,3,1), true, (34541/250000)⟩, ⟨areaIndex (4,7,9), true, (25801/200000)⟩, ⟨areaIndex (0,4,7), true, (46181/250000)⟩, ⟨areaIndex (4,7,8), true, (48673/500000)⟩, ⟨areaIndex (2,4,5), true, (53837/200000)⟩, ⟨areaIndex (2,3,6), true, (243193/1000000)⟩, ⟨areaIndex (2,3,5), true, (410943/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 10, [1, 95, 624, 12, 568], ⟨areaIndex (0,4,1), true, (15023/125000)⟩⟩, ⟨.polynomial 53, [53, 96, 1, 13, 578], ⟨areaIndex (3,1,9), true, (181469/1000000)⟩⟩, ⟨.polynomial 54, [14, 594, 0, 601, 534], ⟨areaIndex (4,1,9), true, (61767/500000)⟩⟩, ⟨.polynomial 11, [74, 609, 71, 619, 42], ⟨areaIndex (2,3,7), true, (266013/1000000)⟩⟩, ⟨.polynomial 56, [11, 12, 618, 25, 10, 635, 592], ⟨areaIndex (3,5,6), true, (254517/1000000)⟩⟩, ⟨.polynomial 58, [57, 628, 606, 76, 11, 30, 25], ⟨areaIndex (2,1,6), true, (94919/500000)⟩⟩, ⟨.polynomial 85, [32, 26, 18, 629, 607, 9, 17], ⟨areaIndex (0,1,7), false, (341231/1000000)⟩⟩, ⟨.polynomial 59, [24, 631, 19, 82, 59, 94, 584], ⟨areaIndex (0,3,9), true, (281949/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,3,9), true, (281949/1000000)⟩, ⟨areaIndex (0,1,7), false, (341231/1000000)⟩, ⟨areaIndex (2,1,6), true, (94919/500000)⟩, ⟨areaIndex (3,5,6), true, (254517/1000000)⟩, ⟨areaIndex (2,3,7), true, (266013/1000000)⟩, ⟨areaIndex (4,1,9), true, (61767/500000)⟩, ⟨areaIndex (3,1,9), true, (181469/1000000)⟩, ⟨areaIndex (0,4,1), true, (15023/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 15, [617, 632, 607, 0, 20, 61, 540], ⟨areaIndex (0,4,9), true, (19687/100000)⟩⟩, ⟨.polynomial 98, [10, 88, 610, 31, 38, 26, 586], ⟨areaIndex (0,3,6), true, (140283/1000000)⟩⟩, ⟨.polynomial 16, [0, 626, 633, 27, 78, 89, 598], ⟨areaIndex (3,6,7), true, (51899/250000)⟩⟩, ⟨.polynomial 99, [40, 627, 634, 27, 36, 90, 599], ⟨areaIndex (1,6,7), true, (6491/50000)⟩⟩, ⟨.polynomial 60, [635, 27, 77, 91, 634, 628, 600], ⟨areaIndex (6,7,8), true, (181161/1000000)⟩⟩, ⟨.polynomial 61, [622, 84, 644, 9, 82, 629, 598], ⟨areaIndex (2,5,7), true, (62701/250000)⟩⟩, ⟨.polynomial 116, [92, 15, 637, 66, 85, 615, 48], ⟨areaIndex (0,2,6), true, (179359/1000000)⟩⟩, ⟨.polynomial 62, [45, 16, 638, 24, 50, 616, 49], ⟨areaIndex (0,5,6), true, (32293/200000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,5,6), true, (32293/200000)⟩, ⟨areaIndex (0,2,6), true, (179359/1000000)⟩, ⟨areaIndex (2,5,7), true, (62701/250000)⟩, ⟨areaIndex (6,7,8), true, (181161/1000000)⟩, ⟨areaIndex (1,6,7), true, (6491/50000)⟩, ⟨areaIndex (3,6,7), true, (51899/250000)⟩, ⟨areaIndex (0,3,6), true, (140283/1000000)⟩, ⟨areaIndex (0,4,9), true, (19687/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 63, [21, 617, 59, 68, 630, 28, 548], ⟨areaIndex (2,4,6), true, (5401/25000)⟩⟩, ⟨.polynomial 64, [631, 72, 47, 69, 3, 618, 549], ⟨areaIndex (2,6,7), true, (16811/100000)⟩⟩, ⟨.polynomial 65, [610, 624, 15, 620, 615, 73, 69], ⟨areaIndex (3,7,9), true, (196783/1000000)⟩⟩, ⟨.polynomial 117, [71, 67, 620, 635, 13, 625, 63], ⟨areaIndex (4,1,7), true, (37787/200000)⟩⟩, ⟨.polynomial 90, [34, 643, 11, 2, 95, 68, 608], ⟨areaIndex (6,7,9), true, (142827/1000000)⟩⟩, ⟨.polynomial 67, [659, 0, 21, 644, 645, 3, 45], ⟨areaIndex (0,2,9), true, (192993/1000000)⟩⟩, ⟨.polynomial 91, [95, 26, 39, 87, 44, 622, 607], ⟨areaIndex (2,7,8), true, (26799/100000)⟩⟩, ⟨.polynomial 108, [45, 608, 40], ⟨areaIndex (0,2,3), true, (160111/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,2,3), true, (160111/1000000)⟩, ⟨areaIndex (2,7,8), true, (26799/100000)⟩, ⟨areaIndex (0,2,9), true, (192993/1000000)⟩, ⟨areaIndex (6,7,9), true, (142827/1000000)⟩, ⟨areaIndex (4,1,7), true, (37787/200000)⟩, ⟨areaIndex (3,7,9), true, (196783/1000000)⟩, ⟨areaIndex (2,6,7), true, (16811/100000)⟩, ⟨areaIndex (2,4,6), true, (5401/25000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 24, [9, 8, 638], ⟨areaIndex (0,2,5), true, (13557/31250)⟩⟩, ⟨.polynomial 69, [10, 648, 7], ⟨areaIndex (0,2,7), true, (440469/1000000)⟩⟩, ⟨.polynomial 25, [611, 29, 632], ⟨areaIndex (0,3,7), false, (280803/500000)⟩⟩, ⟨.polynomial 70, [17, 11, 22], ⟨areaIndex (0,3,5), true, (111253/200000)⟩⟩, ⟨.polynomial 26, [18, 651, 17], ⟨areaIndex (0,3,7), true, (440879/1000000)⟩⟩, ⟨.polynomial 71, [37, 611, 651], ⟨areaIndex (4,6,8), false, (121643/250000)⟩⟩, ⟨.polynomial 113, [38, 57, 91], ⟨areaIndex (0,4,9), false, (820587/1000000)⟩⟩, ⟨.polynomial 72, [654, 653, 18], ⟨areaIndex (0,7,8), true, (367161/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,7,8), true, (367161/1000000)⟩, ⟨areaIndex (0,4,9), false, (820587/1000000)⟩, ⟨areaIndex (4,6,8), false, (121643/250000)⟩, ⟨areaIndex (0,3,7), true, (440879/1000000)⟩, ⟨areaIndex (0,3,5), true, (111253/200000)⟩, ⟨areaIndex (0,3,7), false, (280803/500000)⟩, ⟨areaIndex (0,2,7), true, (440469/1000000)⟩, ⟨areaIndex (0,2,5), true, (13557/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 28, [28, 648, 638], ⟨areaIndex (2,3,4), true, (452013/1000000)⟩⟩, ⟨.polynomial 118, [77, 82, 634], ⟨areaIndex (2,3,1), false, (651467/1000000)⟩⟩, ⟨.polynomial 73, [17, 28, 76], ⟨areaIndex (2,4,1), true, (317547/500000)⟩⟩, ⟨.polynomial 74, [18, 645, 82], ⟨areaIndex (2,4,9), true, (25793/50000)⟩⟩, ⟨.polynomial 74, [19, 611, 646], ⟨areaIndex (4,6,9), false, (113491/200000)⟩⟩, ⟨.polynomial 29, [651, 31, 78], ⟨areaIndex (2,5,1), true, (95883/200000)⟩⟩, ⟨.polynomial 114, [49, 639, 80], ⟨areaIndex (3,4,1), true, (358457/500000)⟩⟩, ⟨.polynomial 102, [645, 28, 87], ⟨areaIndex (3,4,6), true, (50733/125000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,4,6), true, (50733/125000)⟩, ⟨areaIndex (3,4,1), true, (358457/500000)⟩, ⟨areaIndex (2,5,1), true, (95883/200000)⟩, ⟨areaIndex (4,6,9), false, (113491/200000)⟩, ⟨areaIndex (2,4,9), true, (25793/50000)⟩, ⟨areaIndex (2,4,1), true, (317547/500000)⟩, ⟨areaIndex (2,3,1), false, (651467/1000000)⟩, ⟨areaIndex (2,3,4), true, (452013/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 30, [646, 21, 42], ⟨areaIndex (3,4,9), true, (104697/250000)⟩⟩, ⟨.polynomial 75, [36, 642, 82], ⟨areaIndex (3,5,1), true, (272047/500000)⟩⟩, ⟨.polynomial 31, [643, 31, 30], ⟨areaIndex (3,1,7), true, (26901/62500)⟩⟩, ⟨.polynomial 93, [91, 47, 30], ⟨areaIndex (4,6,8), true, (15351/40000)⟩⟩, ⟨.polynomial 77, [57, 631], ⟨areaIndex (0,5,9), true, (113959/1000000)⟩⟩, ⟨.polynomial 32, [12], ⟨areaIndex (2,3,1), true, (452013/1000000)⟩⟩, ⟨.polynomial 32, [12], ⟨areaIndex (2,3,4), false, (651467/1000000)⟩⟩, ⟨.polynomial 33, [8], ⟨areaIndex (4,5,1), false, (141543/500000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (4,5,1), false, (141543/500000)⟩, ⟨areaIndex (2,3,4), false, (651467/1000000)⟩, ⟨areaIndex (2,3,1), true, (452013/1000000)⟩, ⟨areaIndex (0,5,9), true, (113959/1000000)⟩, ⟨areaIndex (4,6,8), true, (15351/40000)⟩, ⟨areaIndex (3,1,7), true, (26901/62500)⟩, ⟨areaIndex (3,5,1), true, (272047/500000)⟩, ⟨areaIndex (3,4,9), true, (104697/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 34, [6], ⟨areaIndex (3,4,5), false, (227953/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [637, 32, 57, 34, 687, 626], ⟨areaIndex (2,1,6), false, (22041/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [637, 664, 34, 35, 53, 666, 648], ⟨areaIndex (4,6,7), true, (52681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [568, 33, 674, 36, 42, 15, 53], ⟨areaIndex (4,6,9), true, (214137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [637, 658, 55, 23, 680, 657], ⟨areaIndex (4,7,8), true, (19473/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [26, 42, 676, 43, 642, 618], ⟨areaIndex (2,3,6), false, (190249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [27, 43, 677, 44, 685, 663, 652], ⟨areaIndex (4,5,6), true, (29763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [28, 44, 678, 45, 54, 16, 35], ⟨areaIndex (4,1,6), true, (236173/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (4,1,6), true, (236173/1000000)⟩, ⟨areaIndex (4,5,6), true, (29763/200000)⟩, ⟨areaIndex (2,3,6), false, (190249/500000)⟩, ⟨areaIndex (4,7,8), true, (19473/200000)⟩, ⟨areaIndex (4,6,9), true, (214137/1000000)⟩, ⟨areaIndex (4,6,7), true, (52681/500000)⟩, ⟨areaIndex (2,1,6), false, (22041/62500)⟩, ⟨areaIndex (3,4,5), false, (227953/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [29, 45, 679, 46, 683, 14, 88], ⟨areaIndex (5,1,6), true, (40327/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [639, 13, 679, 65, 642, 662], ⟨areaIndex (3,4,6), false, (260473/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [640, 5, 26, 61, 640], ⟨areaIndex (0,4,7), false, (288463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [641, 6, 27, 62, 641], ⟨areaIndex (0,7,8), false, (4709/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [642, 7, 28, 63, 36, 27, 678], ⟨areaIndex (2,3,7), true, (138367/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 48, 683, 684, 64, 689], ⟨areaIndex (0,4,6), true, (86771/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [15, 668, 678, 1, 651, 650], ⟨areaIndex (0,2,7), false, (55487/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [16, 669, 679, 2, 38, 35, 694], ⟨areaIndex (0,5,7), true, (256137/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,5,7), true, (256137/1000000)⟩, ⟨areaIndex (0,2,7), false, (55487/100000)⟩, ⟨areaIndex (0,4,6), true, (86771/500000)⟩, ⟨areaIndex (2,3,7), true, (138367/500000)⟩, ⟨areaIndex (0,7,8), false, (4709/10000)⟩, ⟨areaIndex (0,4,7), false, (288463/1000000)⟩, ⟨areaIndex (3,4,6), false, (260473/500000)⟩, ⟨areaIndex (5,1,6), true, (40327/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 2,3, true⟩, [17, 670, 680, 3, 17], ⟨areaIndex (2,3,7), false, (465467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [18, 671, 681, 4, 19, 636], ⟨areaIndex (3,1,7), false, (14043/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [19, 672, 682, 5, 30, 25], ⟨areaIndex (4,7,9), true, (5337/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [20, 673, 683, 6, 29, 25, 666], ⟨areaIndex (5,1,7), true, (117177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [21, 674, 684, 7, 68, 66, 65], ⟨areaIndex (1,7,9), true, (135653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [644, 17, 679, 52, 707, 68, 693], ⟨areaIndex (0,1,6), true, (23971/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [21, 668, 672, 676, 24, 35, 32], ⟨areaIndex (2,1,7), true, (494949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [642, 15, 672, 31, 654, 40, 695], ⟨areaIndex (0,6,9), false, (405623/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,6,9), false, (405623/1000000)⟩, ⟨areaIndex (2,1,7), true, (494949/1000000)⟩, ⟨areaIndex (0,1,6), true, (23971/250000)⟩, ⟨areaIndex (1,7,9), true, (135653/1000000)⟩, ⟨areaIndex (5,1,7), true, (117177/500000)⟩, ⟨areaIndex (4,7,9), true, (5337/40000)⟩, ⟨areaIndex (3,1,7), false, (14043/25000)⟩, ⟨areaIndex (2,3,7), false, (465467/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [643, 16, 673, 32, 643], ⟨areaIndex (4,1,6), false, (377631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [15, 22, 62, 679, 74, 72, 3], ⟨areaIndex (0,1,7), true, (57059/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [16, 23, 63, 680, 675, 1], ⟨areaIndex (1,6,7), false, (215031/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [45, 62, 22, 24, 13, 703], ⟨areaIndex (0,4,7), true, (46251/250000)⟩⟩, ⟨.polynomial 37, [61, 14, 59], ⟨areaIndex (0,2,4), true, (568941/1000000)⟩⟩, ⟨.polynomial 115, [67, 15, 37], ⟨areaIndex (0,3,4), true, (719689/1000000)⟩⟩, ⟨.polynomial 39, [663, 2, 684], ⟨areaIndex (0,3,7), false, (280663/500000)⟩⟩, ⟨.polynomial 40, [661, 17, 701], ⟨areaIndex (4,6,8), false, (486447/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (4,6,8), false, (486447/1000000)⟩, ⟨areaIndex (0,3,7), false, (280663/500000)⟩, ⟨areaIndex (0,3,4), true, (719689/1000000)⟩, ⟨areaIndex (0,2,4), true, (568941/1000000)⟩, ⟨areaIndex (0,4,7), true, (46251/250000)⟩, ⟨areaIndex (1,6,7), false, (215031/1000000)⟩, ⟨areaIndex (0,1,7), true, (57059/500000)⟩, ⟨areaIndex (4,1,6), false, (377631/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 0, [662, 4, 27], ⟨areaIndex (0,7,8), false, (23531/50000)⟩⟩, ⟨.polynomial 1, [20, 697, 687], ⟨areaIndex (2,3,4), true, (231367/500000)⟩⟩, ⟨.polynomial 41, [65, 76, 26], ⟨areaIndex (2,4,1), true, (642051/1000000)⟩⟩, ⟨.polynomial 103, [699, 60, 30], ⟨areaIndex (2,4,8), true, (91671/200000)⟩⟩, ⟨.polynomial 79, [67, 694, 32], ⟨areaIndex (2,4,9), true, (523177/1000000)⟩⟩, ⟨.polynomial 109, [45, 686, 29], ⟨areaIndex (3,4,1), true, (735037/1000000)⟩⟩, ⟨.polynomial 104, [692, 75, 35], ⟨areaIndex (3,4,6), true, (202979/500000)⟩⟩, ⟨.polynomial 80, [693, 68, 20], ⟨areaIndex (3,4,9), true, (52901/125000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (3,4,9), true, (52901/125000)⟩, ⟨areaIndex (3,4,6), true, (202979/500000)⟩, ⟨areaIndex (3,4,1), true, (735037/1000000)⟩, ⟨areaIndex (2,4,9), true, (523177/1000000)⟩, ⟨areaIndex (2,4,8), true, (91671/200000)⟩, ⟨areaIndex (2,4,1), true, (642051/1000000)⟩, ⟨areaIndex (2,3,4), true, (231367/500000)⟩, ⟨areaIndex (0,7,8), false, (23531/50000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 81, [83, 689, 31], ⟨areaIndex (3,5,1), true, (17161/31250)⟩⟩, ⟨.polynomial 3, [13, 711, 717, 712, 8], ⟨areaIndex (0,4,6), true, (173701/1000000)⟩⟩, ⟨.polynomial 44, [8, 1, 44, 699, 661], ⟨areaIndex (2,3,5), true, (433799/1000000)⟩⟩, ⟨.polynomial 45, [9, 692, 45, 4, 662], ⟨areaIndex (2,3,6), true, (258453/1000000)⟩⟩, ⟨.polynomial 46, [15, 701, 723, 10, 677], ⟨areaIndex (2,4,5), true, (2777/10000)⟩⟩, ⟨.polynomial 48, [17, 698, 721, 699, 678], ⟨areaIndex (4,7,8), true, (24349/250000)⟩⟩, ⟨.polynomial 49, [4, 0, 722, 43, 14], ⟨areaIndex (0,4,7), true, (37019/200000)⟩⟩, ⟨.polynomial 83, [711, 7, 10, 701, 48], ⟨areaIndex (4,7,9), true, (1351/10000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (4,7,9), true, (1351/10000)⟩, ⟨areaIndex (0,4,7), true, (37019/200000)⟩, ⟨areaIndex (4,7,8), true, (24349/250000)⟩, ⟨areaIndex (2,4,5), true, (2777/10000)⟩, ⟨areaIndex (2,3,6), true, (258453/1000000)⟩, ⟨areaIndex (2,3,5), true, (433799/1000000)⟩, ⟨areaIndex (0,4,6), true, (173701/1000000)⟩, ⟨areaIndex (3,5,1), true, (17161/31250)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 112, [734, 697, 26, 50, 46], ⟨areaIndex (0,3,1), true, (147423/1000000)⟩⟩, ⟨.polynomial 97, [735, 28, 721, 26, 90], ⟨areaIndex (2,1,9), true, (34373/200000)⟩⟩, ⟨.polynomial 10, [1, 95, 722, 12, 666], ⟨areaIndex (0,4,1), true, (15683/125000)⟩⟩, ⟨.polynomial 119, [2, 691, 723, 10, 667], ⟨areaIndex (0,5,1), true, (46943/500000)⟩⟩, ⟨.polynomial 120, [677, 632, 54, 699, 14], ⟨areaIndex (2,5,1), false, (391903/500000)⟩⟩, ⟨.polynomial 53, [55, 98, 3, 15, 678], ⟨areaIndex (3,1,9), true, (103917/500000)⟩⟩, ⟨.polynomial 54, [16, 694, 0, 701, 634], ⟨areaIndex (4,1,9), true, (32603/250000)⟩⟩, ⟨.polynomial 121, [13, 704, 33, 16, 30], ⟨areaIndex (0,3,6), true, (72927/500000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,3,6), true, (72927/500000)⟩, ⟨areaIndex (4,1,9), true, (32603/250000)⟩, ⟨areaIndex (3,1,9), true, (103917/500000)⟩, ⟨areaIndex (2,5,1), false, (391903/500000)⟩, ⟨areaIndex (0,5,1), true, (46943/500000)⟩, ⟨areaIndex (0,4,1), true, (15683/125000)⟩, ⟨areaIndex (2,1,9), true, (34373/200000)⟩, ⟨areaIndex (0,3,1), true, (147423/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 11, [78, 710, 75, 720, 45], ⟨areaIndex (2,3,7), true, (56829/200000)⟩⟩, ⟨.polynomial 56, [14, 15, 719, 27, 13, 736, 693], ⟨areaIndex (3,5,6), true, (66597/250000)⟩⟩, ⟨.polynomial 122, [17, 729, 38, 2, 708, 36, 40], ⟨areaIndex (0,5,6), true, (33529/200000)⟩⟩, ⟨.polynomial 58, [61, 730, 708, 81, 15, 33, 28], ⟨areaIndex (2,1,6), true, (200409/1000000)⟩⟩, ⟨.polynomial 85, [35, 29, 22, 731, 709, 13, 21], ⟨areaIndex (0,1,7), false, (311367/1000000)⟩⟩, ⟨.polynomial 59, [27, 733, 23, 87, 63, 100, 686], ⟨areaIndex (0,3,9), true, (312471/1000000)⟩⟩, ⟨.polynomial 15, [719, 734, 709, 0, 24, 65, 642], ⟨areaIndex (0,4,9), true, (20569/100000)⟩⟩, ⟨.polynomial 98, [14, 94, 712, 34, 41, 29, 688], ⟨areaIndex (0,3,6), true, (5893/40000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,3,6), true, (5893/40000)⟩, ⟨areaIndex (0,4,9), true, (20569/100000)⟩, ⟨areaIndex (0,3,9), true, (312471/1000000)⟩, ⟨areaIndex (0,1,7), false, (311367/1000000)⟩, ⟨areaIndex (2,1,6), true, (200409/1000000)⟩, ⟨areaIndex (0,5,6), true, (33529/200000)⟩, ⟨areaIndex (3,5,6), true, (66597/250000)⟩, ⟨areaIndex (2,3,7), true, (56829/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 16, [0, 728, 735, 30, 83, 95, 700], ⟨areaIndex (3,6,7), true, (44053/200000)⟩⟩, ⟨.polynomial 123, [6, 729, 736, 20, 49, 96, 701], ⟨areaIndex (5,6,7), true, (140221/1000000)⟩⟩, ⟨.polynomial 99, [44, 730, 737, 31, 40, 97, 702], ⟨areaIndex (1,6,7), true, (135191/1000000)⟩⟩, ⟨.polynomial 60, [738, 31, 83, 98, 737, 731, 703], ⟨areaIndex (6,7,8), true, (189271/1000000)⟩⟩, ⟨.polynomial 61, [725, 90, 747, 11, 88, 732, 701], ⟨areaIndex (2,5,7), true, (65611/250000)⟩⟩, ⟨.polynomial 116, [99, 20, 740, 71, 91, 718, 51], ⟨areaIndex (0,2,6), true, (95941/500000)⟩⟩, ⟨.polynomial 124, [67, 21, 741, 32, 23, 719, 52], ⟨areaIndex (0,4,6), true, (179991/1000000)⟩⟩, ⟨.polynomial 62, [5, 22, 742, 30, 55, 720, 53], ⟨areaIndex (0,5,6), true, (85063/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,5,6), true, (85063/500000)⟩, ⟨areaIndex (0,4,6), true, (179991/1000000)⟩, ⟨areaIndex (0,2,6), true, (95941/500000)⟩, ⟨areaIndex (2,5,7), true, (65611/250000)⟩, ⟨areaIndex (6,7,8), true, (189271/1000000)⟩, ⟨areaIndex (1,6,7), true, (135191/1000000)⟩, ⟨areaIndex (5,6,7), true, (140221/1000000)⟩, ⟨areaIndex (3,6,7), true, (44053/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 63, [27, 721, 65, 74, 734, 34, 652], ⟨areaIndex (2,4,6), true, (111963/500000)⟩⟩, ⟨.polynomial 64, [735, 78, 7, 75, 4, 722, 653], ⟨areaIndex (2,6,7), true, (88639/500000)⟩⟩, ⟨.polynomial 65, [714, 728, 19, 724, 719, 79, 74], ⟨areaIndex (3,7,9), true, (53699/250000)⟩⟩, ⟨.polynomial 117, [77, 72, 724, 739, 15, 729, 69], ⟨areaIndex (4,1,7), true, (98439/500000)⟩⟩, ⟨.polynomial 90, [39, 747, 13, 2, 102, 73, 712], ⟨areaIndex (6,7,9), true, (152831/1000000)⟩⟩, ⟨.polynomial 67, [763, 0, 27, 748, 749, 3, 50], ⟨areaIndex (0,2,9), true, (217101/1000000)⟩⟩, ⟨.polynomial 91, [102, 32, 44, 94, 49, 726, 711], ⟨areaIndex (2,7,8), true, (7101/25000)⟩⟩, ⟨.polynomial 108, [50, 712, 45], ⟨areaIndex (0,2,3), true, (38469/200000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (0,2,3), true, (38469/200000)⟩, ⟨areaIndex (2,7,8), true, (7101/25000)⟩, ⟨areaIndex (0,2,9), true, (217101/1000000)⟩, ⟨areaIndex (6,7,9), true, (152831/1000000)⟩, ⟨areaIndex (4,1,7), true, (98439/500000)⟩, ⟨areaIndex (3,7,9), true, (53699/250000)⟩, ⟨areaIndex (2,6,7), true, (88639/500000)⟩, ⟨areaIndex (2,4,6), true, (111963/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 68, [10, 9, 7], ⟨areaIndex (0,2,4), true, (595799/1000000)⟩⟩, ⟨.polynomial 24, [11, 9, 743], ⟨areaIndex (0,2,5), true, (14219/31250)⟩⟩, ⟨.polynomial 69, [12, 753, 8], ⟨areaIndex (0,2,7), true, (5777/12500)⟩⟩, ⟨.polynomial 125, [19, 12, 44], ⟨areaIndex (0,3,4), true, (366637/500000)⟩⟩, ⟨.polynomial 25, [717, 37, 738], ⟨areaIndex (0,3,7), false, (112247/200000)⟩⟩, ⟨.polynomial 70, [21, 13, 27], ⟨areaIndex (0,3,5), true, (583839/1000000)⟩⟩, ⟨.polynomial 26, [22, 757, 21], ⟨areaIndex (0,3,7), true, (46059/100000)⟩⟩, ⟨.polynomial 113, [16, 63, 98], ⟨areaIndex (0,4,9), false, (793087/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,4,9), false, (793087/1000000)⟩, ⟨areaIndex (0,3,7), true, (46059/100000)⟩, ⟨areaIndex (0,3,5), true, (583839/1000000)⟩, ⟨areaIndex (0,3,7), false, (112247/200000)⟩, ⟨areaIndex (0,3,4), true, (366637/500000)⟩, ⟨areaIndex (0,2,7), true, (5777/12500)⟩, ⟨areaIndex (0,2,5), true, (14219/31250)⟩, ⟨areaIndex (0,2,4), true, (595799/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 72, [759, 758, 20], ⟨areaIndex (0,7,8), true, (375271/1000000)⟩⟩, ⟨.polynomial 28, [32, 753, 743], ⟨areaIndex (2,3,4), true, (94029/200000)⟩⟩, ⟨.polynomial 118, [84, 88, 739], ⟨areaIndex (2,3,1), false, (320077/500000)⟩⟩, ⟨.polynomial 73, [18, 31, 83], ⟨areaIndex (2,4,1), true, (165127/250000)⟩⟩, ⟨.polynomial 74, [19, 750, 88], ⟨areaIndex (2,4,9), true, (531063/1000000)⟩⟩, ⟨.polynomial 29, [755, 33, 84], ⟨areaIndex (2,5,1), true, (123761/250000)⟩⟩, ⟨.polynomial 114, [55, 743, 86], ⟨areaIndex (3,4,1), true, (735131/1000000)⟩⟩, ⟨.polynomial 102, [749, 30, 92], ⟨areaIndex (3,4,6), true, (418627/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (3,4,6), true, (418627/1000000)⟩, ⟨areaIndex (3,4,1), true, (735131/1000000)⟩, ⟨areaIndex (2,5,1), true, (123761/250000)⟩, ⟨areaIndex (2,4,9), true, (531063/1000000)⟩, ⟨areaIndex (2,4,1), true, (165127/250000)⟩, ⟨areaIndex (2,3,1), false, (320077/500000)⟩, ⟨areaIndex (2,3,4), true, (94029/200000)⟩, ⟨areaIndex (0,7,8), true, (375271/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 30, [750, 21, 48], ⟨areaIndex (3,4,9), true, (27681/62500)⟩⟩, ⟨.polynomial 75, [39, 746, 88], ⟨areaIndex (3,5,1), true, (561023/1000000)⟩⟩, ⟨.polynomial 31, [747, 33, 31], ⟨areaIndex (3,1,7), true, (56057/125000)⟩⟩, ⟨.polynomial 126, [55, 736], ⟨areaIndex (0,3,6), true, (37239/250000)⟩⟩, ⟨.polynomial 32, [10], ⟨areaIndex (2,3,1), true, (94029/200000)⟩⟩, ⟨.polynomial 32, [10], ⟨areaIndex (2,3,4), false, (320077/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨areaIndex (3,4,5), false, (438977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [739, 30, 32, 33, 789, 728], ⟨areaIndex (2,1,6), false, (13329/40000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,1,6), false, (13329/40000)⟩, ⟨areaIndex (3,4,5), false, (438977/1000000)⟩, ⟨areaIndex (2,3,4), false, (320077/500000)⟩, ⟨areaIndex (2,3,1), true, (94029/200000)⟩, ⟨areaIndex (0,3,6), true, (37239/250000)⟩, ⟨areaIndex (3,1,7), true, (56057/125000)⟩, ⟨areaIndex (3,5,1), true, (561023/1000000)⟩, ⟨areaIndex (3,4,9), true, (27681/62500)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [89, 30, 775, 34, 41, 11, 56], ⟨areaIndex (4,6,9), true, (224019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,1, false⟩, [90, 31, 776, 35, 53, 11, 85], ⟨areaIndex (5,1,6), true, (104849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,4, true⟩, [739, 10, 35, 6, 739], ⟨areaIndex (3,4,6), false, (510383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [740, 761, 60, 20, 783, 760], ⟨areaIndex (4,7,8), true, (48703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [23, 43, 779, 8, 745, 91], ⟨areaIndex (2,3,6), false, (187877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [24, 44, 780, 9, 58, 14, 33], ⟨areaIndex (4,1,6), true, (245443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [740, 2, 21, 63, 740], ⟨areaIndex (0,4,7), false, (35039/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [741, 3, 22, 64, 31, 21, 777], ⟨areaIndex (2,3,7), true, (293811/1000000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (2,3,7), true, (293811/1000000)⟩, ⟨areaIndex (0,4,7), false, (35039/125000)⟩, ⟨areaIndex (4,1,6), true, (245443/1000000)⟩, ⟨areaIndex (2,3,6), false, (187877/500000)⟩, ⟨areaIndex (4,7,8), true, (48703/500000)⟩, ⟨areaIndex (3,4,6), false, (510383/1000000)⟩, ⟨areaIndex (5,1,6), true, (104849/500000)⟩, ⟨areaIndex (4,6,9), true, (224019/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [10, 766, 776, 0, 749, 748], ⟨areaIndex (0,2,7), false, (276241/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [11, 767, 777, 1, 32, 29], ⟨areaIndex (0,4,7), true, (48271/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [12, 768, 778, 2, 32, 28, 793], ⟨areaIndex (0,5,7), true, (264907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [13, 769, 779, 3, 14, 734], ⟨areaIndex (3,1,7), false, (553523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [14, 770, 780, 4, 24, 21], ⟨areaIndex (4,1,7), true, (40551/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [15, 771, 781, 5, 24, 20], ⟨areaIndex (4,7,9), true, (70747/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [16, 772, 782, 6, 24, 20, 765], ⟨areaIndex (5,1,7), true, (241043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [17, 773, 783, 7, 69, 65, 64], ⟨areaIndex (1,7,9), true, (147681/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (1,7,9), true, (147681/1000000)⟩, ⟨areaIndex (5,1,7), true, (241043/1000000)⟩, ⟨areaIndex (4,7,9), true, (70747/500000)⟩, ⟨areaIndex (4,1,7), true, (40551/200000)⟩, ⟨areaIndex (3,1,7), false, (553523/1000000)⟩, ⟨areaIndex (0,5,7), true, (264907/1000000)⟩, ⟨areaIndex (0,4,7), true, (48271/250000)⟩, ⟨areaIndex (0,2,7), false, (276241/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [743, 15, 778, 47, 806, 69, 792], ⟨areaIndex (0,1,6), true, (24111/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [68, 15, 61, 783, 785, 767, 4], ⟨areaIndex (4,6,7), true, (53011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [19, 768, 772, 776, 21, 30, 28], ⟨areaIndex (2,1,7), true, (515749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [742, 13, 772, 27, 754, 35, 795], ⟨areaIndex (0,6,9), false, (389129/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [743, 14, 773, 28, 23, 32], ⟨areaIndex (2,1,6), true, (25217/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [744, 15, 774, 29, 744], ⟨areaIndex (4,1,6), false, (91217/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [19, 4, 61, 780, 77, 75, 5], ⟨areaIndex (0,1,7), true, (119557/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [11, 60, 62, 776, 784, 774, 773], ⟨areaIndex (4,5,6), true, (150567/1000000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (4,5,6), true, (150567/1000000)⟩, ⟨areaIndex (0,1,7), true, (119557/1000000)⟩, ⟨areaIndex (4,1,6), false, (91217/250000)⟩, ⟨areaIndex (2,1,6), true, (25217/125000)⟩, ⟨areaIndex (0,6,9), false, (389129/1000000)⟩, ⟨areaIndex (2,1,7), true, (515749/1000000)⟩, ⟨areaIndex (4,6,7), true, (53011/500000)⟩, ⟨areaIndex (0,1,6), true, (24111/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 115, [28, 57, 32], ⟨areaIndex (0,3,4), true, (373787/500000)⟩⟩, ⟨.polynomial 39, [762, 15, 783], ⟨areaIndex (0,3,7), false, (276623/500000)⟩⟩, ⟨.polynomial 94, [30, 58, 72], ⟨areaIndex (0,3,5), true, (58547/100000)⟩⟩, ⟨.polynomial 78, [31, 802, 66], ⟨areaIndex (0,3,7), true, (462221/1000000)⟩⟩, ⟨.polynomial 78, [2, 803, 67], ⟨areaIndex (0,3,6), false, (239981/1000000)⟩⟩, ⟨.polynomial 1, [21, 797, 787], ⟨areaIndex (2,3,4), true, (479811/1000000)⟩⟩, ⟨.polynomial 41, [61, 9, 24], ⟨areaIndex (2,4,1), true, (134221/200000)⟩⟩, ⟨.polynomial 103, [799, 56, 27], ⟨areaIndex (2,4,8), true, (237223/500000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (2,4,8), true, (237223/500000)⟩, ⟨areaIndex (2,4,1), true, (134221/200000)⟩, ⟨areaIndex (2,3,4), true, (479811/1000000)⟩, ⟨areaIndex (0,3,6), false, (239981/1000000)⟩, ⟨areaIndex (0,3,7), true, (462221/1000000)⟩, ⟨areaIndex (0,3,5), true, (58547/100000)⟩, ⟨areaIndex (0,3,7), false, (276623/500000)⟩, ⟨areaIndex (0,3,4), true, (373787/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 79, [63, 794, 31], ⟨areaIndex (2,4,9), true, (108189/200000)⟩⟩, ⟨.polynomial 127, [799, 12, 31], ⟨areaIndex (2,5,1), true, (252217/500000)⟩⟩, ⟨.polynomial 109, [42, 787, 28], ⟨areaIndex (3,4,1), true, (75707/100000)⟩⟩, ⟨.polynomial 104, [793, 74, 17], ⟨areaIndex (3,4,6), true, (419287/1000000)⟩⟩, ⟨.polynomial 80, [794, 65, 22], ⟨areaIndex (3,4,9), true, (44929/100000)⟩⟩, ⟨.polynomial 81, [83, 790, 35], ⟨areaIndex (3,5,1), true, (284543/500000)⟩⟩, ⟨.polynomial 45, [8, 791, 41, 2, 761], ⟨areaIndex (2,3,6), true, (68953/250000)⟩⟩, ⟨.polynomial 46, [62, 800, 822, 9, 776], ⟨areaIndex (2,4,5), true, (289897/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (2,4,5), true, (289897/1000000)⟩, ⟨areaIndex (2,3,6), true, (68953/250000)⟩, ⟨areaIndex (3,5,1), true, (284543/500000)⟩, ⟨areaIndex (3,4,9), true, (44929/100000)⟩, ⟨areaIndex (3,4,6), true, (419287/1000000)⟩, ⟨areaIndex (3,4,1), true, (75707/100000)⟩, ⟨areaIndex (2,5,1), true, (252217/500000)⟩, ⟨areaIndex (2,4,9), true, (108189/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 6, [63, 798, 15, 808, 42], ⟨areaIndex (0,4,7), true, (195161/1000000)⟩⟩, ⟨.polynomial 48, [0, 798, 821, 799, 778], ⟨areaIndex (4,7,8), true, (98521/1000000)⟩⟩, ⟨.polynomial 83, [810, 5, 9, 800, 44], ⟨areaIndex (4,7,9), true, (71929/500000)⟩⟩, ⟨.polynomial 128, [804, 92, 8, 792, 765], ⟨areaIndex (4,5,1), true, (25447/200000)⟩⟩, ⟨.polynomial 112, [834, 797, 27, 47, 44], ⟨areaIndex (0,3,1), true, (162027/1000000)⟩⟩, ⟨.polynomial 97, [835, 29, 821, 26, 88], ⟨areaIndex (2,1,9), true, (39631/200000)⟩⟩, ⟨.polynomial 10, [1, 95, 822, 11, 766], ⟨areaIndex (0,4,1), true, (132663/1000000)⟩⟩, ⟨.polynomial 119, [2, 791, 823, 9, 767], ⟨areaIndex (0,5,1), true, (98541/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (0,5,1), true, (98541/1000000)⟩, ⟨areaIndex (0,4,1), true, (132663/1000000)⟩, ⟨areaIndex (2,1,9), true, (39631/200000)⟩, ⟨areaIndex (0,3,1), true, (162027/1000000)⟩, ⟨areaIndex (4,5,1), true, (25447/200000)⟩, ⟨areaIndex (4,7,9), true, (71929/500000)⟩, ⟨areaIndex (4,7,8), true, (98521/1000000)⟩, ⟨areaIndex (0,4,7), true, (195161/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 120, [777, 732, 51, 4, 13], ⟨areaIndex (2,5,1), false, (755721/1000000)⟩⟩, ⟨.polynomial 53, [52, 98, 3, 14, 778], ⟨areaIndex (3,1,9), true, (60277/250000)⟩⟩, ⟨.polynomial 54, [15, 794, 0, 6, 734], ⟨areaIndex (4,1,9), true, (701/5000)⟩⟩, ⟨.polynomial 121, [84, 804, 34, 15, 29], ⟨areaIndex (0,3,6), true, (31341/200000)⟩⟩, ⟨.polynomial 11, [73, 810, 24, 820, 45], ⟨areaIndex (2,3,7), true, (76671/250000)⟩⟩, ⟨.polynomial 122, [15, 828, 38, 1, 807, 36, 41], ⟨areaIndex (0,5,6), true, (180059/1000000)⟩⟩, ⟨.polynomial 58, [57, 829, 807, 75, 15, 31, 28], ⟨areaIndex (2,1,6), true, (108161/500000)⟩⟩, ⟨.polynomial 85, [20, 830, 808, 14, 19, 32, 29], ⟨areaIndex (4,1,6), true, (250677/1000000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (4,1,6), true, (250677/1000000)⟩, ⟨areaIndex (2,1,6), true, (108161/500000)⟩, ⟨areaIndex (0,5,6), true, (180059/1000000)⟩, ⟨areaIndex (2,3,7), true, (76671/250000)⟩, ⟨areaIndex (0,3,6), true, (31341/200000)⟩, ⟨areaIndex (4,1,9), true, (701/5000)⟩, ⟨areaIndex (3,1,9), true, (60277/250000)⟩, ⟨areaIndex (2,5,1), false, (755721/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 59, [26, 832, 21, 82, 59, 97, 785], ⟨areaIndex (0,3,9), true, (348761/1000000)⟩⟩, ⟨.polynomial 98, [12, 88, 810, 80, 40, 27, 786], ⟨areaIndex (0,3,6), true, (78703/500000)⟩⟩, ⟨.polynomial 16, [0, 826, 833, 28, 30, 89, 798], ⟨areaIndex (3,6,7), true, (23589/100000)⟩⟩, ⟨.polynomial 123, [5, 827, 834, 19, 48, 90, 799], ⟨areaIndex (5,6,7), true, (2333/15625)⟩⟩, ⟨.polynomial 99, [43, 828, 835, 29, 37, 91, 800], ⟨areaIndex (1,6,7), true, (35563/250000)⟩⟩, ⟨.polynomial 60, [836, 29, 76, 92, 835, 829, 801], ⟨areaIndex (6,7,8), true, (49567/250000)⟩⟩, ⟨.polynomial 129, [47, 23, 67, 828, 816, 7, 746], ⟨areaIndex (2,6,7), true, (44489/250000)⟩⟩, ⟨.polynomial 61, [824, 84, 846, 10, 36, 831, 800], ⟨areaIndex (2,5,7), true, (55441/200000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (2,5,7), true, (55441/200000)⟩, ⟨areaIndex (2,6,7), true, (44489/250000)⟩, ⟨areaIndex (6,7,8), true, (49567/250000)⟩, ⟨areaIndex (1,6,7), true, (35563/250000)⟩, ⟨areaIndex (5,6,7), true, (2333/15625)⟩, ⟨areaIndex (3,6,7), true, (23589/100000)⟩, ⟨areaIndex (0,3,6), true, (78703/500000)⟩, ⟨areaIndex (0,3,9), true, (348761/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 116, [1, 19, 839, 67, 85, 817, 52], ⟨areaIndex (0,2,6), true, (52183/250000)⟩⟩, ⟨.polynomial 124, [47, 20, 840, 30, 24, 818, 53], ⟨areaIndex (0,4,6), true, (191023/1000000)⟩⟩, ⟨.polynomial 63, [26, 819, 42, 69, 832, 31, 750], ⟨areaIndex (2,4,6), true, (116613/500000)⟩⟩, ⟨.polynomial 64, [833, 72, 7, 70, 3, 820, 751], ⟨areaIndex (2,6,7), true, (190963/1000000)⟩⟩, ⟨.polynomial 117, [71, 50, 821, 836, 13, 826, 63], ⟨areaIndex (4,1,7), true, (209213/1000000)⟩⟩, ⟨.polynomial 130, [2, 21, 3, 35, 4, 25, 809], ⟨areaIndex (5,1,6), true, (211447/1000000)⟩⟩, ⟨.polynomial 21, [45, 814, 33, 22, 13, 26, 754], ⟨areaIndex (0,4,9), true, (219379/1000000)⟩⟩, ⟨.polynomial 131, [6, 42, 32], ⟨areaIndex (0,2,3), true, (244563/1000000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (0,2,3), true, (244563/1000000)⟩, ⟨areaIndex (0,4,9), true, (219379/1000000)⟩, ⟨areaIndex (5,1,6), true, (211447/1000000)⟩, ⟨areaIndex (4,1,7), true, (209213/1000000)⟩, ⟨areaIndex (2,6,7), true, (190963/1000000)⟩, ⟨areaIndex (2,4,6), true, (116613/500000)⟩, ⟨areaIndex (0,4,6), true, (191023/1000000)⟩, ⟨areaIndex (0,2,6), true, (52183/250000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 68, [7, 6, 5], ⟨areaIndex (0,2,4), true, (632981/1000000)⟩⟩, ⟨.polynomial 68, [813, 7, 6], ⟨areaIndex (0,2,6), false, (265751/1000000)⟩⟩, ⟨.polynomial 69, [9, 849, 6], ⟨areaIndex (0,2,7), true, (98539/200000)⟩⟩, ⟨.polynomial 132, [1, 55, 837], ⟨areaIndex (0,2,9), false, (14047/25000)⟩⟩, ⟨.polynomial 125, [18, 10, 40], ⟨areaIndex (0,3,4), true, (191929/250000)⟩⟩, ⟨.polynomial 25, [814, 36, 835], ⟨areaIndex (0,3,7), false, (551169/1000000)⟩⟩, ⟨.polynomial 26, [20, 853, 19], ⟨areaIndex (0,3,7), true, (60787/125000)⟩⟩, ⟨.polynomial 72, [854, 853, 17], ⟨areaIndex (0,7,8), true, (96067/250000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (0,7,8), true, (96067/250000)⟩, ⟨areaIndex (0,3,7), true, (60787/125000)⟩, ⟨areaIndex (0,3,7), false, (551169/1000000)⟩, ⟨areaIndex (0,3,4), true, (191929/250000)⟩, ⟨areaIndex (0,2,9), false, (14047/25000)⟩, ⟨areaIndex (0,2,7), true, (98539/200000)⟩, ⟨areaIndex (0,2,6), false, (265751/1000000)⟩, ⟨areaIndex (0,2,4), true, (632981/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 28, [27, 848, 838], ⟨areaIndex (2,3,4), true, (123171/250000)⟩⟩, ⟨.polynomial 118, [76, 81, 834], ⟨areaIndex (2,3,1), false, (615979/1000000)⟩⟩, ⟨.polynomial 73, [15, 27, 26], ⟨areaIndex (2,4,1), true, (28009/40000)⟩⟩, ⟨.polynomial 74, [16, 845, 82], ⟨areaIndex (2,4,9), true, (110049/200000)⟩⟩, ⟨.polynomial 29, [850, 29, 14], ⟨areaIndex (2,5,1), true, (520769/1000000)⟩⟩, ⟨.polynomial 114, [49, 838, 29], ⟨areaIndex (3,4,1), true, (190741/250000)⟩⟩, ⟨.polynomial 102, [844, 27, 68], ⟨areaIndex (3,4,6), true, (13591/31250)⟩⟩, ⟨.polynomial 31, [840, 28, 26], ⟨areaIndex (3,1,7), true, (235571/500000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (3,1,7), true, (235571/500000)⟩, ⟨areaIndex (3,4,6), true, (13591/31250)⟩, ⟨areaIndex (3,4,1), true, (190741/250000)⟩, ⟨areaIndex (2,5,1), true, (520769/1000000)⟩, ⟨areaIndex (2,4,9), true, (110049/200000)⟩, ⟨areaIndex (2,4,1), true, (28009/40000)⟩, ⟨areaIndex (2,3,1), false, (615979/1000000)⟩, ⟨areaIndex (2,3,4), true, (123171/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 126, [49, 829], ⟨areaIndex (0,3,6), true, (1987/12500)⟩⟩, ⟨.polynomial 133, [15, 84], ⟨areaIndex (0,2,3), false, (420031/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨areaIndex (2,3,1), true, (123171/250000)⟩⟩, ⟨.polynomial 32, [9], ⟨areaIndex (2,3,4), false, (615979/1000000)⟩⟩, ⟨.polynomial 33, [48], ⟨areaIndex (3,4,1), false, (174553/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [833, 26, 27, 28, 883, 822], ⟨areaIndex (2,1,6), false, (9567/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,7, false⟩, [834, 27, 28, 29, 19, 862], ⟨areaIndex (2,6,7), true, (48667/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [835, 28, 29, 30, 47, 10, 51], ⟨areaIndex (5,1,6), true, (14007/62500)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (5,1,6), true, (14007/62500)⟩, ⟨areaIndex (2,6,7), true, (48667/250000)⟩, ⟨areaIndex (2,1,6), false, (9567/31250)⟩, ⟨areaIndex (3,4,1), false, (174553/200000)⟩, ⟨areaIndex (2,3,4), false, (615979/1000000)⟩, ⟨areaIndex (2,3,1), true, (123171/250000)⟩, ⟨areaIndex (0,2,3), false, (420031/1000000)⟩, ⟨areaIndex (0,3,6), true, (1987/12500)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [87, 1, 871, 31, 25, 12, 53], ⟨areaIndex (4,6,9), true, (1911/8000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [834, 10, 31, 8, 834], ⟨areaIndex (0,3,6), false, (42679/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,4, true⟩, [835, 11, 32, 9, 835], ⟨areaIndex (3,4,6), false, (489347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [836, 857, 58, 20, 836], ⟨areaIndex (0,4,7), false, (130017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [22, 41, 875, 11, 53, 14, 31], ⟨areaIndex (4,1,6), true, (65273/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [835, 59, 21, 60, 29, 20, 871], ⟨areaIndex (2,3,7), true, (158399/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [10, 860, 870, 0, 12, 842], ⟨areaIndex (0,2,7), false, (109013/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [11, 861, 871, 1, 30, 26], ⟨areaIndex (0,4,7), true, (52869/250000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (0,4,7), true, (52869/250000)⟩, ⟨areaIndex (0,2,7), false, (109013/200000)⟩, ⟨areaIndex (2,3,7), true, (158399/500000)⟩, ⟨areaIndex (4,1,6), true, (65273/250000)⟩, ⟨areaIndex (0,4,7), false, (130017/500000)⟩, ⟨areaIndex (3,4,6), false, (489347/1000000)⟩, ⟨areaIndex (0,3,6), false, (42679/200000)⟩, ⟨areaIndex (4,6,9), true, (1911/8000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [12, 862, 872, 2, 13, 11], ⟨areaIndex (3,1,7), false, (267421/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [13, 863, 873, 3, 22, 19], ⟨areaIndex (4,1,7), true, (220911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [833, 9, 868, 39, 896, 59, 882], ⟨areaIndex (0,1,6), true, (12151/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [58, 11, 52, 873, 875, 857, 1], ⟨areaIndex (4,6,7), true, (5437/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [15, 7, 861, 21, 31, 63], ⟨areaIndex (0,3,6), true, (81273/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [16, 8, 862, 22, 16], ⟨areaIndex (4,1,6), false, (344853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [17, 4, 22, 868, 29, 19], ⟨areaIndex (2,3,7), true, (318463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, true⟩, [12, 3, 52, 869, 848, 13], ⟨areaIndex (0,3,7), false, (533861/1000000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (0,3,7), false, (533861/1000000)⟩, ⟨areaIndex (2,3,7), true, (318463/1000000)⟩, ⟨areaIndex (4,1,6), false, (344853/1000000)⟩, ⟨areaIndex (0,3,6), true, (81273/500000)⟩, ⟨areaIndex (4,6,7), true, (5437/50000)⟩, ⟨areaIndex (0,1,6), true, (12151/125000)⟩, ⟨areaIndex (4,1,7), true, (220911/1000000)⟩, ⟨areaIndex (3,1,7), false, (267421/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [13, 4, 53, 870, 865, 2], ⟨areaIndex (1,6,7), false, (182017/1000000)⟩⟩, ⟨.polynomial 38, [48, 888, 18], ⟨areaIndex (0,2,7), true, (1241/2500)⟩⟩, ⟨.polynomial 38, [11, 889, 19], ⟨areaIndex (0,2,6), false, (257397/1000000)⟩⟩, ⟨.polynomial 115, [852, 6, 28], ⟨areaIndex (0,4,6), false, (15117/62500)⟩⟩, ⟨.polynomial 39, [37, 12, 874], ⟨areaIndex (0,3,4), true, (197693/250000)⟩⟩, ⟨.polynomial 78, [8, 892, 58], ⟨areaIndex (0,3,7), true, (122859/250000)⟩⟩, ⟨.polynomial 78, [6, 9, 893], ⟨areaIndex (3,6,7), false, (55663/200000)⟩⟩, ⟨.polynomial 1, [8, 887, 877], ⟨areaIndex (2,3,4), true, (504463/1000000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (2,3,4), true, (504463/1000000)⟩, ⟨areaIndex (3,6,7), false, (55663/200000)⟩, ⟨areaIndex (0,3,7), true, (122859/250000)⟩, ⟨areaIndex (0,3,4), true, (197693/250000)⟩, ⟨areaIndex (0,4,6), false, (15117/62500)⟩, ⟨areaIndex (0,2,6), false, (257397/1000000)⟩, ⟨areaIndex (0,2,7), true, (1241/2500)⟩, ⟨areaIndex (1,6,7), false, (182017/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 109, [33, 873, 19], ⟨areaIndex (3,4,1), true, (197251/250000)⟩⟩, ⟨.polynomial 104, [879, 62, 13], ⟨areaIndex (3,4,6), true, (43763/100000)⟩⟩, ⟨.polynomial 110, [49, 898, 912, 51, 46], ⟨areaIndex (0,4,1), true, (141079/1000000)⟩⟩, ⟨.polynomial 134, [6, 898, 14, 19, 11], ⟨areaIndex (0,4,6), true, (202143/1000000)⟩⟩, ⟨.polynomial 135, [1, 899, 20, 17, 8], ⟨areaIndex (0,1,7), true, (34809/250000)⟩⟩, ⟨.polynomial 45, [5, 878, 34, 3, 32], ⟨areaIndex (2,3,6), true, (188/625)⟩⟩, ⟨.polynomial 6, [53, 884, 9, 894, 26], ⟨areaIndex (2,3,4), true, (254599/500000)⟩⟩, ⟨.polynomial 128, [888, 76, 6, 876, 849], ⟨areaIndex (4,5,1), true, (134027/1000000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (4,5,1), true, (134027/1000000)⟩, ⟨areaIndex (2,3,4), true, (254599/500000)⟩, ⟨areaIndex (2,3,6), true, (188/625)⟩, ⟨areaIndex (0,1,7), true, (34809/250000)⟩, ⟨areaIndex (0,4,6), true, (202143/1000000)⟩, ⟨areaIndex (0,4,1), true, (141079/1000000)⟩, ⟨areaIndex (3,4,6), true, (43763/100000)⟩, ⟨areaIndex (3,4,1), true, (197251/250000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 112, [918, 881, 21, 37, 34], ⟨areaIndex (0,3,1), true, (18469/100000)⟩⟩, ⟨.polynomial 121, [5, 882, 22, 7, 19], ⟨areaIndex (0,3,6), true, (88937/500000)⟩⟩, ⟨.polynomial 136, [0, 22, 905, 8, 11], ⟨areaIndex (0,4,6), true, (53933/250000)⟩⟩, ⟨.polynomial 136, [1, 23, 906, 9, 15], ⟨areaIndex (3,6,7), true, (248237/1000000)⟩⟩, ⟨.polynomial 137, [25, 0, 907, 885, 19], ⟨areaIndex (0,3,6), true, (18009/100000)⟩⟩, ⟨.polynomial 138, [15, 25, 908, 891, 14], ⟨areaIndex (0,4,7), true, (55771/250000)⟩⟩, ⟨.polynomial 58, [43, 909, 887, 20, 8, 9, 22], ⟨areaIndex (2,1,6), true, (3918/15625)⟩⟩, ⟨.polynomial 16, [2, 903, 910, 8, 17, 68, 16], ⟨areaIndex (0,2,4), true, (160537/250000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (0,2,4), true, (160537/250000)⟩, ⟨areaIndex (2,1,6), true, (3918/15625)⟩, ⟨areaIndex (0,4,7), true, (55771/250000)⟩, ⟨areaIndex (0,3,6), true, (18009/100000)⟩, ⟨areaIndex (3,6,7), true, (248237/1000000)⟩, ⟨areaIndex (0,4,6), true, (53933/250000)⟩, ⟨areaIndex (0,3,6), true, (88937/500000)⟩, ⟨areaIndex (0,3,1), true, (18469/100000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 16, [17, 876, 3, 904, 911, 9, 18], ⟨areaIndex (2,4,6), false, (130163/500000)⟩⟩, ⟨.polynomial 86, [898, 2, 9, 11, 16, 903, 821], ⟨areaIndex (2,4,6), true, (254719/1000000)⟩⟩, ⟨.polynomial 86, [822, 1, 899, 3, 10, 12, 904], ⟨areaIndex (3,4,1), false, (832473/1000000)⟩⟩, ⟨.polynomial 88, [24, 0, 3, 892, 1, 10, 48], ⟨areaIndex (0,4,6), false, (109109/500000)⟩⟩, ⟨.polynomial 88, [4, 893, 2, 11, 9, 49, 25], ⟨areaIndex (3,4,1), true, (165543/200000)⟩⟩, ⟨.polynomial 124, [33, 12, 916, 0, 7, 894, 36], ⟨areaIndex (0,4,6), true, (44053/200000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (0,4,6), true, (44053/200000)⟩, ⟨areaIndex (3,4,1), true, (165543/200000)⟩, ⟨areaIndex (0,4,6), false, (109109/500000)⟩, ⟨areaIndex (3,4,1), false, (832473/1000000)⟩, ⟨areaIndex (2,4,6), true, (254719/1000000)⟩, ⟨areaIndex (2,4,6), false, (130163/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hAPR hBEP hBFP hBPS hCFQ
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
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 0) (u := 2) (low := (44053/200000)) (high := (109109/500000))
    hstate107 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmpppm
