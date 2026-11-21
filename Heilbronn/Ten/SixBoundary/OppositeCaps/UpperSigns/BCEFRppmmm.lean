module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the BC/EF route rppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmmm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.BC_EF (base)

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (0,7,8) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb2 := (Bracket.fact (6,0,5) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb3 := (Bracket.fact (7,0,5) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (6,0,3) true) :: tb3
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
  have hf7 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,9,0) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,9,2) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,9,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,9,2) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb12 := (Bracket.fact (6,9,4) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb13 := (Bracket.fact (7,9,4) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,6,7,8⟩) ht13
      (by decide : Plucker.infer ⟨0,2,6,7,8⟩ tb13 = some (Bracket.fact (0,7,8) false))
  let tb14 := (Bracket.fact (0,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (2,7,8) false) :=
    Plucker.infer_sound (p := ⟨2,0,6,7,8⟩) ht14
      (by decide : Plucker.infer ⟨2,0,6,7,8⟩ tb14 = some (Bracket.fact (2,7,8) false))
  let tb15 := (Bracket.fact (2,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  exact ht15

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (279/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportQuad (0,4,8,3) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨0,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    support_quad_clause p.domain hs (0,4,8,3) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 34, 22], ⟨areaIndex (0,3,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [6, 31, 13], ⟨areaIndex (0,4,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [7, 37, 32], ⟨areaIndex (4,6,8), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [8, 37, 14], ⟨areaIndex (0,7,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [47, 40, 45, 44, 11], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [48, 38, 47, 43, 11], ⟨areaIndex (0,2,8), true, (94699/1000000)⟩⟩, ⟨.polynomial 5, [46, 36, 44, 41, 11], ⟨areaIndex (0,3,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [47, 25, 0, 29, 6], ⟨areaIndex (3,4,6), true, (23179/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6), true, (23179/200000)⟩, ⟨areaIndex (0,3,6), true, (120173/1000000)⟩, ⟨areaIndex (0,2,8), true, (94699/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (0,7,8), false, (566989/1000000)⟩, ⟨areaIndex (4,6,8), false, (380989/1000000)⟩, ⟨areaIndex (0,4,6), false, (566989/1000000)⟩, ⟨areaIndex (0,3,7), false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [48, 21, 42, 0, 6], ⟨areaIndex (3,4,7), true, (66421/500000)⟩⟩, ⟨.polynomial 8, [44, 30, 42, 1, 15], ⟨areaIndex (4,6,8), true, (126741/1000000)⟩⟩, ⟨.polynomial 9, [44, 0, 43, 23, 8], ⟨areaIndex (4,7,8), true, (134621/1000000)⟩⟩, ⟨.polynomial 10, [6, 25, 43, 34, 11], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩, ⟨.polynomial 11, [6, 33, 45, 40, 14], ⟨areaIndex (0,3,8), true, (3473/31250)⟩⟩, ⟨.polynomial 12, [26, 0, 31, 46, 4, 43, 9], ⟨areaIndex (3,4,6), true, (153851/1000000)⟩⟩, ⟨.polynomial 13, [49, 31, 44, 5, 47, 32, 13], ⟨areaIndex (4,6,8), true, (78707/500000)⟩⟩, ⟨.polynomial 14, [36, 46, 48, 33, 2, 28, 21], ⟨areaIndex (6,7,8), true, (19903/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (6,7,8), true, (19903/200000)⟩, ⟨areaIndex (4,6,8), true, (78707/500000)⟩, ⟨areaIndex (3,4,6), true, (153851/1000000)⟩, ⟨areaIndex (0,3,8), true, (3473/31250)⟩, ⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (4,7,8), true, (134621/1000000)⟩, ⟨areaIndex (4,6,8), true, (126741/1000000)⟩, ⟨areaIndex (3,4,7), true, (66421/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [32, 40, 42, 29, 43, 25, 19], ⟨areaIndex (1,6,7), true, (10771/100000)⟩⟩, ⟨.polynomial 16, [23, 51, 8], ⟨areaIndex (0,3,7), false, (38343/62500)⟩⟩, ⟨.polynomial 17, [23, 48, 3], ⟨areaIndex (0,4,6), false, (20103/40000)⟩⟩, ⟨.polynomial 18, [50, 49, 3], ⟨areaIndex (0,7,8), true, (57103/200000)⟩⟩, ⟨.polynomial 19, [21, 6, 39], ⟨areaIndex (4,1,6), false, (157411/250000)⟩⟩, ⟨.polynomial 20, [61, 26], ⟨areaIndex (0,3,8), true, (5571/50000)⟩⟩, ⟨.polynomial 21, [55, 29], ⟨areaIndex (2,4,8), true, (112953/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [5, 41, 54, 16, 56, 44, 12], ⟨areaIndex (4,6,8), true, (192259/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,6,8), true, (192259/1000000)⟩, ⟨areaIndex (2,4,8), true, (112953/500000)⟩, ⟨areaIndex (0,3,8), true, (5571/50000)⟩, ⟨areaIndex (4,1,6), false, (157411/250000)⟩, ⟨areaIndex (0,7,8), true, (57103/200000)⟩, ⟨areaIndex (0,4,6), false, (20103/40000)⟩, ⟨areaIndex (0,3,7), false, (38343/62500)⟩, ⟨areaIndex (1,6,7), true, (10771/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [5, 37, 55, 58, 64, 10], ⟨areaIndex (3,4,7), true, (39223/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [6, 38, 56, 59, 58, 1], ⟨areaIndex (4,7,8), true, (163999/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [7, 39, 57, 60, 56, 23], ⟨areaIndex (6,7,8), false, (111389/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [32, 3, 57, 62, 67, 5], ⟨areaIndex (0,3,6), true, (63499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [33, 4, 58, 63, 33], ⟨areaIndex (0,4,6), false, (46773/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [34, 5, 59, 64, 35, 50], ⟨areaIndex (3,4,6), false, (48777/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [35, 4, 10, 64, 35], ⟨areaIndex (0,7,8), false, (49599/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 15, 61, 62, 74, 60, 59], ⟨areaIndex (2,3,6), true, (1023/8000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,6), true, (1023/8000)⟩, ⟨areaIndex (0,7,8), false, (49599/100000)⟩, ⟨areaIndex (3,4,6), false, (48777/125000)⟩, ⟨areaIndex (0,4,6), false, (46773/100000)⟩, ⟨areaIndex (0,3,6), true, (63499/500000)⟩, ⟨areaIndex (6,7,8), false, (111389/500000)⟩, ⟨areaIndex (4,7,8), true, (163999/1000000)⟩, ⟨areaIndex (3,4,7), true, (39223/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 22, [0, 56, 50], ⟨areaIndex (2,3,7), true, (2511/8000)⟩⟩, ⟨.polynomial 3, [76, 21, 74, 73, 40], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 4, [77, 67, 76, 12, 40], ⟨areaIndex (0,2,8), true, (3929/40000)⟩⟩, ⟨.polynomial 23, [74, 68, 13, 72, 41], ⟨areaIndex (0,5,8), true, (372259/1000000)⟩⟩, ⟨.polynomial 24, [24, 11, 70, 59, 42], ⟨areaIndex (4,1,7), true, (48527/500000)⟩⟩, ⟨.polynomial 7, [77, 50, 71, 23, 8], ⟨areaIndex (3,4,7), true, (8429/50000)⟩⟩, ⟨.polynomial 9, [72, 14, 71, 51, 9], ⟨areaIndex (4,7,8), true, (176217/1000000)⟩⟩, ⟨.polynomial 10, [5, 53, 71, 62, 39], ⟨areaIndex (0,4,1), true, (21621/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,1), true, (21621/200000)⟩, ⟨areaIndex (4,7,8), true, (176217/1000000)⟩, ⟨areaIndex (3,4,7), true, (8429/50000)⟩, ⟨areaIndex (4,1,7), true, (48527/500000)⟩, ⟨areaIndex (0,5,8), true, (372259/1000000)⟩, ⟨areaIndex (0,2,8), true, (3929/40000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (2,3,7), true, (2511/8000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [12, 53, 75, 58, 10], ⟨areaIndex (0,6,7), true, (96761/1000000)⟩⟩, ⟨.polynomial 11, [6, 62, 74, 69, 43], ⟨areaIndex (0,3,8), true, (111633/1000000)⟩⟩, ⟨.polynomial 26, [51, 7, 66, 6, 67, 72, 11], ⟨areaIndex (2,5,6), true, (21131/200000)⟩⟩, ⟨.polynomial 12, [56, 1, 61, 76, 5, 73, 12], ⟨areaIndex (3,4,6), true, (45667/250000)⟩⟩, ⟨.polynomial 27, [1, 7, 53, 71, 68, 60, 23], ⟨areaIndex (2,5,7), true, (19443/200000)⟩⟩, ⟨.polynomial 14, [66, 4, 78, 63, 3, 58, 51], ⟨areaIndex (6,7,8), true, (99987/1000000)⟩⟩, ⟨.polynomial 28, [67, 70, 23, 64, 74, 59, 19], ⟨areaIndex (2,3,4), true, (10747/62500)⟩⟩, ⟨.polynomial 16, [53, 81, 9], ⟨areaIndex (0,3,7), false, (2311/4000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,7), false, (2311/4000)⟩, ⟨areaIndex (2,3,4), true, (10747/62500)⟩, ⟨areaIndex (6,7,8), true, (99987/1000000)⟩, ⟨areaIndex (2,5,7), true, (19443/200000)⟩, ⟨areaIndex (3,4,6), true, (45667/250000)⟩, ⟨areaIndex (2,5,6), true, (21131/200000)⟩, ⟨areaIndex (0,3,8), true, (111633/1000000)⟩, ⟨areaIndex (0,6,7), true, (96761/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [20, 7, 66], ⟨areaIndex (0,3,7), true, (316759/1000000)⟩⟩, ⟨.polynomial 30, [83, 8, 62], ⟨areaIndex (0,4,6), true, (282761/1000000)⟩⟩, ⟨.polynomial 17, [0, 55, 80], ⟨areaIndex (4,6,8), false, (94307/250000)⟩⟩, ⟨.polynomial 18, [10, 81, 5], ⟨areaIndex (0,7,8), true, (72437/250000)⟩⟩, ⟨.polynomial 19, [53, 8, 71], ⟨areaIndex (4,1,6), false, (600827/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨areaIndex (2,3,1), true, (10747/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [60, 10, 4, 26, 20, 55], ⟨areaIndex (3,1,6), false, (45867/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [61, 17, 89, 6, 63, 59], ⟨areaIndex (2,3,7), false, (67669/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,7), false, (67669/125000)⟩, ⟨areaIndex (3,1,6), false, (45867/125000)⟩, ⟨areaIndex (2,3,1), true, (10747/62500)⟩, ⟨areaIndex (4,1,6), false, (600827/1000000)⟩, ⟨areaIndex (0,7,8), true, (72437/250000)⟩, ⟨areaIndex (4,6,8), false, (94307/250000)⟩, ⟨areaIndex (0,4,6), true, (282761/1000000)⟩, ⟨areaIndex (0,3,7), true, (316759/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 74, 15, 28, 89, 77, 17], ⟨areaIndex (4,6,8), true, (104017/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [28, 70, 16, 91, 97, 13], ⟨areaIndex (3,4,7), true, (17431/100000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [29, 71, 17, 92, 24, 59, 3], ⟨areaIndex (3,1,7), false, (289707/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [30, 72, 18, 93, 92, 2], ⟨areaIndex (4,7,8), true, (179353/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [31, 73, 19, 94, 90, 9], ⟨areaIndex (6,7,8), false, (208727/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [66, 4, 91, 11, 101, 19], ⟨areaIndex (0,3,6), true, (63817/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [67, 5, 92, 12, 67], ⟨areaIndex (0,4,6), false, (90391/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [68, 6, 93, 13, 69, 84], ⟨areaIndex (3,4,6), false, (385559/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,6), false, (385559/1000000)⟩, ⟨areaIndex (0,4,6), false, (90391/200000)⟩, ⟨areaIndex (0,3,6), true, (63817/500000)⟩, ⟨areaIndex (6,7,8), false, (208727/1000000)⟩, ⟨areaIndex (4,7,8), true, (179353/1000000)⟩, ⟨areaIndex (3,1,7), false, (289707/500000)⟩, ⟨areaIndex (3,4,7), true, (17431/100000)⟩, ⟨areaIndex (4,6,8), true, (104017/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [69, 4, 12, 98, 69], ⟨areaIndex (0,7,8), false, (120159/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 19, 95, 24, 108, 32, 93], ⟨areaIndex (2,3,6), true, (135737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [10, 84, 90, 0, 12, 7], ⟨areaIndex (3,1,6), false, (350797/1000000)⟩⟩, ⟨.polynomial 22, [1, 91, 85], ⟨areaIndex (2,3,7), true, (321737/1000000)⟩⟩, ⟨.polynomial 3, [111, 28, 109, 108, 75], ⟨areaIndex (0,3,1), true, (108109/1000000)⟩⟩, ⟨.polynomial 4, [112, 102, 111, 27, 75], ⟨areaIndex (0,2,8), true, (49133/500000)⟩⟩, ⟨.polynomial 24, [30, 12, 104, 93, 76], ⟨areaIndex (4,1,7), true, (24837/250000)⟩⟩, ⟨.polynomial 7, [111, 84, 105, 27, 8], ⟨areaIndex (3,4,7), true, (90197/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7), true, (90197/500000)⟩, ⟨areaIndex (4,1,7), true, (24837/250000)⟩, ⟨areaIndex (0,2,8), true, (49133/500000)⟩, ⟨areaIndex (0,3,1), true, (108109/1000000)⟩, ⟨areaIndex (2,3,7), true, (321737/1000000)⟩, ⟨areaIndex (3,1,6), false, (350797/1000000)⟩, ⟨areaIndex (2,3,6), true, (135737/1000000)⟩, ⟨areaIndex (0,7,8), false, (120159/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [106, 15, 105, 85, 9], ⟨areaIndex (4,7,8), true, (185613/1000000)⟩⟩, ⟨.polynomial 10, [4, 87, 105, 96, 73], ⟨areaIndex (0,4,1), true, (10811/100000)⟩⟩, ⟨.polynomial 25, [12, 87, 24, 92, 10], ⟨areaIndex (0,6,7), true, (9899/100000)⟩⟩, ⟨.polynomial 11, [5, 96, 108, 103, 77], ⟨areaIndex (0,3,8), true, (111639/1000000)⟩⟩, ⟨.polynomial 12, [89, 0, 94, 109, 4, 106, 11], ⟨areaIndex (3,4,6), true, (190791/1000000)⟩⟩, ⟨.polynomial 32, [86, 23, 101, 97, 32, 96, 18], ⟨areaIndex (2,5,6), true, (4453/40000)⟩⟩, ⟨.polynomial 27, [0, 7, 87, 105, 102, 94, 25], ⟨areaIndex (2,5,7), true, (103219/1000000)⟩⟩, ⟨.polynomial 14, [100, 4, 112, 97, 3, 92, 85], ⟨areaIndex (6,7,8), true, (20047/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (6,7,8), true, (20047/200000)⟩, ⟨areaIndex (2,5,7), true, (103219/1000000)⟩, ⟨areaIndex (2,5,6), true, (4453/40000)⟩, ⟨areaIndex (3,4,6), true, (190791/1000000)⟩, ⟨areaIndex (0,3,8), true, (111639/1000000)⟩, ⟨areaIndex (0,6,7), true, (9899/100000)⟩, ⟨areaIndex (0,4,1), true, (10811/100000)⟩, ⟨areaIndex (4,7,8), true, (185613/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [101, 104, 57, 98, 108, 93, 19], ⟨areaIndex (2,3,4), true, (22941/125000)⟩⟩, ⟨.polynomial 16, [87, 115, 9], ⟨areaIndex (0,3,7), false, (35371/62500)⟩⟩, ⟨.polynomial 29, [20, 7, 100], ⟨areaIndex (0,3,7), true, (39953/125000)⟩⟩, ⟨.polynomial 30, [117, 8, 96], ⟨areaIndex (0,4,6), true, (28499/100000)⟩⟩, ⟨.polynomial 17, [0, 89, 114], ⟨areaIndex (4,6,8), false, (374999/1000000)⟩⟩, ⟨.polynomial 18, [10, 115, 5], ⟨areaIndex (0,7,8), true, (11689/40000)⟩⟩, ⟨.polynomial 19, [87, 9, 105], ⟨areaIndex (4,1,6), false, (9261/15625)⟩⟩, ⟨.polynomial 31, [6], ⟨areaIndex (2,3,1), true, (22941/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,1), true, (22941/125000)⟩, ⟨areaIndex (4,1,6), false, (9261/15625)⟩, ⟨areaIndex (0,7,8), true, (11689/40000)⟩, ⟨areaIndex (4,6,8), false, (374999/1000000)⟩, ⟨areaIndex (0,4,6), true, (28499/100000)⟩, ⟨areaIndex (0,3,7), true, (39953/125000)⟩, ⟨areaIndex (0,3,7), false, (35371/62500)⟩, ⟨areaIndex (2,3,4), true, (22941/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [94, 16, 122, 5, 96, 92], ⟨areaIndex (2,3,7), false, (538163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 107, 14, 27, 122, 110, 16], ⟨areaIndex (4,6,8), true, (26581/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [27, 103, 15, 124, 130, 13], ⟨areaIndex (3,4,7), true, (36413/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [28, 104, 16, 125, 22, 92, 24], ⟨areaIndex (3,1,7), false, (141429/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [29, 105, 17, 126, 125, 2], ⟨areaIndex (4,7,8), true, (186563/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [30, 106, 18, 127, 123, 8], ⟨areaIndex (6,7,8), false, (100767/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [99, 4, 124, 10, 134, 18], ⟨areaIndex (0,3,6), true, (127967/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [100, 5, 125, 11, 100], ⟨areaIndex (0,4,6), false, (447341/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,6), false, (447341/1000000)⟩, ⟨areaIndex (0,3,6), true, (127967/1000000)⟩, ⟨areaIndex (6,7,8), false, (100767/500000)⟩, ⟨areaIndex (4,7,8), true, (186563/1000000)⟩, ⟨areaIndex (3,1,7), false, (141429/250000)⟩, ⟨areaIndex (3,4,7), true, (36413/200000)⟩, ⟨areaIndex (4,6,8), true, (26581/125000)⟩, ⟨areaIndex (2,3,7), false, (538163/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [101, 6, 126, 12, 102, 117], ⟨areaIndex (3,4,6), false, (382799/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [102, 4, 11, 131, 102], ⟨areaIndex (0,7,8), false, (236713/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 18, 128, 23, 141, 30, 126], ⟨areaIndex (2,3,6), true, (137933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [10, 117, 123, 0, 11, 7], ⟨areaIndex (3,1,6), false, (169239/500000)⟩⟩, ⟨.polynomial 22, [1, 124, 118], ⟨areaIndex (2,3,7), true, (323933/1000000)⟩⟩, ⟨.polynomial 3, [144, 27, 142, 141, 108], ⟨areaIndex (0,3,1), true, (10811/100000)⟩⟩, ⟨.polynomial 24, [28, 11, 136, 125, 108], ⟨areaIndex (4,1,7), true, (25087/250000)⟩⟩, ⟨.polynomial 7, [143, 116, 137, 26, 7], ⟨areaIndex (3,4,7), true, (183943/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,7), true, (183943/1000000)⟩, ⟨areaIndex (4,1,7), true, (25087/250000)⟩, ⟨areaIndex (0,3,1), true, (10811/100000)⟩, ⟨areaIndex (2,3,7), true, (323933/1000000)⟩, ⟨areaIndex (3,1,6), false, (169239/500000)⟩, ⟨areaIndex (2,3,6), true, (137933/1000000)⟩, ⟨areaIndex (0,7,8), false, (236713/500000)⟩, ⟨areaIndex (3,4,6), false, (382799/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [138, 14, 137, 117, 8], ⟨areaIndex (4,7,8), true, (188487/1000000)⟩⟩, ⟨.polynomial 25, [10, 118, 21, 123, 8], ⟨areaIndex (0,6,7), true, (50163/500000)⟩⟩, ⟨.polynomial 12, [119, 30, 124, 139, 2, 136, 8], ⟨areaIndex (3,4,6), true, (194393/1000000)⟩⟩, ⟨.polynomial 32, [116, 19, 131, 127, 28, 126, 15], ⟨areaIndex (2,5,6), true, (11691/100000)⟩⟩, ⟨.polynomial 27, [0, 5, 117, 135, 132, 124, 21], ⟨areaIndex (2,5,7), true, (105767/1000000)⟩⟩, ⟨.polynomial 14, [130, 3, 142, 127, 33, 122, 115], ⟨areaIndex (6,7,8), true, (100383/1000000)⟩⟩, ⟨.polynomial 28, [131, 134, 87, 128, 138, 123, 16], ⟨areaIndex (2,3,4), true, (95039/500000)⟩⟩, ⟨.polynomial 16, [117, 145, 7], ⟨areaIndex (0,3,7), false, (562387/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,7), false, (562387/1000000)⟩, ⟨areaIndex (2,3,4), true, (95039/500000)⟩, ⟨areaIndex (6,7,8), true, (100383/1000000)⟩, ⟨areaIndex (2,5,7), true, (105767/1000000)⟩, ⟨areaIndex (2,5,6), true, (11691/100000)⟩, ⟨areaIndex (3,4,6), true, (194393/1000000)⟩, ⟨areaIndex (0,6,7), true, (50163/500000)⟩, ⟨areaIndex (4,7,8), true, (188487/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [17, 6, 130], ⟨areaIndex (0,3,7), true, (321293/1000000)⟩⟩, ⟨.polynomial 30, [147, 7, 126], ⟨areaIndex (0,4,6), true, (143163/500000)⟩⟩, ⟨.polynomial 17, [0, 119, 144], ⟨areaIndex (4,6,8), false, (373663/1000000)⟩⟩, ⟨.polynomial 18, [9, 145, 5], ⟨areaIndex (0,7,8), true, (293709/1000000)⟩⟩, ⟨.polynomial 19, [117, 9, 135], ⟨areaIndex (4,1,6), false, (294551/500000)⟩⟩, ⟨.polynomial 31, [6], ⟨areaIndex (2,3,1), true, (95039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [124, 14, 152, 5, 126, 122], ⟨areaIndex (2,3,7), false, (107441/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 137, 13, 24, 152, 140, 14], ⟨areaIndex (4,6,8), true, (6691/31250)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,6,8), true, (6691/31250)⟩, ⟨areaIndex (2,3,7), false, (107441/200000)⟩, ⟨areaIndex (2,3,1), true, (95039/500000)⟩, ⟨areaIndex (4,1,6), false, (294551/500000)⟩, ⟨areaIndex (0,7,8), true, (293709/1000000)⟩, ⟨areaIndex (4,6,8), false, (373663/1000000)⟩, ⟨areaIndex (0,4,6), true, (143163/500000)⟩, ⟨areaIndex (0,3,7), true, (321293/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [24, 133, 14, 154, 160, 13], ⟨areaIndex (3,4,7), true, (46173/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [25, 134, 15, 155, 19, 122, 21], ⟨areaIndex (3,1,7), false, (559949/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [26, 135, 16, 156, 155, 2], ⟨areaIndex (4,7,8), true, (23599/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [27, 136, 17, 157, 153, 8], ⟨areaIndex (6,7,8), false, (49741/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [129, 4, 154, 10, 164, 48], ⟨areaIndex (0,3,6), true, (25633/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [130, 5, 155, 11, 130], ⟨areaIndex (0,4,6), false, (445877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [131, 6, 156, 12, 132, 147], ⟨areaIndex (3,4,6), false, (76229/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [132, 4, 11, 161, 132], ⟨areaIndex (0,7,8), false, (471197/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,7,8), false, (471197/1000000)⟩, ⟨areaIndex (3,4,6), false, (76229/200000)⟩, ⟨areaIndex (0,4,6), false, (445877/1000000)⟩, ⟨areaIndex (0,3,6), true, (25633/200000)⟩, ⟨areaIndex (6,7,8), false, (49741/250000)⟩, ⟨areaIndex (4,7,8), true, (23599/125000)⟩, ⟨areaIndex (3,1,7), false, (559949/1000000)⟩, ⟨areaIndex (3,4,7), true, (46173/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 18, 158, 22, 171, 27, 156], ⟨areaIndex (2,3,6), true, (138579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [10, 147, 153, 0, 11, 7], ⟨areaIndex (3,1,6), false, (333169/1000000)⟩⟩, ⟨.polynomial 22, [1, 154, 148], ⟨areaIndex (2,3,7), true, (324579/1000000)⟩⟩, ⟨.polynomial 24, [57, 10, 165, 154, 137], ⟨areaIndex (4,1,7), true, (50343/500000)⟩⟩, ⟨.polynomial 7, [172, 145, 166, 25, 6], ⟨areaIndex (3,4,7), true, (92649/500000)⟩⟩, ⟨.polynomial 9, [167, 13, 166, 146, 7], ⟨areaIndex (4,7,8), true, (189411/1000000)⟩⟩, ⟨.polynomial 25, [9, 147, 20, 152, 7], ⟨areaIndex (0,6,7), true, (6321/62500)⟩⟩, ⟨.polynomial 12, [148, 59, 153, 168, 2, 165, 7], ⟨areaIndex (3,4,6), true, (9779/50000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,6), true, (9779/50000)⟩, ⟨areaIndex (0,6,7), true, (6321/62500)⟩, ⟨areaIndex (4,7,8), true, (189411/1000000)⟩, ⟨areaIndex (3,4,7), true, (92649/500000)⟩, ⟨areaIndex (4,1,7), true, (50343/500000)⟩, ⟨areaIndex (2,3,7), true, (324579/1000000)⟩, ⟨areaIndex (3,1,6), false, (333169/1000000)⟩, ⟨areaIndex (2,3,6), true, (138579/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [145, 18, 160, 156, 27, 155, 14], ⟨areaIndex (2,5,6), true, (59813/500000)⟩⟩, ⟨.polynomial 27, [0, 5, 146, 164, 161, 153, 20], ⟨areaIndex (2,5,7), true, (21389/200000)⟩⟩, ⟨.polynomial 14, [159, 3, 171, 156, 62, 151, 144], ⟨areaIndex (6,7,8), true, (100473/1000000)⟩⟩, ⟨.polynomial 28, [160, 163, 116, 157, 167, 152, 15], ⟨areaIndex (2,3,4), true, (192533/1000000)⟩⟩, ⟨.polynomial 16, [146, 174, 7], ⟨areaIndex (0,3,7), false, (70129/125000)⟩⟩, ⟨.polynomial 29, [16, 6, 159], ⟨areaIndex (0,3,7), true, (322301/1000000)⟩⟩, ⟨.polynomial 30, [176, 7, 155], ⟨areaIndex (0,4,6), true, (8973/31250)⟩⟩, ⟨.polynomial 17, [0, 148, 173], ⟨areaIndex (4,6,8), false, (372853/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,8), false, (372853/1000000)⟩, ⟨areaIndex (0,4,6), true, (8973/31250)⟩, ⟨areaIndex (0,3,7), true, (322301/1000000)⟩, ⟨areaIndex (0,3,7), false, (70129/125000)⟩, ⟨areaIndex (2,3,4), true, (192533/1000000)⟩, ⟨areaIndex (6,7,8), true, (100473/1000000)⟩, ⟨areaIndex (2,5,7), true, (21389/200000)⟩, ⟨areaIndex (2,5,6), true, (59813/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [9, 174, 5], ⟨areaIndex (0,7,8), true, (294609/1000000)⟩⟩, ⟨.polynomial 19, [146, 9, 164], ⟨areaIndex (4,1,6), false, (117583/200000)⟩⟩, ⟨.polynomial 31, [6], ⟨areaIndex (2,3,1), true, (192533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [153, 14, 181, 5, 155, 151], ⟨areaIndex (2,3,7), false, (536839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 166, 13, 23, 181, 169, 14], ⟨areaIndex (4,6,8), true, (214649/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [23, 162, 14, 183, 189, 13], ⟨areaIndex (3,4,7), true, (92773/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [24, 163, 15, 184, 48, 151, 20], ⟨areaIndex (3,1,7), false, (557803/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [25, 164, 16, 185, 184, 2], ⟨areaIndex (4,7,8), true, (189523/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,7,8), true, (189523/1000000)⟩, ⟨areaIndex (3,1,7), false, (557803/1000000)⟩, ⟨areaIndex (3,4,7), true, (92773/500000)⟩, ⟨areaIndex (4,6,8), true, (214649/1000000)⟩, ⟨areaIndex (2,3,7), false, (536839/1000000)⟩, ⟨areaIndex (2,3,1), true, (192533/1000000)⟩, ⟨areaIndex (4,1,6), false, (117583/200000)⟩, ⟨areaIndex (0,7,8), true, (294609/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [26, 165, 17, 186, 182, 8], ⟨areaIndex (6,7,8), false, (98959/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [158, 4, 183, 10, 193, 77], ⟨areaIndex (0,3,6), true, (25657/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [159, 5, 184, 11, 159], ⟨areaIndex (0,4,6), false, (22267/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [160, 6, 185, 12, 161, 176], ⟨areaIndex (3,4,6), false, (190071/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [161, 4, 11, 190, 161], ⟨areaIndex (0,7,8), false, (235233/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 18, 187, 22, 200, 26, 185], ⟨areaIndex (2,3,6), true, (138777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [10, 176, 182, 0, 11, 7], ⟨areaIndex (3,1,6), false, (165593/500000)⟩⟩, ⟨.polynomial 22, [1, 183, 177], ⟨areaIndex (2,3,7), true, (324777/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,7), true, (324777/1000000)⟩, ⟨areaIndex (3,1,6), false, (165593/500000)⟩, ⟨areaIndex (2,3,6), true, (138777/1000000)⟩, ⟨areaIndex (0,7,8), false, (235233/500000)⟩, ⟨areaIndex (3,4,6), false, (190071/500000)⟩, ⟨areaIndex (0,4,6), false, (22267/50000)⟩, ⟨areaIndex (0,3,6), true, (25657/200000)⟩, ⟨areaIndex (6,7,8), false, (98959/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [86, 10, 194, 183, 166], ⟨areaIndex (4,1,7), true, (25199/250000)⟩⟩, ⟨.polynomial 7, [201, 174, 195, 25, 6], ⟨areaIndex (3,4,7), true, (18577/100000)⟩⟩, ⟨.polynomial 9, [196, 13, 195, 175, 7], ⟨areaIndex (4,7,8), true, (23719/125000)⟩⟩, ⟨.polynomial 25, [9, 176, 20, 181, 7], ⟨areaIndex (0,6,7), true, (10163/100000)⟩⟩, ⟨.polynomial 12, [177, 88, 182, 197, 2, 194, 7], ⟨areaIndex (3,4,6), true, (97989/500000)⟩⟩, ⟨.polynomial 32, [174, 18, 189, 185, 27, 184, 14], ⟨areaIndex (2,5,6), true, (120691/1000000)⟩⟩, ⟨.polynomial 27, [0, 5, 175, 193, 190, 182, 20], ⟨areaIndex (2,5,7), true, (53683/500000)⟩⟩, ⟨.polynomial 14, [188, 3, 200, 185, 91, 180, 173], ⟨areaIndex (6,7,8), true, (100527/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,7,8), true, (100527/1000000)⟩, ⟨areaIndex (2,5,7), true, (53683/500000)⟩, ⟨areaIndex (2,5,6), true, (120691/1000000)⟩, ⟨areaIndex (3,4,6), true, (97989/500000)⟩, ⟨areaIndex (0,6,7), true, (10163/100000)⟩, ⟨areaIndex (4,7,8), true, (23719/125000)⟩, ⟨areaIndex (3,4,7), true, (18577/100000)⟩, ⟨areaIndex (4,1,7), true, (25199/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 28, [189, 192, 145, 186, 196, 181, 15], ⟨areaIndex (2,3,4), true, (193551/1000000)⟩⟩, ⟨.polynomial 16, [175, 203, 7], ⟨areaIndex (0,3,7), false, (7007/12500)⟩⟩, ⟨.polynomial 29, [16, 6, 188], ⟨areaIndex (0,3,7), true, (64583/200000)⟩⟩, ⟨.polynomial 30, [205, 7, 184], ⟨areaIndex (0,4,6), true, (28763/100000)⟩⟩, ⟨.polynomial 17, [0, 177, 202], ⟨areaIndex (4,6,8), false, (372359/1000000)⟩⟩, ⟨.polynomial 18, [9, 203, 5], ⟨areaIndex (0,7,8), true, (295157/1000000)⟩⟩, ⟨.polynomial 19, [175, 9, 193], ⟨areaIndex (4,1,6), false, (587517/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨areaIndex (2,3,1), true, (193551/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,1), true, (193551/1000000)⟩, ⟨areaIndex (4,1,6), false, (587517/1000000)⟩, ⟨areaIndex (0,7,8), true, (295157/1000000)⟩, ⟨areaIndex (4,6,8), false, (372359/1000000)⟩, ⟨areaIndex (0,4,6), true, (28763/100000)⟩, ⟨areaIndex (0,3,7), true, (64583/200000)⟩, ⟨areaIndex (0,3,7), false, (7007/12500)⟩, ⟨areaIndex (2,3,4), true, (193551/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [182, 14, 210, 5, 184, 180], ⟨areaIndex (2,3,7), false, (536711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 195, 13, 23, 210, 198, 14], ⟨areaIndex (4,6,8), true, (214851/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [23, 191, 14, 212, 218, 13], ⟨areaIndex (3,4,7), true, (185853/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [24, 192, 15, 213, 77, 180, 20], ⟨areaIndex (3,1,7), false, (139251/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [25, 193, 16, 214, 213, 2], ⟨areaIndex (4,7,8), true, (94897/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [26, 194, 17, 215, 211, 8], ⟨areaIndex (6,7,8), false, (9871/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [187, 4, 212, 10, 222, 106], ⟨areaIndex (0,3,6), true, (64179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [188, 5, 213, 11, 188], ⟨areaIndex (0,4,6), false, (222569/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,6), false, (222569/500000)⟩, ⟨areaIndex (0,3,6), true, (64179/500000)⟩, ⟨areaIndex (6,7,8), false, (9871/50000)⟩, ⟨areaIndex (4,7,8), true, (94897/500000)⟩, ⟨areaIndex (3,1,7), false, (139251/250000)⟩, ⟨areaIndex (3,4,7), true, (185853/1000000)⟩, ⟨areaIndex (4,6,8), true, (214851/1000000)⟩, ⟨areaIndex (2,3,7), false, (536711/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [189, 6, 214, 12, 190, 205], ⟨areaIndex (3,4,6), false, (37953/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [190, 4, 11, 219, 190], ⟨areaIndex (0,7,8), false, (94039/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 18, 216, 22, 229, 26, 214], ⟨areaIndex (2,3,6), true, (138843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [10, 205, 211, 0, 11, 7], ⟨areaIndex (3,1,6), false, (165217/500000)⟩⟩, ⟨.polynomial 22, [1, 212, 206], ⟨areaIndex (2,3,7), true, (324843/1000000)⟩⟩, ⟨.polynomial 24, [115, 10, 223, 212, 195], ⟨areaIndex (4,1,7), true, (20167/200000)⟩⟩, ⟨.polynomial 7, [230, 203, 224, 25, 6], ⟨areaIndex (3,4,7), true, (185937/1000000)⟩⟩, ⟨.polynomial 9, [225, 13, 224, 204, 7], ⟨areaIndex (4,7,8), true, (4747/25000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,7,8), true, (4747/25000)⟩, ⟨areaIndex (3,4,7), true, (185937/1000000)⟩, ⟨areaIndex (4,1,7), true, (20167/200000)⟩, ⟨areaIndex (2,3,7), true, (324843/1000000)⟩, ⟨areaIndex (3,1,6), false, (165217/500000)⟩, ⟨areaIndex (2,3,6), true, (138843/1000000)⟩, ⟨areaIndex (0,7,8), false, (94039/200000)⟩, ⟨areaIndex (3,4,6), false, (37953/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [9, 205, 20, 210, 7], ⟨areaIndex (0,6,7), true, (101933/1000000)⟩⟩, ⟨.polynomial 12, [206, 117, 211, 226, 2, 223, 7], ⟨areaIndex (3,4,6), true, (49031/250000)⟩⟩, ⟨.polynomial 32, [203, 18, 218, 214, 27, 213, 14], ⟨areaIndex (2,5,6), true, (24221/200000)⟩⟩, ⟨.polynomial 27, [0, 5, 204, 222, 219, 211, 20], ⟨areaIndex (2,5,7), true, (107517/1000000)⟩⟩, ⟨.polynomial 14, [217, 3, 229, 214, 120, 209, 202], ⟨areaIndex (6,7,8), true, (100561/1000000)⟩⟩, ⟨.polynomial 28, [218, 221, 174, 215, 225, 210, 15], ⟨areaIndex (2,3,4), true, (194039/1000000)⟩⟩, ⟨.polynomial 16, [204, 232, 7], ⟨areaIndex (0,3,7), false, (560393/1000000)⟩⟩, ⟨.polynomial 29, [16, 6, 217], ⟨areaIndex (0,3,7), true, (323291/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,3,7), true, (323291/1000000)⟩, ⟨areaIndex (0,3,7), false, (560393/1000000)⟩, ⟨areaIndex (2,3,4), true, (194039/1000000)⟩, ⟨areaIndex (6,7,8), true, (100561/1000000)⟩, ⟨areaIndex (2,5,7), true, (107517/1000000)⟩, ⟨areaIndex (2,5,6), true, (24221/200000)⟩, ⟨areaIndex (3,4,6), true, (49031/250000)⟩, ⟨areaIndex (0,6,7), true, (101933/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [234, 7, 213], ⟨areaIndex (0,4,6), true, (287933/1000000)⟩⟩, ⟨.polynomial 17, [0, 206, 231], ⟨areaIndex (4,6,8), false, (46507/125000)⟩⟩, ⟨.polynomial 18, [9, 232, 5], ⟨areaIndex (0,7,8), true, (147747/500000)⟩⟩, ⟨.polynomial 19, [204, 9, 222], ⟨areaIndex (4,1,6), false, (587371/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨areaIndex (2,3,1), true, (194039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [211, 14, 239, 5, 213, 209], ⟨areaIndex (2,3,7), false, (268333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 224, 13, 23, 239, 227, 14], ⟨areaIndex (4,6,8), true, (214929/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [23, 220, 14, 241, 247, 13], ⟨areaIndex (3,4,7), true, (11623/62500)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,7), true, (11623/62500)⟩, ⟨areaIndex (4,6,8), true, (214929/1000000)⟩, ⟨areaIndex (2,3,7), false, (268333/500000)⟩, ⟨areaIndex (2,3,1), true, (194039/1000000)⟩, ⟨areaIndex (4,1,6), false, (587371/1000000)⟩, ⟨areaIndex (0,7,8), true, (147747/500000)⟩, ⟨areaIndex (4,6,8), false, (46507/125000)⟩, ⟨areaIndex (0,4,6), true, (287933/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [24, 221, 15, 242, 106, 209, 20], ⟨areaIndex (3,1,7), false, (278351/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [25, 222, 16, 243, 242, 2], ⟨areaIndex (4,7,8), true, (189897/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [26, 223, 17, 244, 240, 8], ⟨areaIndex (6,7,8), false, (49291/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [216, 4, 241, 10, 251, 135], ⟨areaIndex (0,3,6), true, (128403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [217, 5, 242, 11, 217], ⟨areaIndex (0,4,6), false, (22253/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [218, 6, 243, 12, 219, 234], ⟨areaIndex (3,4,6), false, (75831/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [219, 4, 11, 248, 219], ⟨areaIndex (0,7,8), false, (117523/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 18, 245, 22, 258, 26, 243], ⟨areaIndex (2,3,6), true, (69433/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,6), true, (69433/500000)⟩, ⟨areaIndex (0,7,8), false, (117523/250000)⟩, ⟨areaIndex (3,4,6), false, (75831/200000)⟩, ⟨areaIndex (0,4,6), false, (22253/50000)⟩, ⟨areaIndex (0,3,6), true, (128403/1000000)⟩, ⟨areaIndex (6,7,8), false, (49291/250000)⟩, ⟨areaIndex (4,7,8), true, (189897/1000000)⟩, ⟨areaIndex (3,1,7), false, (278351/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [10, 234, 240, 0, 11, 7], ⟨areaIndex (3,1,6), false, (330133/1000000)⟩⟩, ⟨.polynomial 22, [1, 241, 235], ⟨areaIndex (2,3,7), true, (162433/500000)⟩⟩, ⟨.polynomial 24, [144, 10, 252, 241, 224], ⟨areaIndex (4,1,7), true, (2017/20000)⟩⟩, ⟨.polynomial 7, [259, 232, 253, 25, 6], ⟨areaIndex (3,4,7), true, (93/500)⟩⟩, ⟨.polynomial 9, [254, 13, 253, 233, 7], ⟨areaIndex (4,7,8), true, (18993/100000)⟩⟩, ⟨.polynomial 25, [9, 234, 20, 239, 7], ⟨areaIndex (0,6,7), true, (102119/1000000)⟩⟩, ⟨.polynomial 12, [235, 146, 240, 255, 2, 252, 7], ⟨areaIndex (3,4,6), true, (196179/1000000)⟩⟩, ⟨.polynomial 32, [232, 18, 247, 243, 27, 242, 14], ⟨areaIndex (2,5,6), true, (121277/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,5,6), true, (121277/1000000)⟩, ⟨areaIndex (3,4,6), true, (196179/1000000)⟩, ⟨areaIndex (0,6,7), true, (102119/1000000)⟩, ⟨areaIndex (4,7,8), true, (18993/100000)⟩, ⟨areaIndex (3,4,7), true, (93/500)⟩, ⟨areaIndex (4,1,7), true, (2017/20000)⟩, ⟨areaIndex (2,3,7), true, (162433/500000)⟩, ⟨areaIndex (3,1,6), false, (330133/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 27, [0, 5, 233, 251, 248, 240, 20], ⟨areaIndex (2,5,7), true, (107577/1000000)⟩⟩, ⟨.polynomial 14, [246, 3, 258, 243, 149, 238, 231], ⟨areaIndex (6,7,8), true, (50291/500000)⟩⟩, ⟨.polynomial 28, [247, 250, 203, 244, 254, 239, 15], ⟨areaIndex (2,3,4), true, (194291/1000000)⟩⟩, ⟨.polynomial 16, [233, 261, 7], ⟨areaIndex (0,3,7), false, (56033/100000)⟩⟩, ⟨.polynomial 29, [16, 6, 246], ⟨areaIndex (0,3,7), true, (161761/500000)⟩⟩, ⟨.polynomial 30, [263, 7, 242], ⟨areaIndex (0,4,6), true, (288119/1000000)⟩⟩, ⟨.polynomial 17, [0, 235, 260], ⟨areaIndex (4,6,8), false, (37187/100000)⟩⟩, ⟨.polynomial 18, [9, 261, 5], ⟨areaIndex (0,7,8), true, (295701/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,7,8), true, (295701/1000000)⟩, ⟨areaIndex (4,6,8), false, (37187/100000)⟩, ⟨areaIndex (0,4,6), true, (288119/1000000)⟩, ⟨areaIndex (0,3,7), true, (161761/500000)⟩, ⟨areaIndex (0,3,7), false, (56033/100000)⟩, ⟨areaIndex (2,3,4), true, (194291/1000000)⟩, ⟨areaIndex (6,7,8), true, (50291/500000)⟩, ⟨areaIndex (2,5,7), true, (107577/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [233, 9, 251], ⟨areaIndex (4,1,6), false, (146829/250000)⟩⟩, ⟨.polynomial 31, [6], ⟨areaIndex (2,3,1), true, (194291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [240, 14, 268, 5, 242, 238], ⟨areaIndex (2,3,7), false, (536649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 253, 13, 23, 268, 256, 14], ⟨areaIndex (4,6,8), true, (107481/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [23, 249, 14, 270, 276, 13], ⟨areaIndex (3,4,7), true, (46503/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [24, 250, 15, 271, 135, 238, 20], ⟨areaIndex (3,1,7), false, (556583/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [25, 251, 16, 272, 271, 2], ⟨areaIndex (4,7,8), true, (189937/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [26, 252, 17, 273, 269, 8], ⟨areaIndex (6,7,8), false, (7881/40000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (6,7,8), false, (7881/40000)⟩, ⟨areaIndex (4,7,8), true, (189937/1000000)⟩, ⟨areaIndex (3,1,7), false, (556583/1000000)⟩, ⟨areaIndex (3,4,7), true, (46503/250000)⟩, ⟨areaIndex (4,6,8), true, (107481/500000)⟩, ⟨areaIndex (2,3,7), false, (536649/1000000)⟩, ⟨areaIndex (2,3,1), true, (194291/1000000)⟩, ⟨areaIndex (4,1,6), false, (146829/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [245, 4, 270, 10, 280, 164], ⟨areaIndex (0,3,6), true, (128431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [246, 5, 271, 11, 246], ⟨areaIndex (0,4,6), false, (445027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [247, 6, 272, 12, 248, 263], ⟨areaIndex (3,4,6), false, (15157/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [248, 4, 11, 277, 248], ⟨areaIndex (0,7,8), false, (117513/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 18, 274, 22, 287, 26, 272], ⟨areaIndex (2,3,6), true, (69437/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [10, 263, 269, 0, 11, 7], ⟨areaIndex (3,1,6), false, (82501/250000)⟩⟩, ⟨.polynomial 22, [1, 270, 264], ⟨areaIndex (2,3,7), true, (162437/500000)⟩⟩, ⟨.polynomial 24, [173, 10, 281, 270, 253], ⟨areaIndex (4,1,7), true, (12607/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,7), true, (12607/125000)⟩, ⟨areaIndex (2,3,7), true, (162437/500000)⟩, ⟨areaIndex (3,1,6), false, (82501/250000)⟩, ⟨areaIndex (2,3,6), true, (69437/500000)⟩, ⟨areaIndex (0,7,8), false, (117513/250000)⟩, ⟨areaIndex (3,4,6), false, (15157/40000)⟩, ⟨areaIndex (0,4,6), false, (445027/1000000)⟩, ⟨areaIndex (0,3,6), true, (128431/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [288, 261, 282, 25, 6], ⟨areaIndex (3,4,7), true, (93013/500000)⟩⟩, ⟨.polynomial 9, [283, 13, 282, 262, 7], ⟨areaIndex (4,7,8), true, (189951/1000000)⟩⟩, ⟨.polynomial 25, [9, 263, 20, 268, 7], ⟨areaIndex (0,6,7), true, (51117/500000)⟩⟩, ⟨.polynomial 12, [264, 175, 269, 284, 2, 281, 7], ⟨areaIndex (3,4,6), true, (196201/1000000)⟩⟩, ⟨.polynomial 32, [261, 18, 276, 272, 27, 271, 14], ⟨areaIndex (2,5,6), true, (24271/200000)⟩⟩, ⟨.polynomial 27, [0, 5, 262, 280, 277, 269, 20], ⟨areaIndex (2,5,7), true, (107601/1000000)⟩⟩, ⟨.polynomial 14, [275, 3, 287, 272, 178, 267, 260], ⟨areaIndex (6,7,8), true, (50297/500000)⟩⟩, ⟨.polynomial 28, [276, 279, 232, 273, 283, 268, 15], ⟨areaIndex (2,3,4), true, (48607/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,3,4), true, (48607/250000)⟩, ⟨areaIndex (6,7,8), true, (50297/500000)⟩, ⟨areaIndex (2,5,7), true, (107601/1000000)⟩, ⟨areaIndex (2,5,6), true, (24271/200000)⟩, ⟨areaIndex (3,4,6), true, (196201/1000000)⟩, ⟨areaIndex (0,6,7), true, (51117/500000)⟩, ⟨areaIndex (4,7,8), true, (189951/1000000)⟩, ⟨areaIndex (3,4,7), true, (93013/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [262, 290, 7], ⟨areaIndex (0,3,7), false, (35019/62500)⟩⟩, ⟨.polynomial 29, [16, 6, 275], ⟨areaIndex (0,3,7), true, (64733/200000)⟩⟩, ⟨.polynomial 30, [292, 7, 271], ⟨areaIndex (0,4,6), true, (144117/500000)⟩⟩, ⟨.polynomial 18, [8, 289, 4], ⟨areaIndex (0,7,8), true, (73957/250000)⟩⟩, ⟨.polynomial 19, [261, 8, 279], ⟨areaIndex (4,1,6), false, (293647/500000)⟩⟩, ⟨.polynomial 31, [5], ⟨areaIndex (2,3,1), true, (48607/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [268, 13, 296, 4, 188, 285], ⟨areaIndex (4,1,7), true, (50429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 281, 12, 22, 296, 284, 13], ⟨areaIndex (4,6,8), true, (214977/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,6,8), true, (214977/1000000)⟩, ⟨areaIndex (4,1,7), true, (50429/500000)⟩, ⟨areaIndex (2,3,1), true, (48607/250000)⟩, ⟨areaIndex (4,1,6), false, (293647/500000)⟩, ⟨areaIndex (0,7,8), true, (73957/250000)⟩, ⟨areaIndex (0,4,6), true, (144117/500000)⟩, ⟨areaIndex (0,3,7), true, (64733/200000)⟩, ⟨areaIndex (0,3,7), false, (35019/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [22, 277, 13, 298, 162, 265, 18], ⟨areaIndex (3,1,7), false, (139133/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [23, 278, 14, 299, 298, 1], ⟨areaIndex (4,7,8), true, (94977/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [271, 2, 296, 7, 306, 190], ⟨areaIndex (0,3,6), true, (2007/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [272, 3, 297, 8, 272], ⟨areaIndex (0,4,6), false, (111253/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [273, 4, 298, 9, 274, 289], ⟨areaIndex (3,4,6), false, (378783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [274, 3, 9, 303, 274], ⟨areaIndex (0,7,8), false, (94007/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 15, 300, 19, 313, 23, 298], ⟨areaIndex (2,3,6), true, (69439/500000)⟩⟩, ⟨.polynomial 22, [0, 295, 289], ⟨areaIndex (2,3,7), true, (162439/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,7), true, (162439/500000)⟩, ⟨areaIndex (2,3,6), true, (69439/500000)⟩, ⟨areaIndex (0,7,8), false, (94007/200000)⟩, ⟨areaIndex (3,4,6), false, (378783/1000000)⟩, ⟨areaIndex (0,4,6), false, (111253/250000)⟩, ⟨areaIndex (0,3,6), true, (2007/15625)⟩, ⟨areaIndex (4,7,8), true, (94977/500000)⟩, ⟨areaIndex (3,1,7), false, (139133/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [9, 285, 255], ⟨areaIndex (4,1,6), true, (4712/15625)⟩⟩, ⟨.polynomial 7, [313, 286, 307, 21, 5], ⟨areaIndex (3,4,7), true, (46509/250000)⟩⟩, ⟨.polynomial 9, [308, 10, 307, 287, 6], ⟨areaIndex (4,7,8), true, (4749/25000)⟩⟩, ⟨.polynomial 25, [8, 288, 16, 293, 6], ⟨areaIndex (0,6,7), true, (20461/200000)⟩⟩, ⟨.polynomial 32, [285, 14, 300, 296, 22, 295, 11], ⟨areaIndex (2,5,6), true, (121393/1000000)⟩⟩, ⟨.polynomial 27, [0, 14, 286, 304, 301, 293, 16], ⟨areaIndex (2,5,7), true, (26903/250000)⟩⟩, ⟨.polynomial 14, [299, 2, 311, 296, 202, 291, 284], ⟨areaIndex (6,7,8), true, (50301/500000)⟩⟩, ⟨.polynomial 16, [285, 313, 5], ⟨areaIndex (0,3,7), false, (280147/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,7), false, (280147/500000)⟩, ⟨areaIndex (6,7,8), true, (50301/500000)⟩, ⟨areaIndex (2,5,7), true, (26903/250000)⟩, ⟨areaIndex (2,5,6), true, (121393/1000000)⟩, ⟨areaIndex (0,6,7), true, (20461/200000)⟩, ⟨areaIndex (4,7,8), true, (4749/25000)⟩, ⟨areaIndex (3,4,7), true, (46509/250000)⟩, ⟨areaIndex (4,1,6), true, (4712/15625)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [13, 4, 298], ⟨areaIndex (0,3,7), true, (323753/1000000)⟩⟩, ⟨.polynomial 30, [315, 5, 294], ⟨areaIndex (0,4,6), true, (57661/200000)⟩⟩, ⟨.polynomial 17, [0, 287, 312], ⟨areaIndex (4,6,8), false, (92921/250000)⟩⟩, ⟨.polynomial 18, [7, 313, 4], ⟨areaIndex (0,7,8), true, (295907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [290, 10, 318, 3, 210, 307], ⟨areaIndex (4,1,7), true, (100859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [5, 303, 9, 18, 318, 306, 10], ⟨areaIndex (4,6,8), true, (26873/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [18, 299, 10, 320, 319, 0], ⟨areaIndex (4,7,8), true, (94981/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [292, 1, 317, 5, 293, 308], ⟨areaIndex (3,4,6), false, (75739/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,6), false, (75739/200000)⟩, ⟨areaIndex (4,7,8), true, (94981/500000)⟩, ⟨areaIndex (4,6,8), true, (26873/125000)⟩, ⟨areaIndex (4,1,7), true, (100859/1000000)⟩, ⟨areaIndex (0,7,8), true, (295907/1000000)⟩, ⟨areaIndex (4,6,8), false, (92921/250000)⟩, ⟨areaIndex (0,4,6), true, (57661/200000)⟩, ⟨areaIndex (0,3,7), true, (323753/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [293, 1, 4, 322, 293], ⟨areaIndex (0,7,8), false, (470027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [294, 2, 5, 323, 295, 310], ⟨areaIndex (3,4,7), false, (394343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [295, 3, 6, 324, 295], ⟨areaIndex (4,7,8), false, (182041/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 12, 321, 15, 334, 19, 319], ⟨areaIndex (2,3,6), true, (138879/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,6), true, (138879/1000000)⟩, ⟨areaIndex (4,7,8), false, (182041/500000)⟩, ⟨areaIndex (3,4,7), false, (394343/1000000)⟩, ⟨areaIndex (0,7,8), false, (470027/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-138879/1000000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-26873/125000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10]), ((92921/250000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((721/1000),[]), (1,[3, 6])]
def factor9 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((75739/200000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-162439/500000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-94981/500000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((182041/500000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((394343/1000000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-121393/1000000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-26903/250000),[])]
def factor17 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-4712/15625),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-100859/1000000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-57661/200000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (138879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((138879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (26873/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((26873/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), false, (92921/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,6,8)) ≤ (((92921/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), false, (75739/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((75739/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (162439/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((162439/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (94981/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((94981/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), false, (182041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((182041/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (394343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((394343/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (121393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((121393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (26903/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((26903/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (4712/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((4712/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (100859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((100859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (57661/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((57661/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(392179/500000)), ((163501/200000),(220/251)), ((150199/500000),(714493/1000000)), ((43301/200000),(502277/1000000)), ((180473/500000),(747723/1000000)), ((431451/1000000),(707581/1000000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,3,true,(163501/200000)⟩, ⟨1,10,true,(803969/1000000)⟩, ⟨1,11,false,(36499/200000)⟩, ⟨2,1,false,(91723/250000)⟩, ⟨2,2,true,(158277/250000)⟩, ⟨3,13,true,(282983/500000)⟩, ⟨4,13,true,(611627/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(392179/500000)), ((23343/55000),(220/251)), ((252649/1000000),(714493/1000000)), ((184437/1000000),(23213/40000)), ((31/251),(747723/1000000)), ((431451/1000000),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨5,7,true,(184437/1000000)⟩, ⟨6,6,false,(714493/1000000)⟩, ⟨7,6,true,(13703/62500)⟩, ⟨8,4,false,(392179/500000)⟩, ⟨8,7,false,(23213/40000)⟩, ⟨9,6,true,(252649/1000000)⟩, ⟨10,9,true,(431451/1000000)⟩, ⟨11,8,false,(747723/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(392179/500000)), ((23343/55000),(220/251)), ((150199/500000),(714493/1000000)), ((184437/1000000),(502277/1000000)), ((180473/500000),(747723/1000000)), ((431451/1000000),(193909/250000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(153737/500000)⟩, ⟨13,8,true,(344367/1000000)⟩, ⟨14,6,true,(55217/200000)⟩, ⟨15,6,true,(150199/500000)⟩, ⟨16,8,true,(180473/500000)⟩, ⟨17,7,false,(574927/1000000)⟩, ⟨18,9,false,(193909/250000)⟩, ⟨19,7,false,(502277/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨20,9,false,(707581/1000000)⟩, ⟨21,7,true,(43301/200000)⟩, ⟨22,5,true,(163501/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor23.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor23 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hEHP hEHQ hAEP hAEQ hAPR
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
  exact coordinate_false p hs hstate36

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmmm
