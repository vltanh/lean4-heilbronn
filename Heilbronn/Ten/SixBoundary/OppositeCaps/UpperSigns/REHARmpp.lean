module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the RE/HA route rmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpp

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

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (2,6,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hP 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,4)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (2,6,4) false
    exact h
  let tb2 := (Bracket.fact (2,6,4) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (2,7,8) false
    exact h
  let tb3 := (Bracket.fact (2,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,2,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (2,7,5) false
    exact h
  let tb4 := (Bracket.fact (2,7,5) false) :: tb3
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
  have hf7 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb8 := (Bracket.fact (6,2,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (3,7,5) false
    exact h
  let tb9 := (Bracket.fact (3,7,5) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb10 := (Bracket.fact (7,2,1) false) :: tb9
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
  have hf12 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb14 := (Bracket.fact (6,9,4) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb15 := (Bracket.fact (7,9,4) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (9,2,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (347/500)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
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
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (7,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨0,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,5,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    signed_clause hs C10.terms (by simpa [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C11.terms (by
      have h := p.upper_area.1
      norm_num [C11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (7,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 21, 8], ⟨areaIndex (0,1,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [4, 16, 8], ⟨areaIndex (0,4,7), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [26, 10, 23, 15, 5], ⟨areaIndex (3,4,6), true, (116741/1000000)⟩⟩, ⟨.polynomial 3, [25, 9, 24, 10, 1], ⟨areaIndex (4,1,6), true, (129087/1000000)⟩⟩, ⟨.polynomial 4, [26, 8, 19, 0, 3], ⟨areaIndex (4,1,7), true, (67503/500000)⟩⟩, ⟨.polynomial 5, [16, 22, 9, 28, 15, 23, 7], ⟨areaIndex (3,6,7), true, (3507/31250)⟩⟩, ⟨.polynomial 6, [9, 27, 2], ⟨areaIndex (0,1,6), false, (265451/500000)⟩⟩, ⟨.polynomial 7, [10, 22, 2], ⟨areaIndex (0,4,7), false, (524983/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,7), false, (524983/1000000)⟩, ⟨areaIndex (0,1,6), false, (265451/500000)⟩, ⟨areaIndex (3,6,7), true, (3507/31250)⟩, ⟨areaIndex (4,1,7), true, (67503/500000)⟩, ⟨areaIndex (4,1,6), true, (129087/1000000)⟩, ⟨areaIndex (3,4,6), true, (116741/1000000)⟩, ⟨areaIndex (0,4,7), false, (566989/1000000)⟩, ⟨areaIndex (0,1,6), false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [5, 2, 14], ⟨areaIndex (3,4,7), true, (64393/200000)⟩⟩, ⟨.polynomial 9, [19, 3, 13], ⟨areaIndex (3,1,6), true, (18639/62500)⟩⟩, ⟨.polynomial 10, [29], ⟨areaIndex (0,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 11, [24], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [15, 8, 28, 33, 36, 25], ⟨areaIndex (3,4,6), true, (128781/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [16, 9, 29, 34, 2, 13], ⟨areaIndex (3,1,6), false, (570151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,1, false⟩, [6, 20, 28, 35, 36, 9], ⟨areaIndex (4,1,6), true, (146857/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,1, false⟩, [8, 19, 29, 30, 37, 0], ⟨areaIndex (4,1,7), true, (29459/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,7), true, (29459/200000)⟩, ⟨areaIndex (4,1,6), true, (146857/1000000)⟩, ⟨areaIndex (3,1,6), false, (570151/1000000)⟩, ⟨areaIndex (3,4,6), true, (128781/1000000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (18639/62500)⟩, ⟨areaIndex (3,4,7), true, (64393/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [16, 0, 26, 7, 5, 38], ⟨areaIndex (0,1,7), true, (60261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [17, 1, 27, 8, 17], ⟨areaIndex (3,4,7), false, (3181/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [18, 2, 28, 9, 19, 6], ⟨areaIndex (4,5,7), false, (103871/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [1, 25, 13, 6, 31, 28, 24], ⟨areaIndex (5,1,6), true, (36707/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 24, 14, 30, 32, 0], ⟨areaIndex (5,1,7), true, (46589/500000)⟩⟩, ⟨.polynomial 0, [24, 42, 6], ⟨areaIndex (0,1,6), false, (128283/250000)⟩⟩, ⟨.polynomial 1, [25, 5, 6], ⟨areaIndex (0,4,7), false, (121293/250000)⟩⟩, ⟨.polynomial 1, [26, 43, 6], ⟨areaIndex (4,1,7), false, (353467/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,1,7), false, (353467/1000000)⟩, ⟨areaIndex (0,4,7), false, (121293/250000)⟩, ⟨areaIndex (0,1,6), false, (128283/250000)⟩, ⟨areaIndex (5,1,7), true, (46589/500000)⟩, ⟨areaIndex (5,1,6), true, (36707/250000)⟩, ⟨areaIndex (4,5,7), false, (103871/250000)⟩, ⟨areaIndex (3,4,7), false, (3181/5000)⟩, ⟨areaIndex (0,1,7), true, (60261/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 12, [41, 7, 3], ⟨areaIndex (0,5,1), true, (3067/10000)⟩⟩, ⟨.polynomial 2, [49, 10, 46, 38, 28], ⟨areaIndex (3,4,6), true, (13471/100000)⟩⟩, ⟨.polynomial 3, [48, 32, 47, 10, 3], ⟨areaIndex (4,1,6), true, (161263/1000000)⟩⟩, ⟨.polynomial 4, [49, 31, 10, 0, 5], ⟨areaIndex (4,1,7), true, (163657/1000000)⟩⟩, ⟨.polynomial 13, [48, 32, 11, 34, 4], ⟨areaIndex (0,6,7), true, (105117/1000000)⟩⟩, ⟨.polynomial 5, [19, 46, 33, 52, 39, 47, 31], ⟨areaIndex (3,6,7), true, (114933/1000000)⟩⟩, ⟨.polynomial 6, [33, 51, 3], ⟨areaIndex (0,1,6), false, (249363/500000)⟩⟩, ⟨.polynomial 7, [34, 14, 3], ⟨areaIndex (0,4,7), false, (46881/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,7), false, (46881/100000)⟩, ⟨areaIndex (0,1,6), false, (249363/500000)⟩, ⟨areaIndex (3,6,7), true, (114933/1000000)⟩, ⟨areaIndex (0,6,7), true, (105117/1000000)⟩, ⟨areaIndex (4,1,7), true, (163657/1000000)⟩, ⟨areaIndex (4,1,6), true, (161263/1000000)⟩, ⟨areaIndex (3,4,6), true, (13471/100000)⟩, ⟨areaIndex (0,5,1), true, (3067/10000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 14, [53, 3, 38], ⟨areaIndex (0,4,7), true, (291117/1000000)⟩⟩, ⟨.polynomial 15, [16, 4, 37], ⟨areaIndex (0,1,6), true, (318639/1000000)⟩⟩, ⟨.polynomial 8, [8, 4, 40], ⟨areaIndex (3,4,7), true, (342643/1000000)⟩⟩, ⟨.polynomial 16, [7, 16], ⟨areaIndex (5,1,7), true, (24297/250000)⟩⟩, ⟨.polynomial 10, [11], ⟨areaIndex (0,3,1), true, (3067/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [40, 10, 3, 58, 61, 50], ⟨areaIndex (3,4,6), true, (34879/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [41, 11, 4, 59, 1, 38], ⟨areaIndex (3,1,6), false, (514843/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,1, false⟩, [7, 45, 10, 60, 61, 11], ⟨areaIndex (4,1,6), true, (170137/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,6), true, (170137/1000000)⟩, ⟨areaIndex (3,1,6), false, (514843/1000000)⟩, ⟨areaIndex (3,4,6), true, (34879/250000)⟩, ⟨areaIndex (0,3,1), true, (3067/10000)⟩, ⟨areaIndex (5,1,7), true, (24297/250000)⟩, ⟨areaIndex (3,4,7), true, (342643/1000000)⟩, ⟨areaIndex (0,1,6), true, (318639/1000000)⟩, ⟨areaIndex (0,4,7), true, (291117/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,1, false⟩, [9, 44, 11, 23, 62, 0], ⟨areaIndex (4,1,7), true, (170529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [41, 0, 51, 6, 4, 63], ⟨areaIndex (0,1,7), true, (133307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [42, 1, 52, 7, 42], ⟨areaIndex (3,4,7), false, (306483/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [43, 2, 53, 8, 44, 31], ⟨areaIndex (4,5,7), false, (102281/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [1, 50, 14, 6, 56, 53, 8], ⟨areaIndex (5,1,6), true, (15177/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 49, 15, 55, 57, 0], ⟨areaIndex (5,1,7), true, (104081/1000000)⟩⟩, ⟨.polynomial 0, [49, 67, 6], ⟨areaIndex (0,1,6), false, (122463/250000)⟩⟩, ⟨.polynomial 1, [50, 5, 6], ⟨areaIndex (0,4,7), false, (449153/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,7), false, (449153/1000000)⟩, ⟨areaIndex (0,1,6), false, (122463/250000)⟩, ⟨areaIndex (5,1,7), true, (104081/1000000)⟩, ⟨areaIndex (5,1,6), true, (15177/100000)⟩, ⟨areaIndex (4,5,7), false, (102281/250000)⟩, ⟨areaIndex (3,4,7), false, (306483/500000)⟩, ⟨areaIndex (0,1,7), true, (133307/1000000)⟩, ⟨areaIndex (4,1,7), true, (170529/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 1, [51, 15, 6], ⟨areaIndex (4,1,7), false, (65713/200000)⟩⟩, ⟨.polynomial 12, [66, 7, 3], ⟨areaIndex (0,5,1), true, (82597/250000)⟩⟩, ⟨.polynomial 17, [12, 20, 56], ⟨areaIndex (3,4,7), true, (347449/1000000)⟩⟩, ⟨.polynomial 2, [75, 11, 72, 64, 54], ⟨areaIndex (3,4,6), true, (142477/1000000)⟩⟩, ⟨.polynomial 3, [74, 58, 73, 11, 4], ⟨areaIndex (4,1,6), true, (89503/500000)⟩⟩, ⟨.polynomial 4, [75, 57, 11, 0, 6], ⟨areaIndex (4,1,7), true, (22559/125000)⟩⟩, ⟨.polynomial 13, [21, 58, 12, 60, 5], ⟨areaIndex (0,6,7), true, (30033/250000)⟩⟩, ⟨.polynomial 18, [4, 59, 65, 61, 6], ⟨areaIndex (3,6,7), true, (31167/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,6,7), true, (31167/250000)⟩, ⟨areaIndex (0,6,7), true, (30033/250000)⟩, ⟨areaIndex (4,1,7), true, (22559/125000)⟩, ⟨areaIndex (4,1,6), true, (89503/500000)⟩, ⟨areaIndex (3,4,6), true, (142477/1000000)⟩, ⟨areaIndex (3,4,7), true, (347449/1000000)⟩, ⟨areaIndex (0,5,1), true, (82597/250000)⟩, ⟨areaIndex (4,1,7), false, (65713/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [59, 77, 3], ⟨areaIndex (0,1,6), false, (480983/1000000)⟩⟩, ⟨.polynomial 7, [60, 15, 3], ⟨areaIndex (0,4,7), false, (43921/100000)⟩⟩, ⟨.polynomial 14, [79, 3, 64], ⟨areaIndex (0,4,7), true, (76533/250000)⟩⟩, ⟨.polynomial 15, [17, 4, 63], ⟨areaIndex (0,1,6), true, (346439/1000000)⟩⟩, ⟨.polynomial 8, [8, 4, 66], ⟨areaIndex (3,4,7), true, (72029/200000)⟩⟩, ⟨.polynomial 16, [7, 17], ⟨areaIndex (5,1,7), true, (13537/125000)⟩⟩, ⟨.polynomial 10, [12], ⟨areaIndex (0,3,1), true, (82597/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [66, 10, 3, 84, 87, 76], ⟨areaIndex (3,4,6), true, (36359/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,6), true, (36359/250000)⟩, ⟨areaIndex (0,3,1), true, (82597/250000)⟩, ⟨areaIndex (5,1,7), true, (13537/125000)⟩, ⟨areaIndex (3,4,7), true, (72029/200000)⟩, ⟨areaIndex (0,1,6), true, (346439/1000000)⟩, ⟨areaIndex (0,4,7), true, (76533/250000)⟩, ⟨areaIndex (0,4,7), false, (43921/100000)⟩, ⟨areaIndex (0,1,6), false, (480983/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [67, 11, 4, 85, 1, 64], ⟨areaIndex (3,1,6), false, (481331/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,1, false⟩, [7, 71, 10, 86, 87, 11], ⟨areaIndex (4,1,6), true, (46291/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,1, false⟩, [9, 70, 11, 24, 88, 0], ⟨areaIndex (4,1,7), true, (92753/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [67, 0, 77, 6, 4, 89], ⟨areaIndex (0,1,7), true, (143561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [68, 1, 78, 7, 68], ⟨areaIndex (3,4,7), false, (597989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [69, 2, 79, 8, 70, 57], ⟨areaIndex (4,5,7), false, (403741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [1, 76, 14, 6, 82, 79, 8], ⟨areaIndex (5,1,6), true, (16063/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 75, 15, 81, 83, 0], ⟨areaIndex (5,1,7), true, (113039/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,1,7), true, (113039/1000000)⟩, ⟨areaIndex (5,1,6), true, (16063/100000)⟩, ⟨areaIndex (4,5,7), false, (403741/1000000)⟩, ⟨areaIndex (3,4,7), false, (597989/1000000)⟩, ⟨areaIndex (0,1,7), true, (143561/1000000)⟩, ⟨areaIndex (4,1,7), true, (92753/500000)⟩, ⟨areaIndex (4,1,6), true, (46291/250000)⟩, ⟨areaIndex (3,1,6), false, (481331/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [75, 93, 6], ⟨areaIndex (0,1,6), false, (18993/40000)⟩⟩, ⟨.polynomial 1, [76, 5, 6], ⟨areaIndex (0,4,7), false, (211961/500000)⟩⟩, ⟨.polynomial 1, [77, 15, 6], ⟨areaIndex (4,1,7), false, (4739/15625)⟩⟩, ⟨.polynomial 12, [92, 7, 3], ⟨areaIndex (0,5,1), true, (437/1250)⟩⟩, ⟨.polynomial 17, [12, 20, 82], ⟨areaIndex (3,4,7), true, (11347/31250)⟩⟩, ⟨.polynomial 19, [101, 9, 14, 18, 80], ⟨areaIndex (0,3,7), true, (182217/1000000)⟩⟩, ⟨.polynomial 2, [102, 12, 99, 91, 81], ⟨areaIndex (3,4,6), true, (14749/100000)⟩⟩, ⟨.polynomial 3, [101, 85, 100, 12, 5], ⟨areaIndex (4,1,6), true, (96473/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,1,6), true, (96473/500000)⟩, ⟨areaIndex (3,4,6), true, (14749/100000)⟩, ⟨areaIndex (0,3,7), true, (182217/1000000)⟩, ⟨areaIndex (3,4,7), true, (11347/31250)⟩, ⟨areaIndex (0,5,1), true, (437/1250)⟩, ⟨areaIndex (4,1,7), false, (4739/15625)⟩, ⟨areaIndex (0,4,7), false, (211961/500000)⟩, ⟨areaIndex (0,1,6), false, (18993/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [102, 84, 12, 0, 7], ⟨areaIndex (4,1,7), true, (24283/125000)⟩⟩, ⟨.polynomial 20, [5, 85, 13, 10, 8], ⟨areaIndex (5,1,7), true, (58519/500000)⟩⟩, ⟨.polynomial 13, [23, 86, 14, 88, 7], ⟨areaIndex (0,6,7), true, (137889/1000000)⟩⟩, ⟨.polynomial 18, [6, 87, 93, 89, 8], ⟨areaIndex (3,6,7), true, (27971/200000)⟩⟩, ⟨.polynomial 21, [107, 3, 101, 97, 6, 93, 87], ⟨areaIndex (3,5,7), true, (225097/1000000)⟩⟩, ⟨.polynomial 22, [22, 88, 98], ⟨areaIndex (0,3,4), true, (271399/1000000)⟩⟩, ⟨.polynomial 6, [89, 107, 6], ⟨areaIndex (0,1,6), false, (467043/1000000)⟩⟩, ⟨.polynomial 7, [90, 19, 6], ⟨areaIndex (0,4,7), false, (103791/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,7), false, (103791/250000)⟩, ⟨areaIndex (0,1,6), false, (467043/1000000)⟩, ⟨areaIndex (0,3,4), true, (271399/1000000)⟩, ⟨areaIndex (3,5,7), true, (225097/1000000)⟩, ⟨areaIndex (3,6,7), true, (27971/200000)⟩, ⟨areaIndex (0,6,7), true, (137889/1000000)⟩, ⟨areaIndex (5,1,7), true, (58519/500000)⟩, ⟨areaIndex (4,1,7), true, (24283/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [109, 5, 94], ⟨areaIndex (0,4,7), true, (323889/1000000)⟩⟩, ⟨.polynomial 23, [106, 21, 7], ⟨areaIndex (0,5,1), true, (353599/1000000)⟩⟩, ⟨.polynomial 15, [22, 7, 94], ⟨areaIndex (0,1,6), true, (7489/20000)⟩⟩, ⟨.polynomial 8, [12, 7, 97], ⟨areaIndex (3,4,7), true, (76069/200000)⟩⟩, ⟨.polynomial 24, [7, 102, 10], ⟨areaIndex (3,5,1), true, (87027/200000)⟩⟩, ⟨.polynomial 16, [12, 23], ⟨areaIndex (5,1,7), true, (23519/200000)⟩⟩, ⟨.polynomial 10, [4], ⟨areaIndex (0,3,1), true, (353599/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [98, 15, 4, 116, 9, 108], ⟨areaIndex (3,4,6), true, (155257/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6), true, (155257/1000000)⟩, ⟨areaIndex (0,3,1), true, (353599/1000000)⟩, ⟨areaIndex (5,1,7), true, (23519/200000)⟩, ⟨areaIndex (3,5,1), true, (87027/200000)⟩, ⟨areaIndex (3,4,7), true, (76069/200000)⟩, ⟨areaIndex (0,1,6), true, (7489/20000)⟩, ⟨areaIndex (0,5,1), true, (353599/1000000)⟩, ⟨areaIndex (0,4,7), true, (323889/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [99, 15, 28, 7, 1, 96], ⟨areaIndex (3,1,7), false, (11383/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,1, false⟩, [9, 103, 14, 118, 2, 97, 0], ⟨areaIndex (3,1,6), false, (445401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,1, false⟩, [10, 104, 15, 119, 120, 17], ⟨areaIndex (4,1,6), true, (99489/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,1, false⟩, [11, 105, 16, 120, 9, 108, 5], ⟨areaIndex (5,1,6), true, (21553/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,1, false⟩, [13, 104, 17, 32, 122, 1], ⟨areaIndex (4,1,7), true, (39871/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,1, false⟩, [14, 105, 18, 33, 11, 1], ⟨areaIndex (5,1,7), true, (12341/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [102, 1, 112, 10, 7, 124], ⟨areaIndex (0,1,7), true, (154061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [103, 2, 113, 11, 103], ⟨areaIndex (3,4,7), false, (29207/50000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,7), false, (29207/50000)⟩, ⟨areaIndex (0,1,7), true, (154061/1000000)⟩, ⟨areaIndex (5,1,7), true, (12341/100000)⟩, ⟨areaIndex (4,1,7), true, (39871/200000)⟩, ⟨areaIndex (5,1,6), true, (21553/125000)⟩, ⟨areaIndex (4,1,6), true, (99489/500000)⟩, ⟨areaIndex (3,1,6), false, (445401/1000000)⟩, ⟨areaIndex (3,1,7), false, (11383/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [0, 110, 20, 8, 11, 113, 2], ⟨areaIndex (5,1,6), true, (86531/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 109, 21, 115, 12, 0], ⟨areaIndex (5,1,7), true, (126991/1000000)⟩⟩, ⟨.polynomial 0, [109, 127, 7], ⟨areaIndex (0,1,6), false, (461011/1000000)⟩⟩, ⟨.polynomial 1, [110, 4, 6], ⟨areaIndex (0,4,7), false, (399573/1000000)⟩⟩, ⟨.polynomial 1, [111, 19, 5], ⟨areaIndex (4,1,7), false, (275039/1000000)⟩⟩, ⟨.polynomial 12, [126, 6, 3], ⟨areaIndex (0,5,1), true, (93513/250000)⟩⟩, ⟨.polynomial 25, [7, 27, 114], ⟨areaIndex (0,1,6), true, (7699/20000)⟩⟩, ⟨.polynomial 3, [133, 117, 132, 10, 3], ⟨areaIndex (4,1,6), true, (103963/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,1,6), true, (103963/500000)⟩, ⟨areaIndex (0,1,6), true, (7699/20000)⟩, ⟨areaIndex (0,5,1), true, (93513/250000)⟩, ⟨areaIndex (4,1,7), false, (275039/1000000)⟩, ⟨areaIndex (0,4,7), false, (399573/1000000)⟩, ⟨areaIndex (0,1,6), false, (461011/1000000)⟩, ⟨areaIndex (5,1,7), true, (126991/1000000)⟩, ⟨areaIndex (5,1,6), true, (86531/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [17, 116, 1, 122, 14], ⟨areaIndex (0,1,7), true, (154209/1000000)⟩⟩, ⟨.polynomial 4, [135, 117, 0, 1, 6], ⟨areaIndex (4,1,7), true, (13097/62500)⟩⟩, ⟨.polynomial 20, [4, 118, 1, 9, 7], ⟨areaIndex (5,1,7), true, (133347/1000000)⟩⟩, ⟨.polynomial 13, [26, 119, 2, 121, 6], ⟨areaIndex (0,6,7), true, (161661/1000000)⟩⟩, ⟨.polynomial 7, [119, 3, 2], ⟨areaIndex (0,4,7), false, (97307/250000)⟩⟩, ⟨.polynomial 14, [138, 1, 123], ⟨areaIndex (0,4,7), true, (347661/1000000)⟩⟩, ⟨.polynomial 23, [135, 5, 3], ⟨areaIndex (0,5,1), true, (95139/250000)⟩⟩, ⟨.polynomial 10, [0], ⟨areaIndex (0,3,1), true, (95139/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,1), true, (95139/250000)⟩, ⟨areaIndex (0,5,1), true, (95139/250000)⟩, ⟨areaIndex (0,4,7), true, (347661/1000000)⟩, ⟨areaIndex (0,4,7), false, (97307/250000)⟩, ⟨areaIndex (0,6,7), true, (161661/1000000)⟩, ⟨areaIndex (5,1,7), true, (133347/1000000)⟩, ⟨areaIndex (4,1,7), true, (13097/62500)⟩, ⟨areaIndex (0,1,7), true, (154209/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [123, 6, 7, 2, 123], ⟨areaIndex (0,1,7), false, (3059/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [124, 7, 8, 3, 1, 121], ⟨areaIndex (3,1,7), false, (6099/50000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,1, false⟩, [5, 128, 6, 143, 125, 1], ⟨areaIndex (0,1,6), false, (439937/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,1, false⟩, [6, 129, 7, 144, 3, 123, 1], ⟨areaIndex (3,1,6), false, (197931/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,1, false⟩, [1, 128, 8, 11, 4, 0], ⟨areaIndex (3,1,7), false, (86267/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,1,7), false, (86267/1000000)⟩, ⟨areaIndex (3,1,6), false, (197931/500000)⟩, ⟨areaIndex (0,1,6), false, (439937/1000000)⟩, ⟨areaIndex (3,1,7), false, (6099/50000)⟩, ⟨areaIndex (0,1,7), false, (3059/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : False := by
  have hs := signs_hold p hc hAFP hAFQ hAEP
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
  exact false_of_endpoints (index := areaIndex (3,1,7))
    (l := 135) (u := 0) (low := (93/1000)) (high := (86267/1000000))
    hstate15 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpp
