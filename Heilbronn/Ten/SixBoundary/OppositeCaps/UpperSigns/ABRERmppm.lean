module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/RE route rmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmppm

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (9,3,7) true, Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (1,7,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,3) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (6,0,3) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (1,6,4) true) :: tb1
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
  have hf3 : SFact.Holds W (Bracket.fact (1,7,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,7,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (1,7,4) true
    change 0 < sarea (W 1) (W 7) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (1,7,4) true) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb6 := (Bracket.fact (3,6,9) false) :: tb5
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
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb12 := (Bracket.fact (5,6,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 7) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (5,7,0) false
    exact h
  let tb13 := (Bracket.fact (5,7,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,9,0) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,0) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb17 := (Bracket.fact (2,4,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb19 := (Bracket.fact (2,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,6,7,8⟩) ht20
      (by decide : Plucker.infer ⟨0,2,6,7,8⟩ tb20 = some (Bracket.fact (0,7,8) false))
  let tb21 := (Bracket.fact (0,7,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (1,6,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 7 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 5 1 0 3 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 7 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 9 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 5 6 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,1,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,0,2,3,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 0 4 3 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.six 0 7 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 0 7 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 0 8 2 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C113

namespace C114
def rel : Relation := Relation.six 2 4 0 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C114

namespace C115
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.six 4 7 2 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C116

namespace C117
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C117

namespace C118
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨0,1,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C125

namespace C126
def rel : Relation := Relation.six 0 7 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C127

namespace C128
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C128

namespace C129
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C129

namespace C130
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C130

namespace C131
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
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
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel false (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel true (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    equation_clause hs C114.rel false (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel false (by decide) (by decide +kernel),
    equation_clause hs C117.rel false (by decide) (by decide +kernel),
    equation_clause hs C118.rel true (by decide) (by decide +kernel),
    equation_clause hs C119.rel true (by decide) (by decide +kernel),
    equation_clause hs C120.rel true (by decide) (by decide +kernel),
    equation_clause hs C121.rel true (by decide) (by decide +kernel),
    equation_clause hs C122.rel true (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel false (by decide) (by decide +kernel),
    equation_clause hs C126.rel true (by decide) (by decide +kernel),
    equation_clause hs C127.rel false (by decide) (by decide +kernel),
    equation_clause hs C128.rel false (by decide) (by decide +kernel),
    equation_clause hs C129.rel true (by decide) (by decide +kernel),
    equation_clause hs C130.rel false (by decide) (by decide +kernel),
    equation_clause hs C131.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 51, 23], ⟨areaIndex (0,4,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 0, [11, 61, 24], ⟨areaIndex (0,7,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [10, 47, 40], ⟨areaIndex (2,3,7), false, (47399/100000)⟩⟩, ⟨.polynomial 2, [76, 64, 73, 69, 19], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [77, 63, 76, 67, 17], ⟨areaIndex (0,2,8), true, (107811/1000000)⟩⟩, ⟨.polynomial 4, [78, 63, 72, 71, 21], ⟨areaIndex (0,3,9), true, (9161/31250)⟩⟩, ⟨.polynomial 5, [71, 65, 69, 68, 19], ⟨areaIndex (0,5,8), true, (368733/1000000)⟩⟩, ⟨.polynomial 6, [67, 60, 66, 61, 5], ⟨areaIndex (0,4,6), true, (129087/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,6), true, (129087/1000000)⟩, ⟨areaIndex (0,5,8), true, (368733/1000000)⟩, ⟨areaIndex (0,3,9), true, (9161/31250)⟩, ⟨areaIndex (0,2,8), true, (107811/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,3,7), false, (47399/100000)⟩, ⟨areaIndex (0,7,8), false, (566989/1000000)⟩, ⟨areaIndex (0,4,7), false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [81, 44, 2, 58, 21], ⟨areaIndex (2,3,9), true, (3209/25000)⟩⟩, ⟨.polynomial 8, [75, 42, 5, 48, 13], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [82, 48, 76, 55, 18], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩, ⟨.polynomial 10, [57, 49, 56, 51, 19], ⟨areaIndex (4,1,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 11, [62, 38, 58, 48, 16], ⟨areaIndex (2,4,9), true, (164701/1000000)⟩⟩, ⟨.polynomial 12, [9, 39, 68, 53, 14], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩, ⟨.polynomial 13, [54, 35, 46, 43, 16], ⟨areaIndex (4,1,9), true, (2259/20000)⟩⟩, ⟨.polynomial 14, [83, 53, 79, 60, 14], ⟨areaIndex (2,3,7), true, (8513/62500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,7), true, (8513/62500)⟩, ⟨areaIndex (4,1,9), true, (2259/20000)⟩, ⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (2,4,9), true, (164701/1000000)⟩, ⟨areaIndex (4,1,7), true, (157597/1000000)⟩, ⟨areaIndex (0,4,7), true, (68553/500000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (2,3,9), true, (3209/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [11, 53, 75, 64, 22], ⟨areaIndex (0,3,8), true, (14123/125000)⟩⟩, ⟨.polynomial 16, [41, 90, 59, 83, 4, 7, 28], ⟨areaIndex (2,4,6), true, (27069/250000)⟩⟩, ⟨.polynomial 17, [39, 84, 50, 80, 52, 4, 20], ⟨areaIndex (0,4,9), true, (136221/1000000)⟩⟩, ⟨.polynomial 18, [66, 70, 47, 14, 64, 12, 29], ⟨areaIndex (2,5,7), true, (118389/1000000)⟩⟩, ⟨.polynomial 19, [10, 65, 74, 70, 84, 2, 36], ⟨areaIndex (3,6,7), true, (95861/1000000)⟩⟩, ⟨.polynomial 20, [61, 63, 6, 70, 57, 64, 22], ⟨areaIndex (2,4,6), true, (146367/1000000)⟩⟩, ⟨.polynomial 21, [58, 90, 3, 6, 16, 67, 35], ⟨areaIndex (2,7,9), true, (14733/100000)⟩⟩, ⟨.polynomial 22, [60, 90, 82, 14, 6, 10, 36], ⟨areaIndex (2,8,9), true, (159219/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,8,9), true, (159219/1000000)⟩, ⟨areaIndex (2,7,9), true, (14733/100000)⟩, ⟨areaIndex (2,4,6), true, (146367/1000000)⟩, ⟨areaIndex (3,6,7), true, (95861/1000000)⟩, ⟨areaIndex (2,5,7), true, (118389/1000000)⟩, ⟨areaIndex (0,4,9), true, (136221/1000000)⟩, ⟨areaIndex (2,4,6), true, (27069/250000)⟩, ⟨areaIndex (0,3,8), true, (14123/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [78, 0, 75, 66, 77, 1, 38], ⟨areaIndex (6,7,8), true, (9461/100000)⟩⟩, ⟨.polynomial 24, [64, 82, 17, 60, 15, 54, 38], ⟨areaIndex (5,1,6), true, (13999/125000)⟩⟩, ⟨.polynomial 25, [92, 47, 62, 83, 20, 55, 28], ⟨areaIndex (0,4,9), true, (144547/1000000)⟩⟩, ⟨.polynomial 26, [67, 81, 13, 6, 23, 52, 40], ⟨areaIndex (1,6,7), true, (50483/500000)⟩⟩, ⟨.polynomial 27, [101, 52, 78, 80, 94, 70, 44], ⟨areaIndex (3,6,9), true, (71839/500000)⟩⟩, ⟨.polynomial 28, [42, 18, 67], ⟨areaIndex (0,3,7), false, (76153/125000)⟩⟩, ⟨.polynomial 29, [20, 84, 9], ⟨areaIndex (0,3,7), true, (148131/500000)⟩⟩, ⟨.polynomial 30, [20, 41, 54], ⟨areaIndex (0,7,8), false, (522883/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,7,8), false, (522883/1000000)⟩, ⟨areaIndex (0,3,7), true, (148131/500000)⟩, ⟨areaIndex (0,3,7), false, (76153/125000)⟩, ⟨areaIndex (3,6,9), true, (71839/500000)⟩, ⟨areaIndex (1,6,7), true, (50483/500000)⟩, ⟨areaIndex (0,4,9), true, (144547/1000000)⟩, ⟨areaIndex (5,1,6), true, (13999/125000)⟩, ⟨areaIndex (6,7,8), true, (9461/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [86, 85, 7], ⟨areaIndex (0,7,8), true, (28061/100000)⟩⟩, ⟨.polynomial 32, [17, 78, 71], ⟨areaIndex (2,3,4), true, (10069/31250)⟩⟩, ⟨.polynomial 33, [78, 77, 8], ⟨areaIndex (2,5,1), true, (37249/125000)⟩⟩, ⟨.polynomial 34, [68, 14, 7], ⟨areaIndex (3,1,7), true, (289827/1000000)⟩⟩, ⟨.polynomial 35, [69, 7, 54], ⟨areaIndex (3,1,9), true, (164839/500000)⟩⟩, ⟨.polynomial 36, [105, 5], ⟨areaIndex (0,2,8), true, (27279/200000)⟩⟩, ⟨.polynomial 37, [4], ⟨areaIndex (2,3,1), true, (10069/31250)⟩⟩, ⟨.polynomial 38, [79], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (10069/31250)⟩, ⟨areaIndex (0,2,8), true, (27279/200000)⟩, ⟨areaIndex (3,1,9), true, (164839/500000)⟩, ⟨areaIndex (3,1,7), true, (289827/1000000)⟩, ⟨areaIndex (2,5,1), true, (37249/125000)⟩, ⟨areaIndex (2,3,4), true, (10069/31250)⟩, ⟨areaIndex (0,7,8), true, (28061/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [54, 82, 92, 109, 106, 6, 76], ⟨areaIndex (3,4,6), true, (70607/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [55, 83, 93, 110, 10, 25, 71], ⟨areaIndex (3,6,7), true, (132823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [56, 84, 94, 111, 104, 89, 69], ⟨areaIndex (4,5,6), true, (114867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [56, 2, 35, 33, 102, 80], ⟨areaIndex (4,6,8), true, (30621/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [57, 82, 33, 13, 101, 79, 73], ⟨areaIndex (5,1,7), true, (31581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [58, 83, 34, 14, 100, 8, 30], ⟨areaIndex (1,7,9), true, (138703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, true⟩, [16, 4, 100, 36, 112, 35], ⟨areaIndex (0,4,6), true, (130111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [17, 5, 101, 37, 64, 44], ⟨areaIndex (2,3,6), false, (196393/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,6), false, (196393/500000)⟩, ⟨areaIndex (0,4,6), true, (130111/1000000)⟩, ⟨areaIndex (1,7,9), true, (138703/1000000)⟩, ⟨areaIndex (5,1,7), true, (31581/200000)⟩, ⟨areaIndex (4,6,8), true, (30621/100000)⟩, ⟨areaIndex (4,5,6), true, (114867/1000000)⟩, ⟨areaIndex (3,6,7), true, (132823/1000000)⟩, ⟨areaIndex (3,4,6), true, (70607/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [18, 6, 102, 38, 34, 88, 36], ⟨areaIndex (4,1,6), true, (206087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [19, 7, 103, 39, 22, 85, 71], ⟨areaIndex (4,6,9), true, (132631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [20, 8, 104, 40, 107, 85, 5], ⟨areaIndex (5,1,6), true, (77517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [21, 9, 105, 41, 106, 14, 5], ⟨areaIndex (1,6,9), true, (68593/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [62, 8, 105, 5, 65, 89], ⟨areaIndex (3,4,6), false, (287283/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [63, 9, 106, 6, 63], ⟨areaIndex (4,6,8), false, (264939/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [64, 77, 21, 43, 127, 20, 102], ⟨areaIndex (2,3,7), true, (178417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [23, 30, 108, 109, 44, 114], ⟨areaIndex (0,4,6), true, (7391/50000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,4,6), true, (7391/50000)⟩, ⟨areaIndex (2,3,7), true, (178417/1000000)⟩, ⟨areaIndex (4,6,8), false, (264939/500000)⟩, ⟨areaIndex (3,4,6), false, (287283/500000)⟩, ⟨areaIndex (1,6,9), true, (68593/500000)⟩, ⟨areaIndex (5,1,6), true, (77517/500000)⟩, ⟨areaIndex (4,6,9), true, (132631/1000000)⟩, ⟨areaIndex (4,1,6), true, (206087/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [64, 94, 101, 1, 73, 72], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 95, 102, 2, 128, 122, 119], ⟨areaIndex (0,5,7), true, (214509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [66, 96, 103, 3, 19, 62], ⟨areaIndex (3,1,7), false, (146019/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [67, 97, 104, 4, 24, 94, 88], ⟨areaIndex (5,1,7), true, (95247/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [68, 98, 105, 5, 102, 31, 10], ⟨areaIndex (6,7,9), true, (55427/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,1, false⟩, [66, 9, 103, 104, 66], ⟨areaIndex (2,1,6), false, (86349/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 10, 104, 105, 28, 102, 98], ⟨areaIndex (3,4,6), true, (5568/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [68, 11, 105, 106, 8, 27, 93], ⟨areaIndex (3,6,7), true, (145161/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,7), true, (145161/1000000)⟩, ⟨areaIndex (3,4,6), true, (5568/15625)⟩, ⟨areaIndex (2,1,6), false, (86349/250000)⟩, ⟨areaIndex (6,7,9), true, (55427/500000)⟩, ⟨areaIndex (5,1,7), true, (95247/500000)⟩, ⟨areaIndex (3,1,7), false, (146019/250000)⟩, ⟨areaIndex (0,5,7), true, (214509/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [69, 12, 106, 107, 109, 52, 86], ⟨areaIndex (4,6,7), true, (103437/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [70, 13, 107, 108, 45, 5, 84], ⟨areaIndex (5,6,7), true, (114803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [70, 17, 99, 3, 32, 27], ⟨areaIndex (2,3,6), true, (82593/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [71, 18, 100, 4, 28, 113], ⟨areaIndex (2,1,6), true, (15099/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [72, 19, 101, 5, 72], ⟨areaIndex (4,1,6), false, (427143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [16, 4, 5, 107, 65, 55, 125], ⟨areaIndex (0,1,7), true, (99101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [73, 92, 100, 108, 3, 48, 112], ⟨areaIndex (2,6,7), true, (106911/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [12, 43, 7, 104, 144, 141, 139], ⟨areaIndex (0,2,6), true, (15327/125000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,6), true, (15327/125000)⟩, ⟨areaIndex (2,6,7), true, (106911/1000000)⟩, ⟨areaIndex (0,1,7), true, (99101/1000000)⟩, ⟨areaIndex (4,1,6), false, (427143/1000000)⟩, ⟨areaIndex (2,1,6), true, (15099/125000)⟩, ⟨areaIndex (2,3,6), true, (82593/500000)⟩, ⟨areaIndex (5,6,7), true, (114803/1000000)⟩, ⟨areaIndex (4,6,7), true, (103437/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [18, 47, 95, 7, 16, 131], ⟨areaIndex (0,4,7), true, (161419/1000000)⟩⟩, ⟨.polynomial 39, [1, 17, 51], ⟨areaIndex (0,2,4), true, (416803/1000000)⟩⟩, ⟨.polynomial 40, [2, 128, 3], ⟨areaIndex (0,2,7), true, (322527/1000000)⟩⟩, ⟨.polynomial 41, [3, 127, 117], ⟨areaIndex (0,2,9), true, (38577/125000)⟩⟩, ⟨.polynomial 42, [89, 20, 13], ⟨areaIndex (0,3,6), false, (167579/500000)⟩⟩, ⟨.polynomial 43, [90, 4, 115], ⟨areaIndex (0,3,7), false, (584911/1000000)⟩⟩, ⟨.polynomial 44, [88, 22, 131], ⟨areaIndex (4,6,8), false, (512169/1000000)⟩⟩, ⟨.polynomial 0, [89, 6, 102], ⟨areaIndex (0,7,8), false, (49857/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,7,8), false, (49857/100000)⟩, ⟨areaIndex (4,6,8), false, (512169/1000000)⟩, ⟨areaIndex (0,3,7), false, (584911/1000000)⟩, ⟨areaIndex (0,3,6), false, (167579/500000)⟩, ⟨areaIndex (0,2,9), true, (38577/125000)⟩, ⟨areaIndex (0,2,7), true, (322527/1000000)⟩, ⟨areaIndex (0,2,4), true, (416803/1000000)⟩, ⟨areaIndex (0,4,7), true, (161419/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [25, 125, 118], ⟨areaIndex (2,3,4), true, (364417/1000000)⟩⟩, ⟨.polynomial 45, [59, 13, 32], ⟨areaIndex (2,4,1), true, (236623/500000)⟩⟩, ⟨.polynomial 46, [126, 14, 31], ⟨areaIndex (2,5,1), true, (184413/500000)⟩⟩, ⟨.polynomial 47, [15, 125, 31], ⟨areaIndex (2,1,9), true, (175489/500000)⟩⟩, ⟨.polynomial 48, [117, 20, 56], ⟨areaIndex (3,1,7), true, (339127/1000000)⟩⟩, ⟨.polynomial 49, [118, 56, 33], ⟨areaIndex (3,1,9), true, (46733/125000)⟩⟩, ⟨.polynomial 2, [159, 72, 156, 152, 102], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 6, [14, 140, 146, 141, 7], ⟨areaIndex (0,4,6), true, (39891/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,6), true, (39891/250000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (3,1,9), true, (46733/125000)⟩, ⟨areaIndex (3,1,7), true, (339127/1000000)⟩, ⟨areaIndex (2,1,9), true, (175489/500000)⟩, ⟨areaIndex (2,5,1), true, (184413/500000)⟩, ⟨areaIndex (2,4,1), true, (236623/500000)⟩, ⟨areaIndex (2,3,4), true, (364417/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [154, 121, 1, 25, 92], ⟨areaIndex (0,3,6), true, (4703/40000)⟩⟩, ⟨.polynomial 50, [8, 124, 50, 130, 93], ⟨areaIndex (2,3,5), true, (11093/50000)⟩⟩, ⟨.polynomial 51, [9, 123, 51, 27, 94], ⟨areaIndex (2,3,6), true, (2651/15625)⟩⟩, ⟨.polynomial 52, [52, 128, 139, 131, 99], ⟨areaIndex (3,1,8), true, (28639/200000)⟩⟩, ⟨.polynomial 53, [11, 6, 53, 128, 96], ⟨areaIndex (2,3,9), true, (258003/1000000)⟩⟩, ⟨.polynomial 54, [20, 130, 152, 131, 106], ⟨areaIndex (4,7,8), true, (47391/500000)⟩⟩, ⟨.polynomial 55, [6, 0, 153, 29, 15], ⟨areaIndex (0,4,7), true, (21211/125000)⟩⟩, ⟨.polynomial 10, [13, 133, 140, 135, 103], ⟨areaIndex (4,1,7), true, (82239/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,1,7), true, (82239/500000)⟩, ⟨areaIndex (0,4,7), true, (21211/125000)⟩, ⟨areaIndex (4,7,8), true, (47391/500000)⟩, ⟨areaIndex (2,3,9), true, (258003/1000000)⟩, ⟨areaIndex (3,1,8), true, (28639/200000)⟩, ⟨areaIndex (2,3,6), true, (2651/15625)⟩, ⟨areaIndex (2,3,5), true, (11093/50000)⟩, ⟨areaIndex (0,3,6), true, (4703/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [143, 117, 13, 123, 56], ⟨areaIndex (2,5,9), true, (6437/40000)⟩⟩, ⟨.polynomial 57, [138, 118, 132, 124, 57], ⟨areaIndex (3,5,9), true, (6661/40000)⟩⟩, ⟨.polynomial 58, [168, 138, 84, 59, 105], ⟨areaIndex (0,3,1), true, (113277/1000000)⟩⟩, ⟨.polynomial 12, [0, 84, 154, 139, 100], ⟨areaIndex (0,4,1), true, (56041/500000)⟩⟩, ⟨.polynomial 13, [140, 121, 14, 129, 102], ⟨areaIndex (4,1,9), true, (126317/1000000)⟩⟩, ⟨.polynomial 59, [24, 32, 13, 134, 38], ⟨areaIndex (0,1,6), false, (360097/1000000)⟩⟩, ⟨.polynomial 15, [64, 139, 161, 150, 108], ⟨areaIndex (0,3,8), true, (29253/250000)⟩⟩, ⟨.polynomial 60, [12, 76, 145, 169, 10, 15, 119], ⟨areaIndex (3,6,9), true, (37749/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,6,9), true, (37749/200000)⟩, ⟨areaIndex (0,3,8), true, (29253/250000)⟩, ⟨areaIndex (0,1,6), false, (360097/1000000)⟩, ⟨areaIndex (4,1,9), true, (126317/1000000)⟩, ⟨areaIndex (0,4,1), true, (56041/500000)⟩, ⟨areaIndex (0,3,1), true, (113277/1000000)⟩, ⟨areaIndex (3,5,9), true, (6661/40000)⟩, ⟨areaIndex (2,5,9), true, (6437/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [125, 170, 18, 166, 6, 4, 106], ⟨areaIndex (0,4,9), true, (20433/125000)⟩⟩, ⟨.polynomial 61, [4, 16, 19, 17, 141, 161, 109], ⟨areaIndex (0,6,9), true, (7163/62500)⟩⟩, ⟨.polynomial 62, [67, 160, 139, 31, 15, 36, 28], ⟨areaIndex (2,1,6), true, (131257/1000000)⟩⟩, ⟨.polynomial 63, [173, 23, 143, 177, 2, 68, 114], ⟨areaIndex (0,3,9), true, (73519/200000)⟩⟩, ⟨.polynomial 20, [148, 150, 7, 17, 144, 1, 109], ⟨areaIndex (2,4,6), true, (22209/125000)⟩⟩, ⟨.polynomial 21, [145, 34, 4, 54, 1, 154, 122], ⟨areaIndex (2,7,9), true, (5709/31250)⟩⟩, ⟨.polynomial 64, [176, 13, 151, 34, 172, 17, 122], ⟨areaIndex (2,4,9), true, (1091/5000)⟩⟩, ⟨.polynomial 22, [148, 35, 170, 18, 8, 0, 124], ⟨areaIndex (2,8,9), true, (34743/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,8,9), true, (34743/125000)⟩, ⟨areaIndex (2,4,9), true, (1091/5000)⟩, ⟨areaIndex (2,7,9), true, (5709/31250)⟩, ⟨areaIndex (2,4,6), true, (22209/125000)⟩, ⟨areaIndex (0,3,9), true, (73519/200000)⟩, ⟨areaIndex (2,1,6), true, (131257/1000000)⟩, ⟨areaIndex (0,6,9), true, (7163/62500)⟩, ⟨areaIndex (0,4,9), true, (20433/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [166, 0, 79, 154, 165, 2, 126], ⟨areaIndex (6,7,8), true, (59883/500000)⟩⟩, ⟨.polynomial 65, [39, 146, 4, 14, 25, 74, 117], ⟨areaIndex (0,2,6), true, (31461/250000)⟩⟩, ⟨.polynomial 66, [48, 15, 168, 149, 56, 147, 55], ⟨areaIndex (0,5,6), true, (61999/500000)⟩⟩, ⟨.polynomial 67, [162, 30, 143, 76, 160, 150, 119], ⟨areaIndex (2,5,7), true, (28277/200000)⟩⟩, ⟨.polynomial 68, [163, 30, 143, 77, 19, 156, 118], ⟨areaIndex (2,4,9), true, (230139/1000000)⟩⟩, ⟨.polynomial 69, [67, 78, 159, 157, 0, 150, 118], ⟨areaIndex (2,4,6), true, (46623/250000)⟩⟩, ⟨.polynomial 70, [138, 79, 160, 153, 21, 151, 119], ⟨areaIndex (2,5,6), true, (61161/500000)⟩⟩, ⟨.polynomial 71, [58, 80, 9, 152, 161, 34, 120], ⟨areaIndex (2,6,7), true, (7631/62500)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,6,7), true, (7631/62500)⟩, ⟨areaIndex (2,5,6), true, (61161/500000)⟩, ⟨areaIndex (2,4,6), true, (46623/250000)⟩, ⟨areaIndex (2,4,9), true, (230139/1000000)⟩, ⟨areaIndex (2,5,7), true, (28277/200000)⟩, ⟨areaIndex (0,5,6), true, (61999/500000)⟩, ⟨areaIndex (0,2,6), true, (31461/250000)⟩, ⟨areaIndex (6,7,8), true, (59883/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 72, [193, 77, 39, 5, 186, 1, 136], ⟨areaIndex (3,5,6), true, (204001/1000000)⟩⟩, ⟨.polynomial 26, [161, 175, 21, 57, 22, 56, 134], ⟨areaIndex (1,6,7), true, (110241/1000000)⟩⟩, ⟨.polynomial 73, [195, 28, 41, 89, 48, 153, 135], ⟨areaIndex (2,7,8), true, (178519/1000000)⟩⟩, ⟨.polynomial 74, [9, 8, 4], ⟨areaIndex (0,2,5), true, (93041/250000)⟩⟩, ⟨.polynomial 75, [10, 178, 4], ⟨areaIndex (0,2,7), true, (17047/50000)⟩⟩, ⟨.polynomial 76, [11, 19, 167], ⟨areaIndex (0,2,9), true, (83363/250000)⟩⟩, ⟨.polynomial 28, [139, 31, 164], ⟨areaIndex (0,3,7), false, (288321/500000)⟩⟩, ⟨.polynomial 77, [38, 12, 6], ⟨areaIndex (0,3,5), true, (222787/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,3,5), true, (222787/500000)⟩, ⟨areaIndex (0,3,7), false, (288321/500000)⟩, ⟨areaIndex (0,2,9), true, (83363/250000)⟩, ⟨areaIndex (0,2,7), true, (17047/50000)⟩, ⟨areaIndex (0,2,5), true, (93041/250000)⟩, ⟨areaIndex (2,7,8), true, (178519/1000000)⟩, ⟨areaIndex (1,6,7), true, (110241/1000000)⟩, ⟨areaIndex (3,5,6), true, (204001/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [39, 182, 64], ⟨areaIndex (0,3,7), true, (44467/125000)⟩⟩, ⟨.polynomial 78, [40, 23, 25], ⟨areaIndex (0,3,9), true, (6577/15625)⟩⟩, ⟨.polynomial 79, [42, 28, 61], ⟨areaIndex (0,4,1), false, (156919/250000)⟩⟩, ⟨.polynomial 80, [43, 141, 184], ⟨areaIndex (4,6,8), false, (20017/40000)⟩⟩, ⟨.polynomial 31, [186, 185, 19], ⟨areaIndex (0,7,8), true, (152883/500000)⟩⟩, ⟨.polynomial 81, [85, 71, 166], ⟨areaIndex (2,3,1), false, (322591/500000)⟩⟩, ⟨.polynomial 82, [16, 27, 85], ⟨areaIndex (2,4,1), true, (130959/250000)⟩⟩, ⟨.polynomial 83, [180, 12, 41], ⟨areaIndex (2,4,8), true, (366301/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,8), true, (366301/1000000)⟩, ⟨areaIndex (2,4,1), true, (130959/250000)⟩, ⟨areaIndex (2,3,1), false, (322591/500000)⟩, ⟨areaIndex (0,7,8), true, (152883/500000)⟩, ⟨areaIndex (4,6,8), false, (20017/40000)⟩, ⟨areaIndex (0,4,1), false, (156919/250000)⟩, ⟨areaIndex (0,3,9), true, (6577/15625)⟩, ⟨areaIndex (0,3,7), true, (44467/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [17, 29, 85], ⟨areaIndex (2,5,1), true, (408613/1000000)⟩⟩, ⟨.polynomial 84, [16, 170, 86], ⟨areaIndex (3,5,1), true, (90407/200000)⟩⟩, ⟨.polynomial 34, [171, 74, 16], ⟨areaIndex (3,1,7), true, (174201/500000)⟩⟩, ⟨.polynomial 35, [172, 35, 87], ⟨areaIndex (3,1,9), true, (418931/1000000)⟩⟩, ⟨.polynomial 37, [59], ⟨areaIndex (2,3,1), true, (364417/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨areaIndex (2,3,4), false, (322591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [158, 24, 54, 28, 199, 5, 171], ⟨areaIndex (5,1,6), true, (171549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [158, 24, 28, 29, 48, 188, 171], ⟨areaIndex (4,6,7), true, (21319/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,7), true, (21319/200000)⟩, ⟨areaIndex (5,1,6), true, (171549/1000000)⟩, ⟨areaIndex (2,3,4), false, (322591/500000)⟩, ⟨areaIndex (2,3,1), true, (364417/1000000)⟩, ⟨areaIndex (3,1,9), true, (418931/1000000)⟩, ⟨areaIndex (3,1,7), true, (174201/500000)⟩, ⟨areaIndex (3,5,1), true, (90407/200000)⟩, ⟨areaIndex (2,5,1), true, (408613/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [87, 24, 198, 30, 161, 141], ⟨areaIndex (2,3,6), false, (385893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [88, 25, 199, 31, 207, 192, 173], ⟨areaIndex (4,5,6), true, (2383/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [160, 188, 40, 32, 17, 91, 176], ⟨areaIndex (3,6,7), true, (152459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [160, 185, 52, 18, 206, 184], ⟨areaIndex (4,7,8), true, (47849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [161, 186, 53, 19, 203, 8, 47], ⟨areaIndex (1,7,9), true, (86507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [22, 2, 203, 60, 49, 189, 53], ⟨areaIndex (4,1,6), true, (27077/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [23, 3, 204, 61, 45, 186, 172], ⟨areaIndex (4,6,9), true, (141627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [24, 4, 205, 62, 206, 11, 2], ⟨areaIndex (1,6,9), true, (4047/25000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,6,9), true, (4047/25000)⟩, ⟨areaIndex (4,6,9), true, (141627/1000000)⟩, ⟨areaIndex (4,1,6), true, (27077/125000)⟩, ⟨areaIndex (1,7,9), true, (86507/500000)⟩, ⟨areaIndex (4,7,8), true, (47849/500000)⟩, ⟨areaIndex (3,6,7), true, (152459/1000000)⟩, ⟨areaIndex (4,5,6), true, (2383/20000)⟩, ⟨areaIndex (2,3,6), false, (385893/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [162, 4, 19, 57, 162], ⟨areaIndex (0,4,7), false, (14061/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [163, 5, 20, 58, 163], ⟨areaIndex (0,7,8), false, (487603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [164, 6, 21, 59, 227, 73, 202], ⟨areaIndex (2,3,7), true, (101607/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,1, true⟩, [165, 7, 22, 60, 24, 155], ⟨areaIndex (4,1,7), false, (431297/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [2, 43, 209, 210, 61, 215], ⟨areaIndex (0,4,6), true, (16473/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,4, true⟩, [3, 44, 210, 211, 173, 202, 21], ⟨areaIndex (2,4,6), false, (339193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [16, 196, 203, 3, 175, 174], ⟨areaIndex (0,2,7), false, (553553/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [17, 197, 204, 4, 35, 31, 221], ⟨areaIndex (0,5,7), true, (232223/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,5,7), true, (232223/1000000)⟩, ⟨areaIndex (0,2,7), false, (553553/1000000)⟩, ⟨areaIndex (2,4,6), false, (339193/1000000)⟩, ⟨areaIndex (0,4,6), true, (16473/100000)⟩, ⟨areaIndex (4,1,7), false, (431297/1000000)⟩, ⟨areaIndex (2,3,7), true, (101607/500000)⟩, ⟨areaIndex (0,7,8), false, (487603/1000000)⟩, ⟨areaIndex (0,4,7), false, (14061/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [18, 198, 205, 5, 34, 30, 55], ⟨areaIndex (0,7,9), true, (225079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 2,3, true⟩, [19, 199, 206, 6, 19], ⟨areaIndex (2,3,7), false, (229591/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [20, 200, 207, 7, 21, 166], ⟨areaIndex (3,1,7), false, (7141/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [21, 201, 208, 8, 26, 25, 192], ⟨areaIndex (5,1,7), true, (105979/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [22, 202, 209, 9, 67, 66, 191], ⟨areaIndex (5,7,9), true, (113389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [23, 203, 210, 10, 207, 61, 14], ⟨areaIndex (6,7,9), true, (122117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [173, 16, 59, 48, 214, 203, 74], ⟨areaIndex (3,6,8), true, (324/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,1, false⟩, [172, 15, 209, 60, 172], ⟨areaIndex (2,1,6), false, (160351/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,1,6), false, (160351/500000)⟩, ⟨areaIndex (3,6,8), true, (324/3125)⟩, ⟨areaIndex (6,7,9), true, (122117/1000000)⟩, ⟨areaIndex (5,7,9), true, (113389/1000000)⟩, ⟨areaIndex (5,1,7), true, (105979/500000)⟩, ⟨areaIndex (3,1,7), false, (7141/12500)⟩, ⟨areaIndex (2,3,7), false, (229591/500000)⟩, ⟨areaIndex (0,7,9), true, (225079/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [173, 16, 210, 61, 87, 208, 204], ⟨areaIndex (3,4,6), true, (370077/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [174, 17, 211, 62, 79, 31, 71], ⟨areaIndex (3,5,6), true, (228219/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [175, 18, 212, 63, 15, 31, 200], ⟨areaIndex (3,6,7), true, (165263/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [176, 19, 213, 64, 55, 7, 6], ⟨areaIndex (5,6,7), true, (137189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [176, 22, 205, 3, 238, 73], ⟨areaIndex (0,3,6), true, (15183/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [177, 23, 206, 4, 32, 38], ⟨areaIndex (2,1,6), true, (145643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [178, 24, 207, 5, 178], ⟨areaIndex (4,1,6), false, (206709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [179, 25, 208, 6, 77, 202, 196], ⟨areaIndex (5,6,9), true, (11117/100000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (5,6,9), true, (11117/100000)⟩, ⟨areaIndex (4,1,6), false, (206709/500000)⟩, ⟨areaIndex (2,1,6), true, (145643/1000000)⟩, ⟨areaIndex (0,3,6), true, (15183/125000)⟩, ⟨areaIndex (5,6,7), true, (137189/1000000)⟩, ⟨areaIndex (3,6,7), true, (165263/1000000)⟩, ⟨areaIndex (3,5,6), true, (228219/1000000)⟩, ⟨areaIndex (3,4,6), true, (370077/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [13, 54, 5, 209, 249, 246, 51], ⟨areaIndex (0,2,6), true, (66681/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [45, 64, 29, 33, 20, 236], ⟨areaIndex (0,4,7), true, (17933/100000)⟩⟩, ⟨.polynomial 39, [1, 21, 60], ⟨areaIndex (0,2,4), true, (60573/125000)⟩⟩, ⟨.polynomial 41, [2, 73, 221], ⟨areaIndex (0,2,9), true, (34097/100000)⟩⟩, ⟨.polynomial 85, [7, 234, 9], ⟨areaIndex (0,3,7), true, (379727/1000000)⟩⟩, ⟨.polynomial 44, [191, 24, 234], ⟨areaIndex (4,6,8), false, (495259/1000000)⟩⟩, ⟨.polynomial 0, [192, 4, 34], ⟨areaIndex (0,7,8), false, (477961/1000000)⟩⟩, ⟨.polynomial 1, [28, 228, 221], ⟨areaIndex (2,3,4), true, (194607/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,4), true, (194607/500000)⟩, ⟨areaIndex (0,7,8), false, (477961/1000000)⟩, ⟨areaIndex (4,6,8), false, (495259/1000000)⟩, ⟨areaIndex (0,3,7), true, (379727/1000000)⟩, ⟨areaIndex (0,2,9), true, (34097/100000)⟩, ⟨areaIndex (0,2,4), true, (60573/125000)⟩, ⟨areaIndex (0,4,7), true, (17933/100000)⟩, ⟨areaIndex (0,2,6), true, (66681/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [66, 10, 34], ⟨areaIndex (2,4,1), true, (548751/1000000)⟩⟩, ⟨.polynomial 46, [66, 11, 42], ⟨areaIndex (2,5,1), true, (219757/500000)⟩⟩, ⟨.polynomial 86, [16, 219, 43], ⟨areaIndex (3,5,1), true, (15399/31250)⟩⟩, ⟨.polynomial 48, [220, 16, 65], ⟨areaIndex (3,1,7), true, (46063/125000)⟩⟩, ⟨.polynomial 49, [221, 84, 36], ⟨areaIndex (3,1,9), true, (3549/8000)⟩⟩, ⟨.polynomial 6, [11, 242, 248, 243, 6], ⟨areaIndex (0,4,6), true, (169929/1000000)⟩⟩, ⟨.polynomial 51, [6, 223, 49, 21, 194], ⟨areaIndex (2,3,6), true, (195163/1000000)⟩⟩, ⟨.polynomial 52, [50, 228, 239, 231, 49], ⟨areaIndex (3,1,8), true, (30513/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,1,8), true, (30513/200000)⟩, ⟨areaIndex (2,3,6), true, (195163/1000000)⟩, ⟨areaIndex (0,4,6), true, (169929/1000000)⟩, ⟨areaIndex (3,1,9), true, (3549/8000)⟩, ⟨areaIndex (3,1,7), true, (46063/125000)⟩, ⟨areaIndex (3,5,1), true, (15399/31250)⟩, ⟨areaIndex (2,5,1), true, (219757/500000)⟩, ⟨areaIndex (2,4,1), true, (548751/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 53, [8, 3, 51, 228, 196], ⟨areaIndex (2,3,9), true, (156497/500000)⟩⟩, ⟨.polynomial 87, [1, 223, 4, 224, 30], ⟨areaIndex (3,8,9), true, (19411/200000)⟩⟩, ⟨.polynomial 88, [15, 231, 253, 10, 207], ⟨areaIndex (2,4,8), true, (187757/500000)⟩⟩, ⟨.polynomial 89, [16, 223, 257, 240, 42], ⟨areaIndex (2,4,5), true, (170709/1000000)⟩⟩, ⟨.polynomial 54, [18, 233, 255, 234, 209], ⟨areaIndex (4,7,8), true, (96767/1000000)⟩⟩, ⟨.polynomial 55, [7, 0, 256, 53, 15], ⟨areaIndex (0,4,7), true, (45643/250000)⟩⟩, ⟨.polynomial 10, [13, 236, 243, 238, 56], ⟨areaIndex (4,1,7), true, (2799/15625)⟩⟩, ⟨.polynomial 56, [3, 220, 13, 226, 159], ⟨areaIndex (2,5,9), true, (185459/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,9), true, (185459/1000000)⟩, ⟨areaIndex (4,1,7), true, (2799/15625)⟩, ⟨areaIndex (0,4,7), true, (45643/250000)⟩, ⟨areaIndex (4,7,8), true, (96767/1000000)⟩, ⟨areaIndex (2,4,5), true, (170709/1000000)⟩, ⟨areaIndex (2,4,8), true, (187757/500000)⟩, ⟨areaIndex (3,8,9), true, (19411/200000)⟩, ⟨areaIndex (2,3,9), true, (156497/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [241, 221, 13, 227, 160], ⟨areaIndex (3,5,9), true, (93649/500000)⟩⟩, ⟨.polynomial 90, [271, 234, 257, 60, 33], ⟨areaIndex (0,3,1), true, (26529/200000)⟩⟩, ⟨.polynomial 12, [0, 101, 257, 242, 203], ⟨areaIndex (0,4,1), true, (58911/500000)⟩⟩, ⟨.polynomial 13, [243, 224, 14, 232, 205], ⟨areaIndex (4,1,9), true, (136147/1000000)⟩⟩, ⟨.polynomial 59, [14, 237, 260, 35, 29], ⟨areaIndex (0,3,6), true, (30369/250000)⟩⟩, ⟨.polynomial 91, [64, 15, 238, 26, 14, 2, 218], ⟨areaIndex (2,1,6), true, (38717/250000)⟩⟩, ⟨.polynomial 60, [15, 101, 248, 272, 13, 16, 222], ⟨areaIndex (3,6,9), true, (27107/125000)⟩⟩, ⟨.polynomial 17, [228, 273, 18, 269, 6, 4, 209], ⟨areaIndex (0,4,9), true, (90067/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,9), true, (90067/500000)⟩, ⟨areaIndex (3,6,9), true, (27107/125000)⟩, ⟨areaIndex (2,1,6), true, (38717/250000)⟩, ⟨areaIndex (0,3,6), true, (30369/250000)⟩, ⟨areaIndex (4,1,9), true, (136147/1000000)⟩, ⟨areaIndex (0,4,1), true, (58911/500000)⟩, ⟨areaIndex (0,3,1), true, (26529/200000)⟩, ⟨areaIndex (3,5,9), true, (93649/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 92, [41, 0, 14, 18, 1, 267, 221], ⟨areaIndex (6,8,9), true, (27651/125000)⟩⟩, ⟨.polynomial 19, [4, 254, 263, 25, 28, 91, 225], ⟨areaIndex (3,6,7), true, (21433/125000)⟩⟩, ⟨.polynomial 93, [264, 15, 77, 92, 263, 255, 226], ⟨areaIndex (6,7,8), true, (145789/1000000)⟩⟩, ⟨.polynomial 20, [251, 253, 7, 20, 247, 5, 212], ⟨areaIndex (2,4,6), true, (48667/250000)⟩⟩, ⟨.polynomial 94, [10, 254, 245, 32, 268, 19, 217], ⟨areaIndex (0,3,6), true, (15887/125000)⟩⟩, ⟨.polynomial 65, [34, 246, 1, 11, 23, 72, 217], ⟨areaIndex (0,2,6), true, (151527/1000000)⟩⟩, ⟨.polynomial 66, [42, 12, 268, 27, 54, 247, 51], ⟨areaIndex (0,5,6), true, (37469/250000)⟩⟩, ⟨.polynomial 95, [269, 26, 49, 13, 54, 248, 52], ⟨areaIndex (0,6,9), true, (68607/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,6,9), true, (68607/500000)⟩, ⟨areaIndex (0,5,6), true, (37469/250000)⟩, ⟨areaIndex (0,2,6), true, (151527/1000000)⟩, ⟨areaIndex (0,3,6), true, (15887/125000)⟩, ⟨areaIndex (2,4,6), true, (48667/250000)⟩, ⟨areaIndex (6,7,8), true, (145789/1000000)⟩, ⟨areaIndex (3,6,7), true, (21433/125000)⟩, ⟨areaIndex (6,8,9), true, (27651/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [20, 28, 244, 75, 261, 29, 220], ⟨areaIndex (2,5,7), true, (81361/500000)⟩⟩, ⟨.polynomial 68, [21, 28, 244, 76, 17, 257, 219], ⟨areaIndex (2,4,9), true, (33989/125000)⟩⟩, ⟨.polynomial 69, [67, 77, 260, 258, 0, 251, 219], ⟨areaIndex (2,4,6), true, (204987/1000000)⟩⟩, ⟨.polynomial 69, [61, 220, 261, 259, 1, 252, 78], ⟨areaIndex (4,6,9), false, (197869/500000)⟩⟩, ⟨.polynomial 70, [44, 79, 262, 33, 20, 253, 221], ⟨areaIndex (2,5,6), true, (75063/500000)⟩⟩, ⟨.polynomial 96, [4, 32, 56, 80, 21, 33, 223], ⟨areaIndex (2,7,9), true, (8299/40000)⟩⟩, ⟨.polynomial 71, [56, 81, 0, 255, 264, 34, 223], ⟨areaIndex (2,6,7), true, (71063/500000)⟩⟩, ⟨.polynomial 97, [36, 268, 37, 261, 82, 251, 67], ⟨areaIndex (2,3,5), true, (55921/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,5), true, (55921/200000)⟩, ⟨areaIndex (2,6,7), true, (71063/500000)⟩, ⟨areaIndex (2,7,9), true, (8299/40000)⟩, ⟨areaIndex (2,5,6), true, (75063/500000)⟩, ⟨areaIndex (4,6,9), false, (197869/500000)⟩, ⟨areaIndex (2,4,6), true, (204987/1000000)⟩, ⟨areaIndex (2,4,9), true, (33989/125000)⟩, ⟨areaIndex (2,5,7), true, (81361/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 98, [245, 262, 35, 252, 23, 25, 226], ⟨areaIndex (4,7,9), true, (95217/1000000)⟩⟩, ⟨.polynomial 72, [298, 79, 41, 10, 291, 4, 241], ⟨areaIndex (3,5,6), true, (251597/1000000)⟩⟩, ⟨.polynomial 26, [266, 280, 23, 16, 24, 82, 239], ⟨areaIndex (1,6,7), true, (29453/250000)⟩⟩, ⟨.polynomial 73, [300, 30, 43, 94, 48, 258, 240], ⟨areaIndex (2,7,8), true, (41241/200000)⟩⟩, ⟨.polynomial 74, [14, 13, 7], ⟨areaIndex (0,2,5), true, (451529/1000000)⟩⟩, ⟨.polynomial 75, [15, 283, 6], ⟨areaIndex (0,2,7), true, (386653/1000000)⟩⟩, ⟨.polynomial 76, [16, 14, 272], ⟨areaIndex (0,2,9), true, (381741/1000000)⟩⟩, ⟨.polynomial 28, [244, 33, 269], ⟨areaIndex (0,3,7), false, (281879/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,7), false, (281879/500000)⟩, ⟨areaIndex (0,2,9), true, (381741/1000000)⟩, ⟨areaIndex (0,2,7), true, (386653/1000000)⟩, ⟨areaIndex (0,2,5), true, (451529/1000000)⟩, ⟨areaIndex (2,7,8), true, (41241/200000)⟩, ⟨areaIndex (1,6,7), true, (29453/250000)⟩, ⟨areaIndex (3,5,6), true, (251597/1000000)⟩, ⟨areaIndex (4,7,9), true, (95217/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [19, 17, 6], ⟨areaIndex (0,3,5), true, (528569/1000000)⟩⟩, ⟨.polynomial 29, [20, 287, 23], ⟨areaIndex (0,3,7), true, (9789/25000)⟩⟩, ⟨.polynomial 78, [21, 18, 27], ⟨areaIndex (0,3,9), true, (240583/500000)⟩⟩, ⟨.polynomial 80, [45, 245, 288], ⟨areaIndex (4,6,8), false, (24503/50000)⟩⟩, ⟨.polynomial 30, [38, 246, 39], ⟨areaIndex (0,7,8), false, (9473/20000)⟩⟩, ⟨.polynomial 31, [291, 290, 26], ⟨areaIndex (0,7,8), true, (331789/1000000)⟩⟩, ⟨.polynomial 99, [291, 22, 29], ⟨areaIndex (0,8,9), true, (225711/500000)⟩⟩, ⟨.polynomial 81, [94, 71, 272], ⟨areaIndex (2,3,1), false, (122719/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,1), false, (122719/200000)⟩, ⟨areaIndex (0,8,9), true, (225711/500000)⟩, ⟨areaIndex (0,7,8), true, (331789/1000000)⟩, ⟨areaIndex (0,7,8), false, (9473/20000)⟩, ⟨areaIndex (4,6,8), false, (24503/50000)⟩, ⟨areaIndex (0,3,9), true, (240583/500000)⟩, ⟨areaIndex (0,3,7), true, (9789/25000)⟩, ⟨areaIndex (0,3,5), true, (528569/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [21, 34, 90], ⟨areaIndex (2,4,1), true, (576471/1000000)⟩⟩, ⟨.polynomial 100, [83, 283, 21], ⟨areaIndex (2,4,9), false, (641931/1000000)⟩⟩, ⟨.polynomial 83, [287, 14, 45], ⟨areaIndex (2,4,8), true, (98993/250000)⟩⟩, ⟨.polynomial 33, [22, 37, 100], ⟨areaIndex (2,5,1), true, (476543/1000000)⟩⟩, ⟨.polynomial 101, [38, 286, 92], ⟨areaIndex (2,1,9), true, (102437/250000)⟩⟩, ⟨.polynomial 102, [283, 275, 20], ⟨areaIndex (3,4,9), true, (281217/1000000)⟩⟩, ⟨.polynomial 84, [20, 279, 103], ⟨areaIndex (3,5,1), true, (258073/500000)⟩⟩, ⟨.polynomial 34, [280, 37, 20], ⟨areaIndex (3,1,7), true, (95569/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,1,7), true, (95569/250000)⟩, ⟨areaIndex (3,5,1), true, (258073/500000)⟩, ⟨areaIndex (3,4,9), true, (281217/1000000)⟩, ⟨areaIndex (2,1,9), true, (102437/250000)⟩, ⟨areaIndex (2,5,1), true, (476543/1000000)⟩, ⟨areaIndex (2,4,8), true, (98993/250000)⟩, ⟨areaIndex (2,4,9), false, (641931/1000000)⟩, ⟨areaIndex (2,4,1), true, (576471/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [281, 41, 96], ⟨areaIndex (3,1,9), true, (58967/125000)⟩⟩, ⟨.polynomial 103, [105, 52, 38], ⟨areaIndex (4,6,8), true, (349151/1000000)⟩⟩, ⟨.polynomial 36, [20, 13], ⟨areaIndex (0,2,8), true, (12977/62500)⟩⟩, ⟨.polynomial 37, [67], ⟨areaIndex (2,3,1), true, (194607/500000)⟩⟩, ⟨.polynomial 37, [12], ⟨areaIndex (2,3,4), false, (122719/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [269, 34, 63, 39, 310, 9, 282], ⟨areaIndex (5,1,6), true, (38831/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [270, 35, 64, 40, 309, 9, 50], ⟨areaIndex (1,6,9), true, (90241/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [270, 34, 40, 41, 57, 300, 283], ⟨areaIndex (4,6,7), true, (14061/125000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,6,7), true, (14061/125000)⟩, ⟨areaIndex (1,6,9), true, (90241/500000)⟩, ⟨areaIndex (5,1,6), true, (38831/200000)⟩, ⟨areaIndex (2,3,4), false, (122719/200000)⟩, ⟨areaIndex (2,3,1), true, (194607/500000)⟩, ⟨areaIndex (0,2,8), true, (12977/62500)⟩, ⟨areaIndex (4,6,8), true, (349151/1000000)⟩, ⟨areaIndex (3,1,9), true, (58967/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [97, 33, 310, 42, 273, 94], ⟨areaIndex (2,3,6), false, (375419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [98, 34, 311, 43, 319, 61, 285], ⟨areaIndex (4,5,6), true, (12343/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [271, 296, 60, 24, 317, 295], ⟨areaIndex (4,7,8), true, (48563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [27, 49, 313, 46, 56, 299, 60], ⟨areaIndex (4,1,6), true, (226693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [28, 50, 314, 47, 52, 14, 35], ⟨areaIndex (4,6,9), true, (151727/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [271, 11, 314, 71, 274, 298], ⟨areaIndex (3,4,6), false, (105053/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [272, 3, 24, 64, 272], ⟨areaIndex (0,4,7), false, (162037/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [273, 4, 25, 65, 273], ⟨areaIndex (0,7,8), false, (473291/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,7,8), false, (473291/1000000)⟩, ⟨areaIndex (0,4,7), false, (162037/500000)⟩, ⟨areaIndex (3,4,6), false, (105053/200000)⟩, ⟨areaIndex (4,6,9), true, (151727/1000000)⟩, ⟨areaIndex (4,1,6), true, (226693/1000000)⟩, ⟨areaIndex (4,7,8), true, (48563/500000)⟩, ⟨areaIndex (4,5,6), true, (12343/100000)⟩, ⟨areaIndex (2,3,6), false, (375419/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [274, 5, 26, 66, 337, 80, 312], ⟨areaIndex (2,3,7), true, (1397/6250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 54, 318, 319, 67, 324], ⟨areaIndex (0,4,6), true, (172243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,4, true⟩, [2, 55, 319, 320, 282, 311, 23], ⟨areaIndex (2,4,6), false, (161377/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,7, false⟩, [3, 56, 320, 321, 4, 8], ⟨areaIndex (4,6,7), false, (177631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [15, 306, 313, 3, 285, 284], ⟨areaIndex (0,2,7), false, (546529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [16, 307, 314, 4, 40, 36, 331], ⟨areaIndex (0,5,7), true, (52103/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [17, 308, 315, 5, 39, 35, 62], ⟨areaIndex (0,7,9), true, (64079/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [18, 309, 316, 6, 19, 275], ⟨areaIndex (3,1,7), false, (55181/100000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,1,7), false, (55181/100000)⟩, ⟨areaIndex (0,7,9), true, (64079/250000)⟩, ⟨areaIndex (0,5,7), true, (52103/200000)⟩, ⟨areaIndex (0,2,7), false, (546529/1000000)⟩, ⟨areaIndex (4,6,7), false, (177631/1000000)⟩, ⟨areaIndex (2,4,6), false, (161377/500000)⟩, ⟨areaIndex (0,4,6), true, (172243/1000000)⟩, ⟨areaIndex (2,3,7), true, (1397/6250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [19, 310, 317, 7, 28, 25, 301], ⟨areaIndex (5,1,7), true, (9461/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [20, 311, 318, 8, 73, 72, 300], ⟨areaIndex (5,7,9), true, (24261/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [21, 312, 319, 9, 29, 25, 70], ⟨areaIndex (1,7,9), true, (228479/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,1, false⟩, [280, 20, 317, 69, 280], ⟨areaIndex (2,1,6), false, (3021/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [281, 21, 318, 70, 92, 316, 30], ⟨areaIndex (3,4,6), true, (23861/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [282, 22, 319, 71, 53, 30, 76], ⟨areaIndex (3,5,6), true, (4209/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [283, 23, 320, 72, 13, 30, 308], ⟨areaIndex (3,6,7), true, (90333/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [284, 24, 321, 73, 62, 6, 5], ⟨areaIndex (5,6,7), true, (38227/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (5,6,7), true, (38227/250000)⟩, ⟨areaIndex (3,6,7), true, (90333/500000)⟩, ⟨areaIndex (3,5,6), true, (4209/15625)⟩, ⟨areaIndex (3,4,6), true, (23861/62500)⟩, ⟨areaIndex (2,1,6), false, (3021/10000)⟩, ⟨areaIndex (1,7,9), true, (228479/1000000)⟩, ⟨areaIndex (5,7,9), true, (24261/200000)⟩, ⟨areaIndex (5,1,7), true, (9461/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [284, 20, 313, 3, 346, 78], ⟨areaIndex (0,3,6), true, (32853/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [285, 21, 314, 4, 29, 40], ⟨areaIndex (2,1,6), true, (16183/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [20, 26, 3, 320, 80, 79, 338], ⟨areaIndex (0,1,7), true, (110027/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [11, 56, 4, 316, 82, 304, 9], ⟨areaIndex (5,6,9), true, (117903/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [48, 73, 25, 28, 18, 343], ⟨areaIndex (0,4,7), true, (193437/1000000)⟩⟩, ⟨.polynomial 39, [71, 19, 66], ⟨areaIndex (0,2,4), true, (528757/1000000)⟩⟩, ⟨.polynomial 43, [299, 1, 324], ⟨areaIndex (0,3,7), false, (552893/1000000)⟩⟩, ⟨.polynomial 85, [6, 341, 8], ⟨areaIndex (0,3,7), true, (202539/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,7), true, (202539/500000)⟩, ⟨areaIndex (0,3,7), false, (552893/1000000)⟩, ⟨areaIndex (0,2,4), true, (528757/1000000)⟩, ⟨areaIndex (0,4,7), true, (193437/1000000)⟩, ⟨areaIndex (5,6,9), true, (117903/1000000)⟩, ⟨areaIndex (0,1,7), true, (110027/1000000)⟩, ⟨areaIndex (2,1,6), true, (16183/100000)⟩, ⟨areaIndex (0,3,6), true, (32853/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 85, [1, 342, 9], ⟨areaIndex (0,3,6), false, (279227/1000000)⟩⟩, ⟨.polynomial 44, [299, 23, 342], ⟨areaIndex (4,6,8), false, (243873/500000)⟩⟩, ⟨.polynomial 0, [300, 5, 31], ⟨areaIndex (0,7,8), false, (231213/500000)⟩⟩, ⟨.polynomial 1, [26, 336, 329], ⟨areaIndex (2,3,4), true, (5119/12500)⟩⟩, ⟨.polynomial 45, [73, 10, 32], ⟨areaIndex (2,4,1), true, (59351/100000)⟩⟩, ⟨.polynomial 46, [72, 11, 39], ⟨areaIndex (2,5,1), true, (506111/1000000)⟩⟩, ⟨.polynomial 47, [12, 336, 39], ⟨areaIndex (2,1,9), true, (27207/62500)⟩⟩, ⟨.polynomial 104, [18, 328, 35], ⟨areaIndex (3,4,1), true, (701469/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,1), true, (701469/1000000)⟩, ⟨areaIndex (2,1,9), true, (27207/62500)⟩, ⟨areaIndex (2,5,1), true, (506111/1000000)⟩, ⟨areaIndex (2,4,1), true, (59351/100000)⟩, ⟨areaIndex (2,3,4), true, (5119/12500)⟩, ⟨areaIndex (0,7,8), false, (231213/500000)⟩, ⟨areaIndex (4,6,8), false, (243873/500000)⟩, ⟨areaIndex (0,3,6), false, (279227/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 105, [334, 17, 40], ⟨areaIndex (3,4,6), true, (193077/500000)⟩⟩, ⟨.polynomial 86, [19, 330, 43], ⟨areaIndex (3,5,1), true, (556531/1000000)⟩⟩, ⟨.polynomial 48, [331, 19, 71], ⟨areaIndex (3,1,7), true, (195739/500000)⟩⟩, ⟨.polynomial 49, [332, 92, 44], ⟨areaIndex (3,1,9), true, (245169/500000)⟩⟩, ⟨.polynomial 6, [15, 353, 359, 354, 9], ⟨areaIndex (0,4,6), true, (7139/40000)⟩⟩, ⟨.polynomial 8, [367, 334, 99, 4, 305], ⟨areaIndex (0,3,6), true, (5283/40000)⟩⟩, ⟨.polynomial 50, [10, 4, 50, 343, 306], ⟨areaIndex (2,3,5), true, (314869/1000000)⟩⟩, ⟨.polynomial 51, [11, 336, 51, 6, 307], ⟨areaIndex (2,3,6), true, (107463/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,6), true, (107463/500000)⟩, ⟨areaIndex (2,3,5), true, (314869/1000000)⟩, ⟨areaIndex (0,3,6), true, (5283/40000)⟩, ⟨areaIndex (0,4,6), true, (7139/40000)⟩, ⟨areaIndex (3,1,9), true, (245169/500000)⟩, ⟨areaIndex (3,1,7), true, (195739/500000)⟩, ⟨areaIndex (3,5,1), true, (556531/1000000)⟩, ⟨areaIndex (3,4,6), true, (193077/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [12, 4, 52, 58, 308], ⟨areaIndex (2,3,9), true, (176987/500000)⟩⟩, ⟨.polynomial 88, [19, 342, 364, 13, 318], ⟨areaIndex (2,4,8), true, (397199/1000000)⟩⟩, ⟨.polynomial 89, [20, 334, 368, 351, 43], ⟨areaIndex (2,4,5), true, (98923/500000)⟩⟩, ⟨.polynomial 54, [22, 344, 366, 345, 320], ⟨areaIndex (4,7,8), true, (9833/100000)⟩⟩, ⟨.polynomial 55, [7, 0, 367, 52, 18], ⟨areaIndex (0,4,7), true, (49009/250000)⟩⟩, ⟨.polynomial 10, [16, 347, 354, 13, 56], ⟨areaIndex (4,1,7), true, (98137/500000)⟩⟩, ⟨.polynomial 106, [3, 106, 17, 337, 68], ⟨areaIndex (4,5,1), true, (63973/500000)⟩⟩, ⟨.polynomial 56, [4, 332, 17, 338, 271], ⟨areaIndex (2,5,9), true, (213947/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,9), true, (213947/1000000)⟩, ⟨areaIndex (4,5,1), true, (63973/500000)⟩, ⟨areaIndex (4,1,7), true, (98137/500000)⟩, ⟨areaIndex (0,4,7), true, (49009/250000)⟩, ⟨areaIndex (4,7,8), true, (9833/100000)⟩, ⟨areaIndex (2,4,5), true, (98923/500000)⟩, ⟨areaIndex (2,4,8), true, (397199/1000000)⟩, ⟨areaIndex (2,3,9), true, (176987/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [353, 333, 14, 339, 272], ⟨areaIndex (3,5,9), true, (206677/1000000)⟩⟩, ⟨.polynomial 90, [383, 346, 369, 61, 37], ⟨areaIndex (0,3,1), true, (148447/1000000)⟩⟩, ⟨.polynomial 107, [384, 335, 369, 20, 319], ⟨areaIndex (0,5,1), true, (96801/1000000)⟩⟩, ⟨.polynomial 12, [1, 111, 370, 19, 316], ⟨areaIndex (0,4,1), true, (30959/250000)⟩⟩, ⟨.polynomial 13, [20, 337, 16, 5, 318], ⟨areaIndex (4,1,9), true, (73003/500000)⟩⟩, ⟨.polynomial 14, [87, 355, 29, 362, 54], ⟨areaIndex (2,3,7), true, (56801/250000)⟩⟩, ⟨.polynomial 108, [15, 17, 97, 384, 14, 380, 334], ⟨areaIndex (3,5,6), true, (141243/500000)⟩⟩, ⟨.polynomial 60, [15, 111, 361, 385, 14, 18, 335], ⟨areaIndex (3,6,9), true, (241207/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,6,9), true, (241207/1000000)⟩, ⟨areaIndex (3,5,6), true, (141243/500000)⟩, ⟨areaIndex (2,3,7), true, (56801/250000)⟩, ⟨areaIndex (4,1,9), true, (73003/500000)⟩, ⟨areaIndex (0,4,1), true, (30959/250000)⟩, ⟨areaIndex (0,5,1), true, (96801/1000000)⟩, ⟨areaIndex (0,3,1), true, (148447/1000000)⟩, ⟨areaIndex (3,5,9), true, (206677/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 17, [341, 386, 20, 382, 7, 4, 322], ⟨areaIndex (0,4,9), true, (192721/1000000)⟩⟩, ⟨.polynomial 109, [46, 19, 351, 377, 21, 375, 49], ⟨areaIndex (0,6,9), true, (152999/1000000)⟩⟩, ⟨.polynomial 62, [70, 376, 355, 92, 18, 39, 35], ⟨areaIndex (2,1,6), true, (43319/250000)⟩⟩, ⟨.polynomial 110, [29, 377, 0, 53, 102, 40, 54], ⟨areaIndex (5,1,6), true, (198941/1000000)⟩⟩, ⟨.polynomial 111, [28, 378, 357, 15, 27, 41, 37], ⟨areaIndex (4,1,6), true, (227811/1000000)⟩⟩, ⟨.polynomial 112, [18, 86, 352, 74, 13, 384, 334], ⟨areaIndex (2,4,9), true, (18333/62500)⟩⟩, ⟨.polynomial 113, [12, 107, 359, 40, 382, 34, 333], ⟨areaIndex (0,3,6), true, (2098/15625)⟩⟩, ⟨.polynomial 19, [0, 372, 381, 35, 39, 108, 343], ⟨areaIndex (3,6,7), true, (38727/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,6,7), true, (38727/200000)⟩, ⟨areaIndex (0,3,6), true, (2098/15625)⟩, ⟨areaIndex (2,4,9), true, (18333/62500)⟩, ⟨areaIndex (4,1,6), true, (227811/1000000)⟩, ⟨areaIndex (5,1,6), true, (198941/1000000)⟩, ⟨areaIndex (2,1,6), true, (43319/250000)⟩, ⟨areaIndex (0,6,9), true, (152999/1000000)⟩, ⟨areaIndex (0,4,9), true, (192721/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 93, [382, 22, 90, 109, 381, 373, 344], ⟨areaIndex (6,7,8), true, (164639/1000000)⟩⟩, ⟨.polynomial 114, [383, 3, 58, 110, 7, 374, 345], ⟨areaIndex (6,7,9), true, (8519/62500)⟩⟩, ⟨.polynomial 20, [34, 372, 13, 26, 84, 7, 331], ⟨areaIndex (2,4,6), true, (42129/200000)⟩⟩, ⟨.polynomial 94, [17, 373, 364, 100, 387, 26, 336], ⟨areaIndex (0,3,6), true, (142859/1000000)⟩⟩, ⟨.polynomial 65, [46, 365, 1, 18, 31, 80, 336], ⟨areaIndex (0,2,6), true, (21379/125000)⟩⟩, ⟨.polynomial 115, [77, 19, 387, 37, 24, 366, 61], ⟨areaIndex (0,4,6), true, (181523/1000000)⟩⟩, ⟨.polynomial 66, [54, 20, 388, 36, 64, 367, 62], ⟨areaIndex (0,5,6), true, (44709/250000)⟩⟩, ⟨.polynomial 95, [389, 35, 5, 21, 64, 368, 63], ⟨areaIndex (0,6,9), true, (81253/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,6,9), true, (81253/500000)⟩, ⟨areaIndex (0,5,6), true, (44709/250000)⟩, ⟨areaIndex (0,4,6), true, (181523/1000000)⟩, ⟨areaIndex (0,2,6), true, (21379/125000)⟩, ⟨areaIndex (0,3,6), true, (142859/1000000)⟩, ⟨areaIndex (2,4,6), true, (42129/200000)⟩, ⟨areaIndex (6,7,9), true, (8519/62500)⟩, ⟨areaIndex (6,7,8), true, (164639/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 67, [29, 37, 364, 84, 381, 38, 340], ⟨areaIndex (2,5,7), true, (188713/1000000)⟩⟩, ⟨.polynomial 68, [30, 37, 364, 85, 25, 41, 339], ⟨areaIndex (2,4,9), true, (323203/1000000)⟩⟩, ⟨.polynomial 69, [77, 86, 380, 42, 0, 371, 339], ⟨areaIndex (2,4,6), true, (223693/1000000)⟩⟩, ⟨.polynomial 69, [72, 340, 381, 43, 1, 372, 87], ⟨areaIndex (4,6,9), false, (163671/500000)⟩⟩, ⟨.polynomial 70, [56, 88, 382, 42, 28, 373, 341], ⟨areaIndex (2,5,6), true, (170353/1000000)⟩⟩, ⟨.polynomial 96, [4, 41, 67, 89, 29, 42, 343], ⟨areaIndex (2,7,9), true, (50999/200000)⟩⟩, ⟨.polynomial 71, [12, 90, 0, 375, 384, 43, 343], ⟨areaIndex (2,6,7), true, (164019/1000000)⟩⟩, ⟨.polynomial 116, [24, 388, 2, 381, 39, 371, 75], ⟨areaIndex (2,3,5), true, (349613/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,5), true, (349613/1000000)⟩, ⟨areaIndex (2,6,7), true, (164019/1000000)⟩, ⟨areaIndex (2,7,9), true, (50999/200000)⟩, ⟨areaIndex (2,5,6), true, (170353/1000000)⟩, ⟨areaIndex (4,6,9), false, (163671/500000)⟩, ⟨areaIndex (2,4,6), true, (223693/1000000)⟩, ⟨areaIndex (2,4,9), true, (323203/1000000)⟩, ⟨areaIndex (2,5,7), true, (188713/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 98, [365, 382, 44, 372, 31, 34, 346], ⟨areaIndex (4,7,9), true, (6761/62500)⟩⟩, ⟨.polynomial 72, [418, 87, 53, 10, 411, 4, 361], ⟨areaIndex (3,5,6), true, (294117/1000000)⟩⟩, ⟨.polynomial 117, [7, 401, 12, 51, 13, 29, 362], ⟨areaIndex (1,6,9), true, (180861/1000000)⟩⟩, ⟨.polynomial 26, [51, 401, 31, 19, 33, 91, 360], ⟨areaIndex (1,6,7), true, (31547/250000)⟩⟩, ⟨.polynomial 118, [15, 59, 44], ⟨areaIndex (0,2,3), true, (106731/1000000)⟩⟩, ⟨.polynomial 119, [16, 15, 10], ⟨areaIndex (0,2,4), true, (72031/125000)⟩⟩, ⟨.polynomial 75, [17, 404, 7], ⟨areaIndex (0,2,7), true, (428051/1000000)⟩⟩, ⟨.polynomial 76, [18, 15, 393], ⟨areaIndex (0,2,9), true, (213269/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,9), true, (213269/500000)⟩, ⟨areaIndex (0,2,7), true, (428051/1000000)⟩, ⟨areaIndex (0,2,4), true, (72031/125000)⟩, ⟨areaIndex (0,2,3), true, (106731/1000000)⟩, ⟨areaIndex (1,6,7), true, (31547/250000)⟩, ⟨areaIndex (1,6,9), true, (180861/1000000)⟩, ⟨areaIndex (3,5,6), true, (294117/1000000)⟩, ⟨areaIndex (4,7,9), true, (6761/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 120, [20, 18, 55], ⟨areaIndex (0,3,4), true, (88817/125000)⟩⟩, ⟨.polynomial 28, [366, 44, 391], ⟨areaIndex (0,3,7), false, (275147/500000)⟩⟩, ⟨.polynomial 29, [22, 408, 26], ⟨areaIndex (0,3,7), true, (214747/500000)⟩⟩, ⟨.polynomial 78, [23, 19, 35], ⟨areaIndex (0,3,9), true, (136643/250000)⟩⟩, ⟨.polynomial 80, [22, 366, 409], ⟨areaIndex (4,6,8), false, (239233/500000)⟩⟩, ⟨.polynomial 31, [411, 410, 28], ⟨areaIndex (0,7,8), true, (350639/1000000)⟩⟩, ⟨.polynomial 32, [40, 403, 396], ⟨areaIndex (2,3,4), true, (103301/250000)⟩⟩, ⟨.polynomial 81, [102, 83, 392], ⟨areaIndex (2,3,1), false, (584519/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,3,1), false, (584519/1000000)⟩, ⟨areaIndex (2,3,4), true, (103301/250000)⟩, ⟨areaIndex (0,7,8), true, (350639/1000000)⟩, ⟨areaIndex (4,6,8), false, (239233/500000)⟩, ⟨areaIndex (0,3,9), true, (136643/250000)⟩, ⟨areaIndex (0,3,7), true, (214747/500000)⟩, ⟨areaIndex (0,3,7), false, (275147/500000)⟩, ⟨areaIndex (0,3,4), true, (88817/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 82, [21, 37, 35], ⟨areaIndex (2,4,1), true, (31239/50000)⟩⟩, ⟨.polynomial 100, [94, 403, 21], ⟨areaIndex (2,4,9), false, (69637/125000)⟩⟩, ⟨.polynomial 33, [21, 39, 38], ⟨areaIndex (2,5,1), true, (54257/100000)⟩⟩, ⟨.polynomial 101, [40, 405, 16], ⟨areaIndex (2,1,9), true, (447137/1000000)⟩⟩, ⟨.polynomial 121, [67, 397, 39], ⟨areaIndex (3,4,1), true, (141393/200000)⟩⟩, ⟨.polynomial 102, [403, 395, 20], ⟨areaIndex (3,4,9), true, (9193/31250)⟩⟩, ⟨.polynomial 84, [20, 399, 42], ⟨areaIndex (3,5,1), true, (293029/500000)⟩⟩, ⟨.polynomial 34, [400, 39, 19], ⟨areaIndex (3,1,7), true, (412823/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,1,7), true, (412823/1000000)⟩, ⟨areaIndex (3,5,1), true, (293029/500000)⟩, ⟨areaIndex (3,4,9), true, (9193/31250)⟩, ⟨areaIndex (3,4,1), true, (141393/200000)⟩, ⟨areaIndex (2,1,9), true, (447137/1000000)⟩, ⟨areaIndex (2,5,1), true, (54257/100000)⟩, ⟨areaIndex (2,4,9), false, (69637/125000)⟩, ⟨areaIndex (2,4,1), true, (31239/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 35, [401, 48, 21], ⟨areaIndex (3,1,9), true, (128767/250000)⟩⟩, ⟨.polynomial 37, [10], ⟨areaIndex (2,3,1), true, (103301/250000)⟩⟩, ⟨.polynomial 37, [10], ⟨areaIndex (2,3,4), false, (584519/1000000)⟩⟩, ⟨.polynomial 38, [60], ⟨areaIndex (3,4,1), false, (436027/500000)⟩⟩, ⟨.polynomial 38, [7], ⟨areaIndex (4,5,1), false, (58607/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [389, 34, 39, 40, 58, 10, 62], ⟨areaIndex (5,1,6), true, (6931/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [389, 33, 39, 41, 65, 419, 402], ⟨areaIndex (4,6,7), true, (59219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [388, 413, 66, 20, 434, 412], ⟨areaIndex (4,7,8), true, (49309/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (4,7,8), true, (49309/500000)⟩, ⟨areaIndex (4,6,7), true, (59219/500000)⟩, ⟨areaIndex (5,1,6), true, (6931/31250)⟩, ⟨areaIndex (4,5,1), false, (58607/200000)⟩, ⟨areaIndex (3,4,1), false, (436027/500000)⟩, ⟨areaIndex (2,3,4), false, (584519/1000000)⟩, ⟨areaIndex (2,3,1), true, (103301/250000)⟩, ⟨areaIndex (3,1,9), true, (128767/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 2,4, true⟩, [22, 48, 430, 44, 392, 17, 421], ⟨areaIndex (2,4,6), false, (4692/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [23, 49, 431, 45, 61, 12, 67], ⟨areaIndex (4,1,6), true, (24119/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [24, 50, 432, 46, 433, 9, 103], ⟨areaIndex (1,6,9), true, (399/2000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [389, 3, 21, 70, 389], ⟨areaIndex (0,4,7), false, (75933/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [390, 4, 22, 71, 31, 21, 428], ⟨areaIndex (2,3,7), true, (48781/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [10, 419, 426, 0, 398, 397], ⟨areaIndex (0,2,7), false, (539393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [11, 420, 427, 1, 30, 26, 61], ⟨areaIndex (0,7,9), true, (143111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [12, 421, 428, 2, 13, 11], ⟨areaIndex (3,1,7), false, (105763/200000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,1,7), false, (105763/200000)⟩, ⟨areaIndex (0,7,9), true, (143111/500000)⟩, ⟨areaIndex (0,2,7), false, (539393/1000000)⟩, ⟨areaIndex (2,3,7), true, (48781/200000)⟩, ⟨areaIndex (0,4,7), false, (75933/250000)⟩, ⟨areaIndex (1,6,9), true, (399/2000)⟩, ⟨areaIndex (4,1,6), true, (24119/100000)⟩, ⟨areaIndex (2,4,6), false, (4692/15625)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [13, 422, 429, 3, 20, 15, 67], ⟨areaIndex (1,7,9), true, (252637/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,9, false⟩, [390, 6, 427, 62, 399, 440], ⟨areaIndex (0,6,9), false, (7357/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,1, false⟩, [391, 7, 428, 63, 391], ⟨areaIndex (2,1,6), false, (141541/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [392, 8, 429, 64, 28, 22, 21], ⟨areaIndex (3,4,6), true, (25133/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [393, 9, 430, 65, 44, 21, 75], ⟨areaIndex (3,5,6), true, (158759/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [394, 10, 431, 66, 8, 21, 419], ⟨areaIndex (3,6,7), true, (9849/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [18, 12, 423, 2, 37, 76], ⟨areaIndex (0,3,6), true, (144227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [19, 13, 424, 3, 32, 21], ⟨areaIndex (2,3,6), true, (46921/200000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,3,6), true, (46921/200000)⟩, ⟨areaIndex (0,3,6), true, (144227/1000000)⟩, ⟨areaIndex (3,6,7), true, (9849/50000)⟩, ⟨areaIndex (3,5,6), true, (158759/500000)⟩, ⟨areaIndex (3,4,6), true, (25133/62500)⟩, ⟨areaIndex (2,1,6), false, (141541/500000)⟩, ⟨areaIndex (0,6,9), false, (7357/25000)⟩, ⟨areaIndex (1,7,9), true, (252637/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [20, 14, 425, 4, 22, 31], ⟨areaIndex (2,1,6), true, (11307/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [36, 64, 17, 18, 59, 452], ⟨areaIndex (0,4,7), true, (52301/250000)⟩⟩, ⟨.polynomial 43, [39, 0, 432], ⟨areaIndex (0,3,4), true, (365849/500000)⟩⟩, ⟨.polynomial 43, [408, 1, 433], ⟨areaIndex (0,3,7), false, (268563/500000)⟩⟩, ⟨.polynomial 85, [5, 450, 6], ⟨areaIndex (0,3,7), true, (434207/1000000)⟩⟩, ⟨.polynomial 0, [407, 3, 21], ⟨areaIndex (0,7,8), false, (445167/1000000)⟩⟩, ⟨.polynomial 1, [17, 443, 436], ⟨areaIndex (2,3,4), true, (85981/200000)⟩⟩, ⟨.polynomial 45, [60, 6, 21], ⟨areaIndex (2,4,1), true, (129159/200000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,4,1), true, (129159/200000)⟩, ⟨areaIndex (2,3,4), true, (85981/200000)⟩, ⟨areaIndex (0,7,8), false, (445167/1000000)⟩, ⟨areaIndex (0,3,7), true, (434207/1000000)⟩, ⟨areaIndex (0,3,7), false, (268563/500000)⟩, ⟨areaIndex (0,3,4), true, (365849/500000)⟩, ⟨areaIndex (0,4,7), true, (52301/250000)⟩, ⟨areaIndex (2,1,6), true, (11307/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 46, [59, 7, 26], ⟨areaIndex (2,5,1), true, (573057/1000000)⟩⟩, ⟨.polynomial 47, [8, 443, 22], ⟨areaIndex (2,1,9), true, (118353/250000)⟩⟩, ⟨.polynomial 104, [14, 435, 24], ⟨areaIndex (3,4,1), true, (368159/500000)⟩⟩, ⟨.polynomial 105, [441, 13, 28], ⟨areaIndex (3,4,6), true, (204209/500000)⟩⟩, ⟨.polynomial 86, [15, 437, 30], ⟨areaIndex (3,5,1), true, (63231/100000)⟩⟩, ⟨.polynomial 48, [438, 15, 57], ⟨areaIndex (3,1,7), true, (52021/125000)⟩⟩, ⟨.polynomial 49, [439, 86, 27], ⟨areaIndex (3,1,9), true, (533707/1000000)⟩⟩, ⟨.polynomial 6, [13, 460, 466, 461, 9], ⟨areaIndex (0,4,6), true, (11793/62500)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,4,6), true, (11793/62500)⟩, ⟨areaIndex (3,1,9), true, (533707/1000000)⟩, ⟨areaIndex (3,1,7), true, (52021/125000)⟩, ⟨areaIndex (3,5,1), true, (63231/100000)⟩, ⟨areaIndex (3,4,6), true, (204209/500000)⟩, ⟨areaIndex (3,4,1), true, (368159/500000)⟩, ⟨areaIndex (2,1,9), true, (118353/250000)⟩, ⟨areaIndex (2,5,1), true, (573057/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 122, [464, 25, 463, 462, 22], ⟨areaIndex (0,1,7), true, (119843/1000000)⟩⟩, ⟨.polynomial 123, [10, 68, 17, 102, 32], ⟨areaIndex (2,3,5), true, (79691/200000)⟩⟩, ⟨.polynomial 51, [11, 443, 40, 6, 38], ⟨areaIndex (2,3,6), true, (239367/1000000)⟩⟩, ⟨.polynomial 89, [61, 439, 473, 456, 31], ⟨areaIndex (2,4,5), true, (225637/1000000)⟩⟩, ⟨.polynomial 124, [62, 439, 91, 0, 50], ⟨areaIndex (0,4,5), true, (174253/1000000)⟩⟩, ⟨.polynomial 54, [19, 450, 472, 451, 426], ⟨areaIndex (4,7,8), true, (100077/1000000)⟩⟩, ⟨.polynomial 55, [6, 0, 473, 39, 57], ⟨areaIndex (0,4,7), true, (211257/1000000)⟩⟩, ⟨.polynomial 106, [3, 98, 15, 442, 53], ⟨areaIndex (4,5,1), true, (166943/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,5,1), true, (166943/1000000)⟩, ⟨areaIndex (0,4,7), true, (211257/1000000)⟩, ⟨areaIndex (4,7,8), true, (100077/1000000)⟩, ⟨areaIndex (0,4,5), true, (174253/1000000)⟩, ⟨areaIndex (2,4,5), true, (225637/1000000)⟩, ⟨areaIndex (2,3,6), true, (239367/1000000)⟩, ⟨areaIndex (2,3,5), true, (79691/200000)⟩, ⟨areaIndex (0,1,7), true, (119843/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 125, [457, 99, 13, 443, 43], ⟨areaIndex (3,4,9), true, (295221/1000000)⟩⟩, ⟨.polynomial 56, [5, 438, 16, 444, 44], ⟨areaIndex (2,5,9), true, (6337/25000)⟩⟩, ⟨.polynomial 57, [459, 439, 13, 445, 45], ⟨areaIndex (3,5,9), true, (239871/1000000)⟩⟩, ⟨.polynomial 90, [489, 452, 475, 49, 32], ⟨areaIndex (0,3,1), true, (166301/1000000)⟩⟩, ⟨.polynomial 13, [17, 441, 13, 4, 422], ⟨areaIndex (4,1,9), true, (8989/50000)⟩⟩, ⟨.polynomial 14, [70, 459, 24, 466, 41], ⟨areaIndex (2,3,7), true, (52803/200000)⟩⟩, ⟨.polynomial 108, [12, 14, 81, 27, 11, 9, 438], ⟨areaIndex (3,5,6), true, (350059/1000000)⟩⟩, ⟨.polynomial 62, [53, 477, 456, 72, 12, 14, 27], ⟨areaIndex (2,1,6), true, (39813/200000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,1,6), true, (39813/200000)⟩, ⟨areaIndex (3,5,6), true, (350059/1000000)⟩, ⟨areaIndex (2,3,7), true, (52803/200000)⟩, ⟨areaIndex (4,1,9), true, (8989/50000)⟩, ⟨areaIndex (0,3,1), true, (166301/1000000)⟩, ⟨areaIndex (3,5,9), true, (239871/1000000)⟩, ⟨areaIndex (2,5,9), true, (6337/25000)⟩, ⟨areaIndex (3,4,9), true, (295221/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 126, [0, 41, 466, 15, 22, 478, 42], ⟨areaIndex (1,6,9), true, (207917/1000000)⟩⟩, ⟨.polynomial 111, [22, 479, 458, 10, 21, 16, 29], ⟨areaIndex (4,1,6), true, (31899/125000)⟩⟩, ⟨.polynomial 127, [428, 49, 467, 2, 10, 15, 23], ⟨areaIndex (2,5,6), false, (53959/200000)⟩⟩, ⟨.polynomial 20, [24, 469, 6, 16, 10, 3, 50], ⟨areaIndex (3,1,9), true, (141763/250000)⟩⟩, ⟨.polynomial 20, [25, 470, 7, 17, 11, 4, 429], ⟨areaIndex (2,4,6), true, (246781/1000000)⟩⟩, ⟨.polynomial 128, [23, 471, 44, 18, 459, 5, 430], ⟨areaIndex (2,6,7), true, (42641/250000)⟩⟩, ⟨.polynomial 129, [14, 472, 451, 1, 457, 6, 3], ⟨areaIndex (4,1,9), true, (6601/31250)⟩⟩, ⟨.polynomial 130, [5, 12, 6, 472, 0, 8, 433], ⟨areaIndex (4,6,9), true, (183499/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,6,9), true, (183499/1000000)⟩, ⟨areaIndex (4,1,9), true, (6601/31250)⟩, ⟨areaIndex (2,6,7), true, (42641/250000)⟩, ⟨areaIndex (2,4,6), true, (246781/1000000)⟩, ⟨areaIndex (3,1,9), true, (141763/250000)⟩, ⟨areaIndex (2,5,6), false, (53959/200000)⟩, ⟨areaIndex (4,1,6), true, (31899/125000)⟩, ⟨areaIndex (1,6,9), true, (207917/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 131, [2, 12, 486, 62, 81, 465, 48], ⟨areaIndex (0,2,6), true, (40317/200000)⟩⟩, ⟨.polynomial 115, [58, 13, 487, 30, 18, 466, 49], ⟨areaIndex (0,4,6), true, (203891/1000000)⟩⟩, ⟨.polynomial 68, [22, 6, 461, 64, 16, 31, 436], ⟨areaIndex (2,4,9), true, (402761/1000000)⟩⟩, ⟨.polynomial 69, [3, 65, 477, 32, 0, 468, 436], ⟨areaIndex (2,4,6), true, (52683/200000)⟩⟩, ⟨.polynomial 32, [14, 481, 474], ⟨areaIndex (2,3,4), true, (90003/200000)⟩⟩, ⟨.polynomial 37, [0], ⟨areaIndex (2,3,1), true, (90003/200000)⟩⟩, ⟨.polynomial 38, [22], ⟨areaIndex (3,4,1), false, (833057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [455, 3, 5, 6, 19, 1, 0], ⟨areaIndex (3,1,6), false, (72401/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,1,6), false, (72401/1000000)⟩, ⟨areaIndex (3,4,1), false, (833057/1000000)⟩, ⟨areaIndex (2,3,1), true, (90003/200000)⟩, ⟨areaIndex (2,3,4), true, (90003/200000)⟩, ⟨areaIndex (2,4,6), true, (52683/200000)⟩, ⟨areaIndex (2,4,9), true, (402761/1000000)⟩, ⟨areaIndex (0,4,6), true, (203891/1000000)⟩, ⟨areaIndex (0,2,6), true, (40317/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hAPR hBEP hBFP hBPS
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
  exact false_of_endpoints (index := areaIndex (3,1,6))
    (l := 473) (u := 0) (low := (93/1000)) (high := (72401/1000000))
    hstate54 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmppm
