module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/RE route rppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rppp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (1,8,7) true, Bracket.fact (8,0,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (1,7,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩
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
  have hf5 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb6 := (Bracket.fact (3,6,5) false) :: tb5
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
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,5) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb10 := (Bracket.fact (5,6,0) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 7) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,4,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (5,7,0) false
    exact h
  let tb11 := (Bracket.fact (5,7,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,0) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb14 := (Bracket.fact (6,9,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb15 := (Bracket.fact (6,9,4) false) :: tb14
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
  have hf18 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb19 := (Bracket.fact (8,0,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (1,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,9⟩) ht20
      (by decide : Plucker.infer ⟨2,0,4,7,9⟩ tb20 = some (Bracket.fact (2,7,9) true))
  let tb21 := (Bracket.fact (2,7,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,8), false, (5983173/13805000)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,4,6,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (1,7,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 3 4 2 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (2,0,1,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,2,3,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 4 7 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.supportPent (3,6,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 4 1 0 2 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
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
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,8,6,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,6,3) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,6,1,0,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 60, 34], ⟨areaIndex (0,4,7), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [69, 58, 67, 64, 18], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [65, 52, 63, 58, 14], ⟨areaIndex (0,4,6), true, (157213/1000000)⟩⟩, ⟨.polynomial 3, [66, 34, 1, 38, 7], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 4, [71, 38, 67, 48, 14], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩, ⟨.polynomial 5, [50, 39, 49, 41, 15], ⟨areaIndex (4,1,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 6, [4, 31, 58, 42, 7], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩, ⟨.polynomial 7, [71, 41, 67, 51, 6], ⟨areaIndex (2,3,7), true, (111043/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,7), true, (111043/1000000)⟩, ⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (4,1,7), true, (157597/1000000)⟩, ⟨areaIndex (0,4,7), true, (68553/500000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (0,4,6), true, (157213/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (0,4,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 4, 36, 76, 50, 71, 21], ⟨areaIndex (2,4,6), true, (103191/1000000)⟩⟩, ⟨.polynomial 9, [0, 68, 32, 77, 52, 5, 23], ⟨areaIndex (2,6,8), true, (25229/250000)⟩⟩, ⟨.polynomial 10, [6, 54, 61, 59, 70, 1, 27], ⟨areaIndex (3,6,7), true, (18761/200000)⟩⟩, ⟨.polynomial 11, [7, 54, 61, 60, 70, 2, 28], ⟨areaIndex (3,6,8), true, (30689/250000)⟩⟩, ⟨.polynomial 12, [75, 54, 49, 77, 70, 60, 25], ⟨areaIndex (2,4,6), true, (25947/250000)⟩⟩, ⟨.polynomial 13, [71, 44, 41, 11, 10, 45, 17], ⟨areaIndex (0,5,6), true, (26107/250000)⟩⟩, ⟨.polynomial 14, [37, 12, 64, 50, 70, 45, 16], ⟨areaIndex (0,4,6), true, (174033/1000000)⟩⟩, ⟨.polynomial 15, [51, 66, 8, 4, 13, 39, 29], ⟨areaIndex (1,6,7), true, (50351/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,7), true, (50351/500000)⟩, ⟨areaIndex (0,4,6), true, (174033/1000000)⟩, ⟨areaIndex (0,5,6), true, (26107/250000)⟩, ⟨areaIndex (2,4,6), true, (25947/250000)⟩, ⟨areaIndex (3,6,8), true, (30689/250000)⟩, ⟨areaIndex (3,6,7), true, (18761/200000)⟩, ⟨areaIndex (2,6,8), true, (25229/250000)⟩, ⟨areaIndex (2,4,6), true, (103191/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 66, 74, 4, 78, 39, 30], ⟨areaIndex (5,6,8), true, (178263/1000000)⟩⟩, ⟨.polynomial 17, [53, 67, 10, 5, 15, 40, 31], ⟨areaIndex (1,6,8), true, (15991/125000)⟩⟩, ⟨.polynomial 18, [81, 38, 11, 48, 16, 40, 22], ⟨areaIndex (0,7,8), true, (96333/1000000)⟩⟩, ⟨.polynomial 19, [84, 4, 6], ⟨areaIndex (0,2,4), true, (370821/1000000)⟩⟩, ⟨.polynomial 20, [85, 6, 62], ⟨areaIndex (0,2,5), true, (72607/250000)⟩⟩, ⟨.polynomial 21, [17, 71, 9], ⟨areaIndex (0,3,8), true, (323157/1000000)⟩⟩, ⟨.polynomial 22, [14, 66, 56], ⟨areaIndex (2,3,4), true, (297043/1000000)⟩⟩, ⟨.polynomial 23, [57, 12, 47], ⟨areaIndex (3,4,6), true, (55961/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,6), true, (55961/200000)⟩, ⟨areaIndex (2,3,4), true, (297043/1000000)⟩, ⟨areaIndex (0,3,8), true, (323157/1000000)⟩, ⟨areaIndex (0,2,5), true, (72607/250000)⟩, ⟨areaIndex (0,2,4), true, (370821/1000000)⟩, ⟨areaIndex (0,7,8), true, (96333/1000000)⟩, ⟨areaIndex (1,6,8), true, (15991/125000)⟩, ⟨areaIndex (5,6,8), true, (178263/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [55, 13, 8], ⟨areaIndex (3,1,7), true, (287507/1000000)⟩⟩, ⟨.polynomial 25, [19, 47, 45], ⟨areaIndex (4,1,8), true, (343597/1000000)⟩⟩, ⟨.polynomial 26, [3], ⟨areaIndex (2,3,1), true, (297043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [44, 14, 12, 92, 5, 74, 60], ⟨areaIndex (3,6,8), true, (127619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [43, 18, 78, 93, 46, 37], ⟨areaIndex (2,3,6), false, (363379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [44, 19, 79, 94, 87, 75, 55], ⟨areaIndex (4,5,6), true, (57899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [44, 6, 15, 26, 92, 88], ⟨areaIndex (0,5,6), true, (108561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [45, 7, 16, 27, 86, 63, 60], ⟨areaIndex (5,1,6), true, (82811/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (5,1,6), true, (82811/500000)⟩, ⟨areaIndex (0,5,6), true, (108561/1000000)⟩, ⟨areaIndex (4,5,6), true, (57899/500000)⟩, ⟨areaIndex (2,3,6), false, (363379/1000000)⟩, ⟨areaIndex (3,6,8), true, (127619/1000000)⟩, ⟨areaIndex (2,3,1), true, (297043/1000000)⟩, ⟨areaIndex (4,1,8), true, (343597/1000000)⟩, ⟨areaIndex (3,1,7), true, (287507/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [44, 4, 82, 28, 46, 65], ⟨areaIndex (3,4,6), false, (264873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [45, 5, 83, 29, 26, 69, 7], ⟨areaIndex (4,1,6), true, (246537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 6, 84, 30, 87, 9, 54], ⟨areaIndex (1,6,7), true, (124427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [46, 57, 16, 30, 103, 12, 82], ⟨areaIndex (2,3,7), true, (1861/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [46, 70, 80, 0, 15, 98, 94], ⟨areaIndex (0,5,7), true, (216119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [47, 71, 81, 1, 10, 41], ⟨areaIndex (3,1,7), false, (293811/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [45, 60, 76, 82, 80, 8, 21], ⟨areaIndex (5,6,7), true, (108227/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [45, 7, 80, 81, 83, 66, 33], ⟨areaIndex (4,6,7), true, (100157/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,7), true, (100157/1000000)⟩, ⟨areaIndex (5,6,7), true, (108227/1000000)⟩, ⟨areaIndex (3,1,7), false, (293811/500000)⟩, ⟨areaIndex (0,5,7), true, (216119/1000000)⟩, ⟨areaIndex (2,3,7), true, (1861/15625)⟩, ⟨areaIndex (1,6,7), true, (124427/1000000)⟩, ⟨areaIndex (4,1,6), true, (246537/1000000)⟩, ⟨areaIndex (3,4,6), false, (264873/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 6, 71, 16, 108, 20, 106], ⟨areaIndex (0,2,6), true, (61239/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 7, 72, 17, 104, 39], ⟨areaIndex (0,3,6), true, (53749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [46, 8, 73, 18, 15, 87], ⟨areaIndex (2,1,6), true, (128583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [10, 3, 32, 77, 106, 28], ⟨areaIndex (0,4,7), true, (40441/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [11, 4, 33, 78, 42, 37, 98], ⟨areaIndex (0,1,7), true, (49049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [12, 5, 34, 79, 81, 11], ⟨areaIndex (4,1,7), true, (43623/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [46, 66, 68, 0, 31, 100, 96], ⟨areaIndex (0,6,7), true, (3219/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [47, 67, 69, 1, 24, 20, 94], ⟨areaIndex (2,3,7), true, (143401/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,7), true, (143401/1000000)⟩, ⟨areaIndex (0,6,7), true, (3219/31250)⟩, ⟨areaIndex (4,1,7), true, (43623/250000)⟩, ⟨areaIndex (0,1,7), true, (49049/500000)⟩, ⟨areaIndex (0,4,7), true, (40441/250000)⟩, ⟨areaIndex (2,1,6), true, (128583/1000000)⟩, ⟨areaIndex (0,3,6), true, (53749/500000)⟩, ⟨areaIndex (0,2,6), true, (61239/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [7, 17, 90], ⟨areaIndex (0,2,5), true, (324039/1000000)⟩⟩, ⟨.polynomial 28, [7, 2, 38], ⟨areaIndex (0,3,7), true, (304311/1000000)⟩⟩, ⟨.polynomial 29, [8, 100, 22], ⟨areaIndex (0,3,8), true, (328117/1000000)⟩⟩, ⟨.polynomial 30, [7, 32, 73], ⟨areaIndex (0,4,8), true, (351097/1000000)⟩⟩, ⟨.polynomial 31, [4, 96, 86], ⟨areaIndex (2,3,4), true, (329401/1000000)⟩⟩, ⟨.polynomial 32, [40, 10, 19], ⟨areaIndex (2,4,1), true, (119727/250000)⟩⟩, ⟨.polynomial 33, [88, 43, 14], ⟨areaIndex (3,4,6), true, (143481/500000)⟩⟩, ⟨.polynomial 34, [86, 44, 20], ⟨areaIndex (3,1,7), true, (4863/15625)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,1,7), true, (4863/15625)⟩, ⟨areaIndex (3,4,6), true, (143481/500000)⟩, ⟨areaIndex (2,4,1), true, (119727/250000)⟩, ⟨areaIndex (2,3,4), true, (329401/1000000)⟩, ⟨areaIndex (0,4,8), true, (351097/1000000)⟩, ⟨areaIndex (0,3,8), true, (328117/1000000)⟩, ⟨areaIndex (0,3,7), true, (304311/1000000)⟩, ⟨areaIndex (0,2,5), true, (324039/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [87, 28, 38], ⟨areaIndex (3,1,8), true, (348547/1000000)⟩⟩, ⟨.polynomial 36, [11, 79, 77], ⟨areaIndex (4,1,8), true, (90123/250000)⟩⟩, ⟨.polynomial 37, [18, 80, 77], ⟨areaIndex (4,6,8), true, (286157/1000000)⟩⟩, ⟨.polynomial 1, [127, 52, 125, 122, 76], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [123, 110, 18, 8, 72], ⟨areaIndex (0,4,6), true, (35541/200000)⟩⟩, ⟨.polynomial 3, [124, 92, 1, 6, 65], ⟨areaIndex (0,3,6), true, (109019/1000000)⟩⟩, ⟨.polynomial 38, [9, 94, 35, 99, 66], ⟨areaIndex (2,3,5), true, (201359/1000000)⟩⟩, ⟨.polynomial 39, [10, 94, 36, 8, 67], ⟨areaIndex (2,3,6), true, (66101/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,6), true, (66101/500000)⟩, ⟨areaIndex (2,3,5), true, (201359/1000000)⟩, ⟨areaIndex (0,3,6), true, (109019/1000000)⟩, ⟨areaIndex (0,4,6), true, (35541/200000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,6,8), true, (286157/1000000)⟩, ⟨areaIndex (4,1,8), true, (90123/250000)⟩, ⟨areaIndex (3,1,8), true, (348547/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [11, 8, 37, 98, 68], ⟨areaIndex (2,3,7), true, (148483/1000000)⟩⟩, ⟨.polynomial 41, [128, 25, 4, 99, 32], ⟨areaIndex (0,4,7), true, (162409/1000000)⟩⟩, ⟨.polynomial 42, [132, 102, 59, 39, 74], ⟨areaIndex (0,3,1), true, (110181/1000000)⟩⟩, ⟨.polynomial 6, [0, 92, 119, 103, 68], ⟨areaIndex (0,4,1), true, (108389/1000000)⟩⟩, ⟨.polynomial 43, [41, 34, 14, 99, 72], ⟨areaIndex (2,1,6), true, (26873/200000)⟩⟩, ⟨.polynomial 44, [42, 94, 109, 105, 77], ⟨areaIndex (3,1,9), true, (52577/500000)⟩⟩, ⟨.polynomial 8, [116, 8, 40, 138, 112, 133, 83], ⟨areaIndex (2,4,6), true, (105907/1000000)⟩⟩, ⟨.polynomial 45, [8, 10, 113, 134, 7, 129, 88], ⟨areaIndex (3,5,6), true, (176181/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,6), true, (176181/1000000)⟩, ⟨areaIndex (2,4,6), true, (105907/1000000)⟩, ⟨areaIndex (3,1,9), true, (52577/500000)⟩, ⟨areaIndex (2,1,6), true, (26873/200000)⟩, ⟨areaIndex (0,4,1), true, (108389/1000000)⟩, ⟨areaIndex (0,3,1), true, (110181/1000000)⟩, ⟨areaIndex (0,4,7), true, (162409/1000000)⟩, ⟨areaIndex (2,3,7), true, (148483/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [10, 116, 25, 19, 22, 1, 89], ⟨areaIndex (3,6,7), true, (110577/1000000)⟩⟩, ⟨.polynomial 11, [11, 116, 123, 20, 22, 2, 90], ⟨areaIndex (3,6,8), true, (138841/1000000)⟩⟩, ⟨.polynomial 14, [15, 7, 124, 110, 22, 105, 76], ⟨areaIndex (0,4,6), true, (37311/200000)⟩⟩, ⟨.polynomial 46, [36, 8, 28, 107, 38, 106, 37], ⟨areaIndex (0,5,6), true, (25779/200000)⟩⟩, ⟨.polynomial 47, [122, 107, 46, 49, 118, 112, 79], ⟨areaIndex (2,4,6), true, (16241/125000)⟩⟩, ⟨.polynomial 48, [0, 20, 18, 50, 120, 108, 81], ⟨areaIndex (2,6,8), true, (22281/125000)⟩⟩, ⟨.polynomial 49, [124, 128, 136, 0, 29, 19, 95], ⟨areaIndex (5,6,8), true, (197547/1000000)⟩⟩, ⟨.polynomial 17, [115, 129, 11, 5, 12, 20, 93], ⟨areaIndex (1,6,8), true, (132391/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,6,8), true, (132391/1000000)⟩, ⟨areaIndex (5,6,8), true, (197547/1000000)⟩, ⟨areaIndex (2,6,8), true, (22281/125000)⟩, ⟨areaIndex (2,4,6), true, (16241/125000)⟩, ⟨areaIndex (0,5,6), true, (25779/200000)⟩, ⟨areaIndex (0,4,6), true, (37311/200000)⟩, ⟨areaIndex (3,6,8), true, (138841/1000000)⟩, ⟨areaIndex (3,6,7), true, (110577/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [143, 100, 12, 110, 13, 102, 84], ⟨areaIndex (0,7,8), true, (96827/1000000)⟩⟩, ⟨.polynomial 50, [28, 101, 27, 111, 54, 103, 85], ⟨areaIndex (2,7,8), true, (58641/500000)⟩⟩, ⟨.polynomial 20, [41, 6, 124], ⟨areaIndex (0,2,5), true, (344373/1000000)⟩⟩, ⟨.polynomial 51, [42, 133, 5], ⟨areaIndex (0,2,8), true, (196863/500000)⟩⟩, ⟨.polynomial 21, [22, 134, 10], ⟨areaIndex (0,3,8), true, (17043/50000)⟩⟩, ⟨.polynomial 22, [20, 129, 119], ⟨areaIndex (2,3,4), true, (334483/1000000)⟩⟩, ⟨.polynomial 52, [9, 17, 52], ⟨areaIndex (2,4,1), true, (51083/100000)⟩⟩, ⟨.polynomial 53, [131, 5, 109], ⟨areaIndex (2,4,8), true, (151641/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,8), true, (151641/500000)⟩, ⟨areaIndex (2,4,1), true, (51083/100000)⟩, ⟨areaIndex (2,3,4), true, (334483/1000000)⟩, ⟨areaIndex (0,3,8), true, (17043/50000)⟩, ⟨areaIndex (0,2,8), true, (196863/500000)⟩, ⟨areaIndex (0,2,5), true, (344373/1000000)⟩, ⟨areaIndex (2,7,8), true, (58641/500000)⟩, ⟨areaIndex (0,7,8), true, (96827/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [130, 19, 56], ⟨areaIndex (2,5,1), true, (392987/1000000)⟩⟩, ⟨.polynomial 55, [20, 128, 54], ⟨areaIndex (2,1,7), true, (21987/62500)⟩⟩, ⟨.polynomial 23, [124, 17, 50], ⟨areaIndex (3,4,6), true, (151867/500000)⟩⟩, ⟨.polynomial 24, [122, 18, 56], ⟨areaIndex (3,1,7), true, (82001/250000)⟩⟩, ⟨.polynomial 26, [6], ⟨areaIndex (2,3,1), true, (334483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [110, 16, 18, 52, 8, 140, 126], ⟨areaIndex (3,6,8), true, (17459/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [111, 17, 19, 53, 149, 5, 123], ⟨areaIndex (5,1,6), true, (89761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [111, 137, 19, 54, 29, 139, 122], ⟨areaIndex (4,6,7), true, (20471/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,7), true, (20471/200000)⟩, ⟨areaIndex (5,1,6), true, (89761/500000)⟩, ⟨areaIndex (3,6,8), true, (17459/125000)⟩, ⟨areaIndex (2,3,1), true, (334483/1000000)⟩, ⟨areaIndex (3,1,7), true, (82001/250000)⟩, ⟨areaIndex (3,4,6), true, (151867/500000)⟩, ⟨areaIndex (2,1,7), true, (21987/62500)⟩, ⟨areaIndex (2,5,1), true, (392987/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [111, 18, 146, 55, 164, 108], ⟨areaIndex (0,3,6), false, (72327/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [112, 19, 147, 56, 155, 143, 123], ⟨areaIndex (4,5,6), true, (12489/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [113, 20, 148, 57, 53, 8, 118], ⟨areaIndex (1,6,7), true, (136393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [113, 8, 24, 37, 151, 29, 124], ⟨areaIndex (1,6,9), true, (95701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [112, 6, 150, 38, 114, 133], ⟨areaIndex (3,4,6), false, (4217/8000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [113, 7, 151, 39, 33, 137, 43], ⟨areaIndex (4,1,6), true, (250759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [112, 136, 146, 37, 19, 164, 160], ⟨areaIndex (0,5,7), true, (223721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [113, 137, 147, 38, 10, 107], ⟨areaIndex (3,1,7), false, (291173/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,1,7), false, (291173/500000)⟩, ⟨areaIndex (0,5,7), true, (223721/1000000)⟩, ⟨areaIndex (4,1,6), true, (250759/1000000)⟩, ⟨areaIndex (3,4,6), false, (4217/8000)⟩, ⟨areaIndex (1,6,9), true, (95701/1000000)⟩, ⟨areaIndex (1,6,7), true, (136393/1000000)⟩, ⟨areaIndex (4,5,6), true, (12489/100000)⟩, ⟨areaIndex (0,3,6), false, (72327/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [111, 126, 22, 148, 146, 6, 25], ⟨areaIndex (5,6,7), true, (56699/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [109, 3, 136, 14, 168, 38], ⟨areaIndex (0,3,6), true, (111817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [110, 4, 137, 15, 13, 19], ⟨areaIndex (2,1,6), true, (74947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [111, 5, 138, 16, 111], ⟨areaIndex (4,1,6), false, (479761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [112, 62, 16, 142, 22, 15], ⟨areaIndex (2,3,7), true, (160661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [8, 13, 36, 143, 172, 34], ⟨areaIndex (0,4,7), true, (167671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [9, 14, 37, 144, 43, 42, 164], ⟨areaIndex (0,1,7), true, (24891/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [10, 15, 38, 145, 147, 9], ⟨areaIndex (4,1,7), true, (178999/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,1,7), true, (178999/1000000)⟩, ⟨areaIndex (0,1,7), true, (24891/250000)⟩, ⟨areaIndex (0,4,7), true, (167671/1000000)⟩, ⟨areaIndex (2,3,7), true, (160661/1000000)⟩, ⟨areaIndex (4,1,6), false, (479761/1000000)⟩, ⟨areaIndex (2,1,6), true, (74947/500000)⟩, ⟨areaIndex (0,3,6), true, (111817/1000000)⟩, ⟨areaIndex (5,6,7), true, (56699/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [11, 16, 39, 146, 143, 4], ⟨areaIndex (1,6,7), false, (283901/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [115, 33, 19, 144, 181, 179, 29], ⟨areaIndex (0,2,6), true, (33383/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [114, 134, 136, 2, 39, 168, 164], ⟨areaIndex (0,6,7), true, (52277/500000)⟩⟩, ⟨.polynomial 56, [1, 40, 38], ⟨areaIndex (0,2,4), true, (90003/200000)⟩⟩, ⟨.polynomial 27, [2, 40, 158], ⟨areaIndex (0,2,5), true, (355427/1000000)⟩⟩, ⟨.polynomial 28, [11, 2, 44], ⟨areaIndex (0,3,7), true, (81737/250000)⟩⟩, ⟨.polynomial 29, [12, 168, 24], ⟨areaIndex (0,3,8), true, (344489/1000000)⟩⟩, ⟨.polynomial 30, [9, 38, 141], ⟨areaIndex (0,4,8), true, (178749/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,8), true, (178749/500000)⟩, ⟨areaIndex (0,3,8), true, (344489/1000000)⟩, ⟨areaIndex (0,3,7), true, (81737/250000)⟩, ⟨areaIndex (0,2,5), true, (355427/1000000)⟩, ⟨areaIndex (0,2,4), true, (90003/200000)⟩, ⟨areaIndex (0,6,7), true, (52277/500000)⟩, ⟨areaIndex (0,2,6), true, (33383/250000)⟩, ⟨areaIndex (1,6,7), false, (283901/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [11, 164, 154], ⟨areaIndex (2,3,4), true, (346661/1000000)⟩⟩, ⟨.polynomial 32, [44, 14, 19], ⟨areaIndex (2,4,1), true, (530581/1000000)⟩⟩, ⟨.polynomial 33, [156, 49, 26], ⟨areaIndex (3,4,6), true, (76483/250000)⟩⟩, ⟨.polynomial 57, [51, 154, 28], ⟨areaIndex (3,5,1), true, (448703/1000000)⟩⟩, ⟨.polynomial 34, [155, 51, 25], ⟨areaIndex (3,1,7), true, (33997/100000)⟩⟩, ⟨.polynomial 35, [156, 31, 45], ⟨areaIndex (3,1,8), true, (365063/1000000)⟩⟩, ⟨.polynomial 36, [14, 148, 146], ⟨areaIndex (4,1,8), true, (364999/1000000)⟩⟩, ⟨.polynomial 37, [31, 149, 146], ⟨areaIndex (4,6,8), true, (57671/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,6,8), true, (57671/200000)⟩, ⟨areaIndex (4,1,8), true, (364999/1000000)⟩, ⟨areaIndex (3,1,8), true, (365063/1000000)⟩, ⟨areaIndex (3,1,7), true, (33997/100000)⟩, ⟨areaIndex (3,5,1), true, (448703/1000000)⟩, ⟨areaIndex (3,4,6), true, (76483/250000)⟩, ⟨areaIndex (2,4,1), true, (530581/1000000)⟩, ⟨areaIndex (2,3,4), true, (346661/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 3, [191, 159, 61, 5, 132], ⟨areaIndex (0,3,6), true, (56047/500000)⟩⟩, ⟨.polynomial 40, [8, 4, 36, 163, 133], ⟨areaIndex (2,3,7), true, (169951/1000000)⟩⟩, ⟨.polynomial 42, [196, 166, 62, 37, 138], ⟨areaIndex (0,3,1), true, (114999/1000000)⟩⟩, ⟨.polynomial 6, [0, 156, 183, 167, 132], ⟨areaIndex (0,4,1), true, (54519/500000)⟩⟩, ⟨.polynomial 43, [39, 30, 10, 163, 136], ⟨areaIndex (2,1,6), true, (15199/100000)⟩⟩, ⟨.polynomial 44, [40, 158, 173, 169, 141], ⟨areaIndex (3,1,9), true, (54563/500000)⟩⟩, ⟨.polynomial 58, [7, 34, 159, 54, 26], ⟨areaIndex (1,8,9), true, (12309/125000)⟩⟩, ⟨.polynomial 59, [38, 27, 60, 166, 12], ⟨areaIndex (0,1,6), false, (396981/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,6), false, (396981/1000000)⟩, ⟨areaIndex (1,8,9), true, (12309/125000)⟩, ⟨areaIndex (3,1,9), true, (54563/500000)⟩, ⟨areaIndex (2,1,6), true, (15199/100000)⟩, ⟨areaIndex (0,4,1), true, (54519/500000)⟩, ⟨areaIndex (0,3,1), true, (114999/1000000)⟩, ⟨areaIndex (2,3,7), true, (169951/1000000)⟩, ⟨areaIndex (0,3,6), true, (56047/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 10, [7, 180, 21, 15, 18, 59, 153], ⟨areaIndex (3,6,7), true, (129201/1000000)⟩⟩, ⟨.polynomial 11, [8, 49, 187, 16, 18, 60, 154], ⟨areaIndex (3,6,8), true, (160861/1000000)⟩⟩, ⟨.polynomial 60, [22, 169, 61, 7, 63, 45, 142], ⟨areaIndex (0,2,6), true, (135987/1000000)⟩⟩, ⟨.polynomial 14, [11, 8, 189, 175, 19, 170, 141], ⟨areaIndex (0,4,6), true, (94891/500000)⟩⟩, ⟨.polynomial 46, [35, 9, 25, 16, 37, 171, 36], ⟨areaIndex (0,5,6), true, (138681/1000000)⟩⟩, ⟨.polynomial 47, [187, 172, 43, 48, 183, 177, 144], ⟨areaIndex (2,4,6), true, (17293/125000)⟩⟩, ⟨.polynomial 61, [0, 17, 46, 49, 186, 173, 146], ⟨areaIndex (2,6,7), true, (25647/250000)⟩⟩, ⟨.polynomial 48, [1, 17, 15, 50, 55, 174, 147], ⟨areaIndex (2,6,8), true, (1249/6250)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,6,8), true, (1249/6250)⟩, ⟨areaIndex (2,6,7), true, (25647/250000)⟩, ⟨areaIndex (2,4,6), true, (17293/125000)⟩, ⟨areaIndex (0,5,6), true, (138681/1000000)⟩, ⟨areaIndex (0,4,6), true, (94891/500000)⟩, ⟨areaIndex (0,2,6), true, (135987/1000000)⟩, ⟨areaIndex (3,6,8), true, (160861/1000000)⟩, ⟨areaIndex (3,6,7), true, (129201/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 62, [23, 49, 180, 186, 51, 46, 152], ⟨areaIndex (3,5,6), true, (96149/500000)⟩⟩, ⟨.polynomial 49, [191, 195, 203, 1, 28, 17, 162], ⟨areaIndex (5,6,8), true, (54181/250000)⟩⟩, ⟨.polynomial 63, [24, 196, 14, 2, 212, 18, 163], ⟨areaIndex (1,6,8), true, (70979/500000)⟩⟩, ⟨.polynomial 18, [210, 167, 15, 177, 16, 169, 151], ⟨areaIndex (0,7,8), true, (97407/1000000)⟩⟩, ⟨.polynomial 50, [27, 168, 26, 178, 55, 170, 152], ⟨areaIndex (2,7,8), true, (128569/1000000)⟩⟩, ⟨.polynomial 20, [10, 8, 191], ⟨areaIndex (0,2,5), true, (91917/250000)⟩⟩, ⟨.polynomial 51, [11, 200, 6], ⟨areaIndex (0,2,8), true, (428827/1000000)⟩⟩, ⟨.polynomial 64, [22, 10, 6], ⟨areaIndex (0,3,5), true, (443073/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,3,5), true, (443073/1000000)⟩, ⟨areaIndex (0,2,8), true, (428827/1000000)⟩, ⟨areaIndex (0,2,5), true, (91917/250000)⟩, ⟨areaIndex (2,7,8), true, (128569/1000000)⟩, ⟨areaIndex (0,7,8), true, (97407/1000000)⟩, ⟨areaIndex (1,6,8), true, (70979/500000)⟩, ⟨areaIndex (5,6,8), true, (54181/250000)⟩, ⟨areaIndex (3,5,6), true, (96149/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [22, 196, 186], ⟨areaIndex (2,3,4), true, (355951/1000000)⟩⟩, ⟨.polynomial 52, [11, 20, 51], ⟨areaIndex (2,4,1), true, (541093/1000000)⟩⟩, ⟨.polynomial 53, [198, 5, 176], ⟨areaIndex (2,4,8), true, (314569/1000000)⟩⟩, ⟨.polynomial 54, [197, 22, 60], ⟨areaIndex (2,5,1), true, (6633/15625)⟩⟩, ⟨.polynomial 55, [23, 13, 57], ⟨areaIndex (2,1,7), true, (390971/1000000)⟩⟩, ⟨.polynomial 23, [191, 20, 61], ⟨areaIndex (3,4,6), true, (81139/250000)⟩⟩, ⟨.polynomial 24, [189, 21, 59], ⟨areaIndex (3,1,7), true, (179297/500000)⟩⟩, ⟨.polynomial 65, [190, 21, 12], ⟨areaIndex (3,1,8), true, (395819/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,1,8), true, (395819/1000000)⟩, ⟨areaIndex (3,1,7), true, (179297/500000)⟩, ⟨areaIndex (3,4,6), true, (81139/250000)⟩, ⟨areaIndex (2,1,7), true, (390971/1000000)⟩, ⟨areaIndex (2,5,1), true, (6633/15625)⟩, ⟨areaIndex (2,4,8), true, (314569/1000000)⟩, ⟨areaIndex (2,4,1), true, (541093/1000000)⟩, ⟨areaIndex (2,3,4), true, (355951/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 66, [47, 24], ⟨areaIndex (0,1,7), false, (463933/1000000)⟩⟩, ⟨.polynomial 26, [8], ⟨areaIndex (2,3,1), true, (355951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [179, 20, 22, 23, 217, 6, 191], ⟨areaIndex (5,1,6), true, (190193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [179, 205, 22, 24, 53, 207, 190], ⟨areaIndex (4,6,7), true, (12883/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [179, 20, 214, 25, 232, 176], ⟨areaIndex (0,3,6), false, (66929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [180, 21, 215, 26, 231, 170], ⟨areaIndex (2,1,6), false, (380013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [181, 22, 216, 27, 224, 212, 192], ⟨areaIndex (4,5,6), true, (31857/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [182, 23, 217, 28, 56, 10, 187], ⟨areaIndex (1,6,7), true, (143423/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,6,7), true, (143423/1000000)⟩, ⟨areaIndex (4,5,6), true, (31857/250000)⟩, ⟨areaIndex (2,1,6), false, (380013/1000000)⟩, ⟨areaIndex (0,3,6), false, (66929/250000)⟩, ⟨areaIndex (4,6,7), true, (12883/125000)⟩, ⟨areaIndex (5,1,6), true, (190193/1000000)⟩, ⟨areaIndex (2,3,1), true, (355951/1000000)⟩, ⟨areaIndex (0,1,7), false, (463933/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [180, 30, 218, 39, 182, 201], ⟨areaIndex (3,4,6), false, (104429/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [181, 31, 219, 40, 37, 205, 42], ⟨areaIndex (4,1,6), true, (253401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [182, 32, 220, 41, 222, 36, 35], ⟨areaIndex (1,6,9), true, (96671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [181, 205, 215, 41, 21, 19, 229], ⟨areaIndex (0,5,7), true, (3588/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [182, 206, 216, 42, 10, 176], ⟨areaIndex (3,1,7), false, (579321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [180, 195, 24, 217, 215, 6, 27], ⟨areaIndex (5,6,7), true, (5857/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [178, 4, 205, 16, 237, 43], ⟨areaIndex (0,3,6), true, (116219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [179, 5, 206, 17, 13, 21], ⟨areaIndex (2,1,6), true, (501/3125)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,1,6), true, (501/3125)⟩, ⟨areaIndex (0,3,6), true, (116219/1000000)⟩, ⟨areaIndex (5,6,7), true, (5857/50000)⟩, ⟨areaIndex (3,1,7), false, (579321/1000000)⟩, ⟨areaIndex (0,5,7), true, (3588/15625)⟩, ⟨areaIndex (1,6,9), true, (96671/1000000)⟩, ⟨areaIndex (4,1,6), true, (253401/1000000)⟩, ⟨areaIndex (3,4,6), false, (104429/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [180, 6, 207, 18, 180], ⟨areaIndex (4,1,6), false, (458939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [181, 65, 18, 211, 24, 15], ⟨areaIndex (2,3,7), true, (36679/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [9, 14, 41, 212, 241, 38], ⟨areaIndex (0,4,7), true, (42697/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [10, 15, 42, 213, 48, 47, 233], ⟨areaIndex (0,1,7), true, (10131/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [11, 16, 43, 214, 216, 10], ⟨areaIndex (4,1,7), true, (182119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [12, 17, 44, 215, 212, 4], ⟨areaIndex (1,6,7), false, (67063/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [13, 18, 45, 216, 48, 207, 11], ⟨areaIndex (1,7,9), true, (24209/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [185, 36, 45, 214, 251, 249, 32], ⟨areaIndex (0,2,6), true, (138263/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,2,6), true, (138263/1000000)⟩, ⟨areaIndex (1,7,9), true, (24209/250000)⟩, ⟨areaIndex (1,6,7), false, (67063/250000)⟩, ⟨areaIndex (4,1,7), true, (182119/1000000)⟩, ⟨areaIndex (0,1,7), true, (10131/100000)⟩, ⟨areaIndex (0,4,7), true, (42697/250000)⟩, ⟨areaIndex (2,3,7), true, (36679/200000)⟩, ⟨areaIndex (4,1,6), false, (458939/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [184, 204, 206, 3, 44, 238, 234], ⟨areaIndex (0,6,7), true, (104953/1000000)⟩⟩, ⟨.polynomial 56, [1, 45, 43], ⟨areaIndex (0,2,4), true, (466389/1000000)⟩⟩, ⟨.polynomial 67, [2, 236, 42], ⟨areaIndex (0,2,8), true, (431103/1000000)⟩⟩, ⟨.polynomial 28, [12, 2, 50], ⟨areaIndex (0,3,7), true, (350373/1000000)⟩⟩, ⟨.polynomial 29, [13, 238, 50], ⟨areaIndex (0,3,8), true, (2313/6250)⟩⟩, ⟨.polynomial 30, [10, 41, 211], ⟨areaIndex (0,4,8), true, (72239/200000)⟩⟩, ⟨.polynomial 31, [12, 234, 224], ⟨areaIndex (2,3,4), true, (73879/200000)⟩⟩, ⟨.polynomial 32, [49, 15, 21], ⟨areaIndex (2,4,1), true, (110413/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,1), true, (110413/200000)⟩, ⟨areaIndex (2,3,4), true, (73879/200000)⟩, ⟨areaIndex (0,4,8), true, (72239/200000)⟩, ⟨areaIndex (0,3,8), true, (2313/6250)⟩, ⟨areaIndex (0,3,7), true, (350373/1000000)⟩, ⟨areaIndex (0,2,8), true, (431103/1000000)⟩, ⟨areaIndex (0,2,4), true, (466389/1000000)⟩, ⟨areaIndex (0,6,7), true, (104953/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [16, 49, 24], ⟨areaIndex (2,1,7), true, (406331/1000000)⟩⟩, ⟨.polynomial 69, [17, 49, 46], ⟨areaIndex (2,1,8), true, (251059/500000)⟩⟩, ⟨.polynomial 33, [228, 57, 30], ⟨areaIndex (3,4,6), true, (65053/200000)⟩⟩, ⟨.polynomial 57, [50, 226, 32], ⟨areaIndex (3,5,1), true, (475491/1000000)⟩⟩, ⟨.polynomial 34, [227, 59, 28], ⟨areaIndex (3,1,7), true, (45703/125000)⟩⟩, ⟨.polynomial 36, [16, 219, 217], ⟨areaIndex (4,1,8), true, (368119/1000000)⟩⟩, ⟨.polynomial 37, [34, 220, 217], ⟨areaIndex (4,6,8), true, (36133/125000)⟩⟩, ⟨.polynomial 70, [265, 9, 12, 67, 216], ⟨areaIndex (0,1,8), true, (14601/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,1,8), true, (14601/125000)⟩, ⟨areaIndex (4,6,8), true, (36133/125000)⟩, ⟨areaIndex (4,1,8), true, (368119/1000000)⟩, ⟨areaIndex (3,1,7), true, (45703/125000)⟩, ⟨areaIndex (3,5,1), true, (475491/1000000)⟩, ⟨areaIndex (3,4,6), true, (65053/200000)⟩, ⟨areaIndex (2,1,8), true, (251059/500000)⟩, ⟨areaIndex (2,1,7), true, (406331/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [263, 231, 69, 5, 204], ⟨areaIndex (0,3,6), true, (14539/125000)⟩⟩, ⟨.polynomial 39, [10, 232, 39, 6, 205], ⟨areaIndex (2,3,6), true, (171287/1000000)⟩⟩, ⟨.polynomial 40, [11, 5, 40, 236, 206], ⟨areaIndex (2,3,7), true, (95929/500000)⟩⟩, ⟨.polynomial 42, [269, 239, 71, 41, 211], ⟨areaIndex (0,3,1), true, (117917/1000000)⟩⟩, ⟨.polynomial 71, [270, 21, 256, 11, 43], ⟨areaIndex (2,1,9), true, (1576/15625)⟩⟩, ⟨.polynomial 6, [1, 230, 257, 241, 206], ⟨areaIndex (0,4,1), true, (13679/125000)⟩⟩, ⟨.polynomial 44, [44, 231, 1, 242, 214], ⟨areaIndex (3,1,9), true, (117631/1000000)⟩⟩, ⟨.polynomial 58, [9, 36, 232, 60, 30], ⟨areaIndex (1,8,9), true, (106307/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (1,8,9), true, (106307/1000000)⟩, ⟨areaIndex (3,1,9), true, (117631/1000000)⟩, ⟨areaIndex (0,4,1), true, (13679/125000)⟩, ⟨areaIndex (2,1,9), true, (1576/15625)⟩, ⟨areaIndex (0,3,1), true, (117917/1000000)⟩, ⟨areaIndex (2,3,7), true, (95929/500000)⟩, ⟨areaIndex (2,3,6), true, (171287/1000000)⟩, ⟨areaIndex (0,3,6), true, (14539/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 59, [43, 31, 68, 239, 13], ⟨areaIndex (0,1,6), false, (323477/1000000)⟩⟩, ⟨.polynomial 72, [47, 259, 240, 22, 7, 9, 221], ⟨areaIndex (2,1,6), true, (161929/1000000)⟩⟩, ⟨.polynomial 10, [9, 254, 25, 19, 22, 68, 227], ⟨areaIndex (3,6,7), true, (142113/1000000)⟩⟩, ⟨.polynomial 11, [10, 56, 261, 20, 22, 69, 228], ⟨areaIndex (3,6,8), true, (88507/500000)⟩⟩, ⟨.polynomial 73, [19, 245, 232, 21, 18, 246, 216], ⟨areaIndex (2,7,8), true, (27117/200000)⟩⟩, ⟨.polynomial 60, [27, 244, 71, 9, 73, 51, 217], ⟨areaIndex (0,2,6), true, (145169/1000000)⟩⟩, ⟨.polynomial 14, [15, 10, 264, 250, 24, 245, 216], ⟨areaIndex (0,4,6), true, (191621/1000000)⟩⟩, ⟨.polynomial 46, [41, 11, 30, 19, 43, 246, 42], ⟨areaIndex (0,5,6), true, (146849/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,6), true, (146849/1000000)⟩, ⟨areaIndex (0,4,6), true, (191621/1000000)⟩, ⟨areaIndex (0,2,6), true, (145169/1000000)⟩, ⟨areaIndex (2,7,8), true, (27117/200000)⟩, ⟨areaIndex (3,6,8), true, (88507/500000)⟩, ⟨areaIndex (3,6,7), true, (142113/1000000)⟩, ⟨areaIndex (2,1,6), true, (161929/1000000)⟩, ⟨areaIndex (0,1,6), false, (323477/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [262, 247, 49, 54, 258, 252, 219], ⟨areaIndex (2,4,6), true, (142433/1000000)⟩⟩, ⟨.polynomial 61, [0, 20, 53, 55, 261, 248, 221], ⟨areaIndex (2,6,7), true, (111137/1000000)⟩⟩, ⟨.polynomial 48, [1, 58, 19, 56, 63, 249, 222], ⟨areaIndex (2,6,8), true, (21509/100000)⟩⟩, ⟨.polynomial 62, [28, 56, 255, 261, 57, 52, 227], ⟨areaIndex (3,5,6), true, (102771/500000)⟩⟩, ⟨.polynomial 63, [28, 270, 14, 1, 286, 21, 237], ⟨areaIndex (1,6,8), true, (73741/500000)⟩⟩, ⟨.polynomial 18, [284, 241, 15, 251, 17, 243, 225], ⟨areaIndex (0,7,8), true, (97759/1000000)⟩⟩, ⟨.polynomial 19, [8, 7, 5], ⟨areaIndex (0,2,4), true, (479223/1000000)⟩⟩, ⟨.polynomial 20, [9, 7, 265], ⟨areaIndex (0,2,5), true, (192509/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,2,5), true, (192509/500000)⟩, ⟨areaIndex (0,2,4), true, (479223/1000000)⟩, ⟨areaIndex (0,7,8), true, (97759/1000000)⟩, ⟨areaIndex (1,6,8), true, (73741/500000)⟩, ⟨areaIndex (3,5,6), true, (102771/500000)⟩, ⟨areaIndex (2,6,8), true, (21509/100000)⟩, ⟨areaIndex (2,6,7), true, (111137/1000000)⟩, ⟨areaIndex (2,4,6), true, (142433/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [239, 274, 5], ⟨areaIndex (0,2,6), false, (66873/250000)⟩⟩, ⟨.polynomial 51, [11, 275, 6], ⟨areaIndex (0,2,8), true, (453259/1000000)⟩⟩, ⟨.polynomial 64, [25, 10, 6], ⟨areaIndex (0,3,5), true, (468703/1000000)⟩⟩, ⟨.polynomial 22, [24, 271, 261], ⟨areaIndex (2,3,4), true, (188929/500000)⟩⟩, ⟨.polynomial 74, [199, 62, 259], ⟨areaIndex (2,3,1), false, (81299/125000)⟩⟩, ⟨.polynomial 52, [12, 19, 59], ⟨areaIndex (2,4,1), true, (557763/1000000)⟩⟩, ⟨.polynomial 53, [274, 17, 252], ⟨areaIndex (2,4,8), true, (64317/200000)⟩⟩, ⟨.polynomial 54, [273, 21, 68], ⟨areaIndex (2,5,1), true, (222561/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,1), true, (222561/500000)⟩, ⟨areaIndex (2,4,8), true, (64317/200000)⟩, ⟨areaIndex (2,4,1), true, (557763/1000000)⟩, ⟨areaIndex (2,3,1), false, (81299/125000)⟩, ⟨areaIndex (2,3,4), true, (188929/500000)⟩, ⟨areaIndex (0,3,5), true, (468703/1000000)⟩, ⟨areaIndex (0,2,8), true, (453259/1000000)⟩, ⟨areaIndex (0,2,6), false, (66873/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [22, 14, 64], ⟨areaIndex (2,1,7), true, (416489/1000000)⟩⟩, ⟨.polynomial 23, [267, 22, 69], ⟨areaIndex (3,4,6), true, (338177/1000000)⟩⟩, ⟨.polynomial 24, [265, 23, 66], ⟨areaIndex (3,1,7), true, (47317/125000)⟩⟩, ⟨.polynomial 65, [266, 23, 14], ⟨areaIndex (3,1,8), true, (52187/125000)⟩⟩, ⟨.polynomial 75, [11, 207], ⟨areaIndex (0,2,3), false, (414851/1000000)⟩⟩, ⟨.polynomial 66, [55, 28], ⟨areaIndex (0,1,7), false, (392299/1000000)⟩⟩, ⟨.polynomial 26, [10], ⟨areaIndex (2,3,1), true, (188929/500000)⟩⟩, ⟨.polynomial 26, [10], ⟨areaIndex (2,3,4), false, (81299/125000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,4), false, (81299/125000)⟩, ⟨areaIndex (2,3,1), true, (188929/500000)⟩, ⟨areaIndex (0,1,7), false, (392299/1000000)⟩, ⟨areaIndex (0,2,3), false, (414851/1000000)⟩, ⟨areaIndex (3,1,8), true, (52187/125000)⟩, ⟨areaIndex (3,1,7), true, (47317/125000)⟩, ⟨areaIndex (3,4,6), true, (338177/1000000)⟩, ⟨areaIndex (2,1,7), true, (416489/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [257, 23, 25, 26, 295, 8, 269], ⟨areaIndex (5,1,6), true, (98603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [257, 283, 25, 27, 62, 285, 268], ⟨areaIndex (4,6,7), true, (25871/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [257, 23, 292, 28, 310, 254], ⟨areaIndex (0,3,6), false, (126233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [258, 24, 293, 29, 6, 252], ⟨areaIndex (2,3,6), false, (71289/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [259, 25, 294, 30, 310, 249], ⟨areaIndex (2,1,6), false, (355311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [260, 26, 295, 31, 303, 291, 271], ⟨areaIndex (4,5,6), true, (129221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [261, 27, 296, 32, 66, 13, 266], ⟨areaIndex (1,6,7), true, (148373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [259, 35, 297, 46, 261, 280], ⟨areaIndex (3,4,6), false, (32207/62500)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,4,6), false, (32207/62500)⟩, ⟨areaIndex (1,6,7), true, (148373/1000000)⟩, ⟨areaIndex (4,5,6), true, (129221/1000000)⟩, ⟨areaIndex (2,1,6), false, (355311/1000000)⟩, ⟨areaIndex (2,3,6), false, (71289/200000)⟩, ⟨areaIndex (0,3,6), false, (126233/500000)⟩, ⟨areaIndex (4,6,7), true, (25871/250000)⟩, ⟨areaIndex (5,1,6), true, (98603/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [260, 36, 298, 47, 42, 284, 50], ⟨areaIndex (4,1,6), true, (128079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [261, 37, 299, 48, 301, 42, 41], ⟨areaIndex (1,6,9), true, (24917/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [10, 284, 294, 47, 26, 23, 308], ⟨areaIndex (0,5,7), true, (47359/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [11, 285, 295, 48, 12, 255], ⟨areaIndex (3,1,7), false, (571803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [12, 286, 296, 49, 294, 32, 6], ⟨areaIndex (5,6,7), true, (119777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [257, 4, 284, 19, 316, 49], ⟨areaIndex (0,3,6), true, (29783/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [258, 5, 285, 20, 15, 24], ⟨areaIndex (2,1,6), true, (169611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [259, 6, 286, 21, 259], ⟨areaIndex (4,1,6), false, (222659/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,1,6), false, (222659/500000)⟩, ⟨areaIndex (2,1,6), true, (169611/1000000)⟩, ⟨areaIndex (0,3,6), true, (29783/250000)⟩, ⟨areaIndex (5,6,7), true, (119777/1000000)⟩, ⟨areaIndex (3,1,7), false, (571803/1000000)⟩, ⟨areaIndex (0,5,7), true, (47359/200000)⟩, ⟨areaIndex (1,6,9), true, (24917/250000)⟩, ⟨areaIndex (4,1,6), true, (128079/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [260, 75, 21, 290, 28, 17], ⟨areaIndex (2,3,7), true, (203279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [9, 15, 46, 291, 320, 42], ⟨areaIndex (0,4,7), true, (3479/20000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [10, 16, 47, 292, 54, 52, 312], ⟨areaIndex (0,1,7), true, (20507/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [11, 17, 48, 293, 295, 10], ⟨areaIndex (4,1,7), true, (185597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [12, 18, 49, 294, 291, 4], ⟨areaIndex (1,6,7), false, (256847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [13, 19, 50, 295, 54, 286, 11], ⟨areaIndex (1,7,9), true, (99149/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [262, 282, 284, 2, 47, 316, 312], ⟨areaIndex (0,6,7), true, (5259/50000)⟩⟩, ⟨.polynomial 28, [9, 0, 52], ⟨areaIndex (0,3,7), true, (14657/40000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,3,7), true, (14657/40000)⟩, ⟨areaIndex (0,6,7), true, (5259/50000)⟩, ⟨areaIndex (1,7,9), true, (99149/1000000)⟩, ⟨areaIndex (1,6,7), false, (256847/1000000)⟩, ⟨areaIndex (4,1,7), true, (185597/1000000)⟩, ⟨areaIndex (0,1,7), true, (20507/200000)⟩, ⟨areaIndex (0,4,7), true, (3479/20000)⟩, ⟨areaIndex (2,3,7), true, (203279/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [10, 314, 52], ⟨areaIndex (0,3,8), true, (194573/500000)⟩⟩, ⟨.polynomial 30, [7, 43, 287], ⟨areaIndex (0,4,8), true, (364709/1000000)⟩⟩, ⟨.polynomial 31, [9, 310, 300], ⟨areaIndex (2,3,4), true, (389279/1000000)⟩⟩, ⟨.polynomial 32, [50, 12, 18], ⟨areaIndex (2,4,1), true, (284101/500000)⟩⟩, ⟨.polynomial 68, [13, 50, 21], ⟨areaIndex (2,1,7), true, (429121/1000000)⟩⟩, ⟨.polynomial 69, [14, 50, 48], ⟨areaIndex (2,1,8), true, (532183/1000000)⟩⟩, ⟨.polynomial 33, [304, 59, 28], ⟨areaIndex (3,4,6), true, (338597/1000000)⟩⟩, ⟨.polynomial 57, [51, 302, 30], ⟨areaIndex (3,5,1), true, (123937/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,5,1), true, (123937/250000)⟩, ⟨areaIndex (3,4,6), true, (338597/1000000)⟩, ⟨areaIndex (2,1,8), true, (532183/1000000)⟩, ⟨areaIndex (2,1,7), true, (429121/1000000)⟩, ⟨areaIndex (2,4,1), true, (284101/500000)⟩, ⟨areaIndex (2,3,4), true, (389279/1000000)⟩, ⟨areaIndex (0,4,8), true, (364709/1000000)⟩, ⟨areaIndex (0,3,8), true, (194573/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [303, 61, 25], ⟨areaIndex (3,1,7), true, (191743/500000)⟩⟩, ⟨.polynomial 36, [13, 295, 293], ⟨areaIndex (4,1,8), true, (371597/1000000)⟩⟩, ⟨.polynomial 37, [32, 296, 293], ⟨areaIndex (4,6,8), true, (72371/250000)⟩⟩, ⟨.polynomial 70, [341, 9, 49, 69, 292], ⟨areaIndex (0,1,8), true, (121041/1000000)⟩⟩, ⟨.polynomial 3, [339, 307, 72, 5, 280], ⟨areaIndex (0,3,6), true, (29797/250000)⟩⟩, ⟨.polynomial 39, [10, 308, 38, 6, 281], ⟨areaIndex (2,3,6), true, (187273/1000000)⟩⟩, ⟨.polynomial 40, [11, 5, 39, 312, 282], ⟨areaIndex (2,3,7), true, (21041/100000)⟩⟩, ⟨.polynomial 76, [345, 310, 333, 40, 34], ⟨areaIndex (0,3,1), true, (123243/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,1), true, (123243/1000000)⟩, ⟨areaIndex (2,3,7), true, (21041/100000)⟩, ⟨areaIndex (2,3,6), true, (187273/1000000)⟩, ⟨areaIndex (0,3,6), true, (29797/250000)⟩, ⟨areaIndex (0,1,8), true, (121041/1000000)⟩, ⟨areaIndex (4,6,8), true, (72371/250000)⟩, ⟨areaIndex (4,1,8), true, (371597/1000000)⟩, ⟨areaIndex (3,1,7), true, (191743/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [346, 18, 332, 11, 42], ⟨areaIndex (2,1,9), true, (125233/1000000)⟩⟩, ⟨.polynomial 6, [1, 306, 333, 317, 282], ⟨areaIndex (0,4,1), true, (2203/20000)⟩⟩, ⟨.polynomial 44, [43, 307, 1, 318, 290], ⟨areaIndex (3,1,9), true, (557/4000)⟩⟩, ⟨.polynomial 77, [319, 304, 0, 312, 286], ⟨areaIndex (4,1,9), true, (46629/500000)⟩⟩, ⟨.polynomial 58, [10, 34, 0, 63, 28], ⟨areaIndex (1,8,9), true, (114053/1000000)⟩⟩, ⟨.polynomial 59, [42, 29, 70, 316, 14], ⟨areaIndex (0,1,6), false, (279409/1000000)⟩⟩, ⟨.polynomial 72, [47, 336, 317, 60, 8, 10, 298], ⟨areaIndex (2,1,6), true, (17367/100000)⟩⟩, ⟨.polynomial 10, [10, 331, 24, 20, 23, 70, 304], ⟨areaIndex (3,6,7), true, (151043/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,6,7), true, (151043/1000000)⟩, ⟨areaIndex (2,1,6), true, (17367/100000)⟩, ⟨areaIndex (0,1,6), false, (279409/1000000)⟩, ⟨areaIndex (1,8,9), true, (114053/1000000)⟩, ⟨areaIndex (4,1,9), true, (46629/500000)⟩, ⟨areaIndex (3,1,9), true, (557/4000)⟩, ⟨areaIndex (0,4,1), true, (2203/20000)⟩, ⟨areaIndex (2,1,9), true, (125233/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 11, [11, 57, 338, 21, 23, 71, 305], ⟨areaIndex (3,6,8), true, (94173/500000)⟩⟩, ⟨.polynomial 73, [20, 322, 309, 22, 19, 323, 293], ⟨areaIndex (2,7,8), true, (71651/500000)⟩⟩, ⟨.polynomial 60, [67, 321, 73, 10, 75, 51, 294], ⟨areaIndex (0,2,6), true, (153483/1000000)⟩⟩, ⟨.polynomial 14, [16, 11, 341, 327, 25, 322, 293], ⟨areaIndex (0,4,6), true, (194401/1000000)⟩⟩, ⟨.polynomial 46, [39, 12, 29, 20, 41, 323, 40], ⟨areaIndex (0,5,6), true, (155519/1000000)⟩⟩, ⟨.polynomial 47, [339, 324, 47, 54, 335, 329, 296], ⟨areaIndex (2,4,6), true, (146391/1000000)⟩⟩, ⟨.polynomial 61, [0, 21, 52, 55, 338, 325, 298], ⟨areaIndex (2,6,7), true, (118529/1000000)⟩⟩, ⟨.polynomial 48, [1, 59, 20, 56, 64, 326, 299], ⟨areaIndex (2,6,8), true, (28581/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,6,8), true, (28581/125000)⟩, ⟨areaIndex (2,6,7), true, (118529/1000000)⟩, ⟨areaIndex (2,4,6), true, (146391/1000000)⟩, ⟨areaIndex (0,5,6), true, (155519/1000000)⟩, ⟨areaIndex (0,4,6), true, (194401/1000000)⟩, ⟨areaIndex (0,2,6), true, (153483/1000000)⟩, ⟨areaIndex (2,7,8), true, (71651/500000)⟩, ⟨areaIndex (3,6,8), true, (94173/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [28, 346, 14, 0, 362, 21, 313], ⟨areaIndex (1,6,8), true, (152101/1000000)⟩⟩, ⟨.polynomial 18, [360, 317, 15, 327, 17, 319, 301], ⟨areaIndex (0,7,8), true, (123/1250)⟩⟩, ⟨.polynomial 19, [7, 6, 4], ⟨areaIndex (0,2,4), true, (19771/40000)⟩⟩, ⟨.polynomial 51, [314, 349, 3], ⟨areaIndex (0,2,6), false, (126967/500000)⟩⟩, ⟨.polynomial 51, [9, 350, 4], ⟨areaIndex (0,2,8), true, (475131/1000000)⟩⟩, ⟨.polynomial 22, [22, 345, 335], ⟨areaIndex (2,3,4), true, (39641/100000)⟩⟩, ⟨.polynomial 74, [58, 57, 333], ⟨areaIndex (2,3,1), false, (154689/250000)⟩⟩, ⟨.polynomial 52, [9, 16, 54], ⟨areaIndex (2,4,1), true, (576219/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,1), true, (576219/1000000)⟩, ⟨areaIndex (2,3,1), false, (154689/250000)⟩, ⟨areaIndex (2,3,4), true, (39641/100000)⟩, ⟨areaIndex (0,2,8), true, (475131/1000000)⟩, ⟨areaIndex (0,2,6), false, (126967/500000)⟩, ⟨areaIndex (0,2,4), true, (19771/40000)⟩, ⟨areaIndex (0,7,8), true, (123/1250)⟩, ⟨areaIndex (1,6,8), true, (152101/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [348, 14, 326], ⟨areaIndex (2,4,8), true, (164651/500000)⟩⟩, ⟨.polynomial 54, [347, 18, 64], ⟨areaIndex (2,5,1), true, (115969/250000)⟩⟩, ⟨.polynomial 55, [19, 11, 59], ⟨areaIndex (2,1,7), true, (110143/250000)⟩⟩, ⟨.polynomial 23, [341, 19, 65], ⟨areaIndex (3,4,6), true, (347527/1000000)⟩⟩, ⟨.polynomial 24, [339, 20, 61], ⟨areaIndex (3,1,7), true, (12263/31250)⟩⟩, ⟨.polynomial 75, [9, 65], ⟨areaIndex (0,2,3), false, (12179/31250)⟩⟩, ⟨.polynomial 66, [49, 24], ⟨areaIndex (0,1,7), false, (353359/1000000)⟩⟩, ⟨.polynomial 26, [9], ⟨areaIndex (2,3,1), true, (39641/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,3,1), true, (39641/100000)⟩, ⟨areaIndex (0,1,7), false, (353359/1000000)⟩, ⟨areaIndex (0,2,3), false, (12179/31250)⟩, ⟨areaIndex (3,1,7), true, (12263/31250)⟩, ⟨areaIndex (3,4,6), true, (347527/1000000)⟩, ⟨areaIndex (2,1,7), true, (110143/250000)⟩, ⟨areaIndex (2,5,1), true, (115969/250000)⟩, ⟨areaIndex (2,4,8), true, (164651/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [9], ⟨areaIndex (2,3,4), false, (154689/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [330, 19, 21, 22, 368, 7, 342], ⟨areaIndex (5,1,6), true, (51069/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [330, 356, 21, 23, 56, 358, 341], ⟨areaIndex (4,6,7), true, (10391/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [330, 19, 365, 24, 383, 327], ⟨areaIndex (0,3,6), false, (59727/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [331, 20, 366, 25, 6, 325], ⟨areaIndex (2,3,6), false, (86507/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [332, 21, 367, 26, 383, 322], ⟨areaIndex (2,1,6), false, (6667/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [333, 22, 368, 27, 376, 364, 344], ⟨areaIndex (4,5,6), true, (26163/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [334, 23, 369, 28, 60, 12, 339], ⟨areaIndex (1,6,7), true, (76473/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,6,7), true, (76473/500000)⟩, ⟨areaIndex (4,5,6), true, (26163/200000)⟩, ⟨areaIndex (2,1,6), false, (6667/20000)⟩, ⟨areaIndex (2,3,6), false, (86507/250000)⟩, ⟨areaIndex (0,3,6), false, (59727/250000)⟩, ⟨areaIndex (4,6,7), true, (10391/100000)⟩, ⟨areaIndex (5,1,6), true, (51069/250000)⟩, ⟨areaIndex (2,3,4), false, (154689/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [332, 31, 370, 43, 334, 353], ⟨areaIndex (3,4,6), false, (255327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [333, 32, 371, 44, 39, 357, 47], ⟨areaIndex (4,1,6), true, (4041/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [334, 33, 372, 45, 374, 39, 37], ⟨areaIndex (1,6,9), true, (1638/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [10, 357, 367, 44, 24, 386], ⟨areaIndex (0,4,7), true, (178599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 2,3, true⟩, [11, 358, 368, 45, 11], ⟨areaIndex (2,3,7), false, (108189/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [12, 359, 369, 46, 13, 329], ⟨areaIndex (3,1,7), false, (553437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [13, 360, 370, 47, 22, 362], ⟨areaIndex (4,1,7), true, (38183/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [14, 361, 371, 48, 46, 44, 43], ⟨areaIndex (1,7,9), true, (6561/62500)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,7,9), true, (6561/62500)⟩, ⟨areaIndex (4,1,7), true, (38183/200000)⟩, ⟨areaIndex (3,1,7), false, (553437/1000000)⟩, ⟨areaIndex (2,3,7), false, (108189/250000)⟩, ⟨areaIndex (0,4,7), true, (178599/1000000)⟩, ⟨areaIndex (1,6,9), true, (1638/15625)⟩, ⟨areaIndex (4,1,6), true, (4041/15625)⟩, ⟨areaIndex (3,4,6), false, (255327/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [332, 6, 359, 20, 391, 48], ⟨areaIndex (0,3,6), true, (122501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [333, 2, 20, 363, 27, 17], ⟨areaIndex (2,3,7), true, (109769/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [334, 3, 21, 364, 334], ⟨areaIndex (4,1,7), false, (391079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, true⟩, [10, 16, 43, 365, 345, 15], ⟨areaIndex (0,3,7), false, (559191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [11, 17, 44, 366, 52, 50, 386], ⟨areaIndex (0,1,7), true, (52113/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, true⟩, [7, 13, 45, 364, 21, 26], ⟨areaIndex (2,1,6), true, (5737/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [334, 354, 356, 7, 42, 388, 384], ⟨areaIndex (0,6,7), true, (105523/1000000)⟩⟩, ⟨.polynomial 78, [44, 0, 40], ⟨areaIndex (0,2,7), true, (75507/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,2,7), true, (75507/200000)⟩, ⟨areaIndex (0,6,7), true, (105523/1000000)⟩, ⟨areaIndex (2,1,6), true, (5737/31250)⟩, ⟨areaIndex (0,1,7), true, (52113/500000)⟩, ⟨areaIndex (0,3,7), false, (559191/1000000)⟩, ⟨areaIndex (4,1,7), false, (391079/1000000)⟩, ⟨areaIndex (2,3,7), true, (109769/500000)⟩, ⟨areaIndex (0,3,6), true, (122501/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [7, 1, 48], ⟨areaIndex (0,3,7), true, (379067/1000000)⟩⟩, ⟨.polynomial 30, [13, 39, 359], ⟨areaIndex (0,4,8), true, (369999/1000000)⟩⟩, ⟨.polynomial 31, [8, 382, 372], ⟨areaIndex (2,3,4), true, (202769/500000)⟩⟩, ⟨.polynomial 32, [45, 5, 17], ⟨areaIndex (2,4,1), true, (588599/1000000)⟩⟩, ⟨.polynomial 68, [6, 45, 20], ⟨areaIndex (2,1,7), true, (455059/1000000)⟩⟩, ⟨.polynomial 69, [7, 45, 44], ⟨areaIndex (2,1,8), true, (564333/1000000)⟩⟩, ⟨.polynomial 79, [34, 373, 20], ⟨areaIndex (3,4,1), true, (699151/1000000)⟩⟩, ⟨.polynomial 33, [377, 55, 28], ⟨areaIndex (3,4,6), true, (347953/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,4,6), true, (347953/1000000)⟩, ⟨areaIndex (3,4,1), true, (699151/1000000)⟩, ⟨areaIndex (2,1,8), true, (564333/1000000)⟩, ⟨areaIndex (2,1,7), true, (455059/1000000)⟩, ⟨areaIndex (2,4,1), true, (588599/1000000)⟩, ⟨areaIndex (2,3,4), true, (202769/500000)⟩, ⟨areaIndex (0,4,8), true, (369999/1000000)⟩, ⟨areaIndex (0,3,7), true, (379067/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 34, [375, 56, 24], ⟨areaIndex (3,1,7), true, (396989/1000000)⟩⟩, ⟨.polynomial 37, [30, 367, 364], ⟨areaIndex (4,6,8), true, (28991/100000)⟩⟩, ⟨.polynomial 3, [409, 377, 66, 2, 350], ⟨areaIndex (0,3,6), true, (122561/1000000)⟩⟩, ⟨.polynomial 39, [8, 378, 35, 3, 351], ⟨areaIndex (2,3,6), true, (200397/1000000)⟩⟩, ⟨.polynomial 40, [9, 3, 36, 382, 352], ⟨areaIndex (2,3,7), true, (11287/50000)⟩⟩, ⟨.polynomial 80, [9, 376, 393, 378, 18], ⟨areaIndex (2,4,5), true, (169341/1000000)⟩⟩, ⟨.polynomial 76, [416, 381, 404, 38, 32], ⟨areaIndex (0,3,1), true, (68269/500000)⟩⟩, ⟨.polynomial 71, [417, 23, 403, 10, 40], ⟨areaIndex (2,1,9), true, (73697/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,1,9), true, (73697/500000)⟩, ⟨areaIndex (0,3,1), true, (68269/500000)⟩, ⟨areaIndex (2,4,5), true, (169341/1000000)⟩, ⟨areaIndex (2,3,7), true, (11287/50000)⟩, ⟨areaIndex (2,3,6), true, (200397/1000000)⟩, ⟨areaIndex (0,3,6), true, (122561/1000000)⟩, ⟨areaIndex (4,6,8), true, (28991/100000)⟩, ⟨areaIndex (3,1,7), true, (396989/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 6, [1, 68, 404, 9, 353], ⟨areaIndex (0,4,1), true, (112687/1000000)⟩⟩, ⟨.polynomial 81, [41, 33, 12, 384, 27], ⟨areaIndex (2,1,6), true, (186019/1000000)⟩⟩, ⟨.polynomial 82, [42, 31, 2, 385, 36], ⟨areaIndex (3,1,9), true, (165783/1000000)⟩⟩, ⟨.polynomial 77, [12, 376, 0, 384, 358], ⟨areaIndex (4,1,9), true, (97543/1000000)⟩⟩, ⟨.polynomial 10, [9, 400, 21, 17, 19, 62, 373], ⟨areaIndex (3,6,7), true, (158961/1000000)⟩⟩, ⟨.polynomial 73, [16, 390, 377, 18, 15, 391, 361], ⟨areaIndex (2,7,8), true, (151191/1000000)⟩⟩, ⟨.polynomial 83, [63, 7, 23, 46, 22, 389, 32], ⟨areaIndex (0,2,6), true, (84133/500000)⟩⟩, ⟨.polynomial 84, [63, 8, 409, 47, 58, 390, 59], ⟨areaIndex (3,1,8), true, (110533/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,1,8), true, (110533/250000)⟩, ⟨areaIndex (0,2,6), true, (84133/500000)⟩, ⟨areaIndex (2,7,8), true, (151191/1000000)⟩, ⟨areaIndex (3,6,7), true, (158961/1000000)⟩, ⟨areaIndex (4,1,9), true, (97543/1000000)⟩, ⟨areaIndex (3,1,9), true, (165783/1000000)⟩, ⟨areaIndex (2,1,6), true, (186019/1000000)⟩, ⟨areaIndex (0,4,1), true, (112687/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 14, [14, 9, 410, 17, 22, 391, 362], ⟨areaIndex (0,4,6), true, (20147/100000)⟩⟩, ⟨.polynomial 47, [11, 392, 42, 49, 403, 18, 364], ⟨areaIndex (2,4,6), true, (75657/500000)⟩⟩, ⟨.polynomial 61, [0, 17, 47, 50, 406, 393, 366], ⟨areaIndex (2,6,7), true, (125397/1000000)⟩⟩, ⟨.polynomial 48, [1, 3, 17, 51, 58, 394, 367], ⟨areaIndex (2,6,8), true, (48477/200000)⟩⟩, ⟨.polynomial 85, [52, 49, 395, 408, 10, 398, 47], ⟨areaIndex (4,1,7), true, (194029/1000000)⟩⟩, ⟨.polynomial 18, [428, 385, 12, 395, 14, 387, 369], ⟨areaIndex (0,7,8), true, (1251/12500)⟩⟩, ⟨.polynomial 19, [7, 5, 4], ⟨areaIndex (0,2,4), true, (10421/20000)⟩⟩, ⟨.polynomial 51, [382, 417, 3], ⟨areaIndex (0,2,6), false, (240197/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,2,6), false, (240197/1000000)⟩, ⟨areaIndex (0,2,4), true, (10421/20000)⟩, ⟨areaIndex (0,7,8), true, (1251/12500)⟩, ⟨areaIndex (4,1,7), true, (194029/1000000)⟩, ⟨areaIndex (2,6,8), true, (48477/200000)⟩, ⟨areaIndex (2,6,7), true, (125397/1000000)⟩, ⟨areaIndex (2,4,6), true, (75657/500000)⟩, ⟨areaIndex (0,4,6), true, (20147/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [9, 418, 4], ⟨areaIndex (0,2,8), true, (503651/1000000)⟩⟩, ⟨.polynomial 51, [10, 384, 419], ⟨areaIndex (2,6,8), false, (78579/250000)⟩⟩, ⟨.polynomial 22, [21, 414, 404], ⟨areaIndex (2,3,4), true, (20587/50000)⟩⟩, ⟨.polynomial 74, [54, 53, 402], ⟨areaIndex (2,3,1), false, (293189/500000)⟩⟩, ⟨.polynomial 52, [10, 18, 50], ⟨areaIndex (2,4,1), true, (595957/1000000)⟩⟩, ⟨.polynomial 53, [417, 15, 395], ⟨areaIndex (2,4,8), true, (337191/1000000)⟩⟩, ⟨.polynomial 54, [416, 20, 60], ⟨areaIndex (2,5,1), true, (96659/200000)⟩⟩, ⟨.polynomial 55, [21, 12, 55], ⟨areaIndex (2,1,7), true, (232181/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,1,7), true, (232181/500000)⟩, ⟨areaIndex (2,5,1), true, (96659/200000)⟩, ⟨areaIndex (2,4,8), true, (337191/1000000)⟩, ⟨areaIndex (2,4,1), true, (595957/1000000)⟩, ⟨areaIndex (2,3,1), false, (293189/500000)⟩, ⟨areaIndex (2,3,4), true, (20587/50000)⟩, ⟨areaIndex (2,6,8), false, (78579/250000)⟩, ⟨areaIndex (0,2,8), true, (503651/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 86, [32, 407, 54], ⟨areaIndex (3,4,1), true, (699577/1000000)⟩⟩, ⟨.polynomial 23, [411, 20, 62], ⟨areaIndex (3,4,6), true, (355871/1000000)⟩⟩, ⟨.polynomial 24, [409, 21, 58], ⟨areaIndex (3,1,7), true, (404907/1000000)⟩⟩, ⟨.polynomial 25, [14, 401, 399], ⟨areaIndex (4,1,8), true, (380029/1000000)⟩⟩, ⟨.polynomial 87, [32, 70], ⟨areaIndex (0,3,6), true, (31013/250000)⟩⟩, ⟨.polynomial 75, [13, 64], ⟨areaIndex (0,2,3), false, (90743/250000)⟩⟩, ⟨.polynomial 26, [11], ⟨areaIndex (2,3,1), true, (20587/50000)⟩⟩, ⟨.polynomial 26, [11], ⟨areaIndex (2,3,4), false, (293189/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,3,4), false, (293189/500000)⟩, ⟨areaIndex (2,3,1), true, (20587/50000)⟩, ⟨areaIndex (0,2,3), false, (90743/250000)⟩, ⟨areaIndex (0,3,6), true, (31013/250000)⟩, ⟨areaIndex (4,1,8), true, (380029/1000000)⟩, ⟨areaIndex (3,1,7), true, (404907/1000000)⟩, ⟨areaIndex (3,4,6), true, (355871/1000000)⟩, ⟨areaIndex (3,4,1), true, (699577/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [401, 22, 23, 25, 439, 9, 413], ⟨areaIndex (5,1,6), true, (214399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [400, 21, 435, 26, 451, 390], ⟨areaIndex (2,1,6), false, (311099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [401, 22, 436, 27, 444, 36, 412], ⟨areaIndex (4,5,6), true, (133831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [402, 23, 437, 28, 34, 14, 7], ⟨areaIndex (4,1,6), true, (134463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [403, 24, 438, 29, 55, 12, 408], ⟨areaIndex (1,6,7), true, (15773/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [57, 32, 54, 8, 7, 64], ⟨areaIndex (2,3,6), false, (66251/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [6, 424, 434, 41, 23, 453], ⟨areaIndex (0,4,7), true, (192707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [7, 425, 435, 42, 8, 395], ⟨areaIndex (3,1,7), false, (533167/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,1,7), false, (533167/1000000)⟩, ⟨areaIndex (0,4,7), true, (192707/1000000)⟩, ⟨areaIndex (2,3,6), false, (66251/200000)⟩, ⟨areaIndex (1,6,7), true, (15773/100000)⟩, ⟨areaIndex (4,1,6), true, (134463/500000)⟩, ⟨areaIndex (4,5,6), true, (133831/1000000)⟩, ⟨areaIndex (2,1,6), false, (311099/1000000)⟩, ⟨areaIndex (5,1,6), true, (214399/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [8, 426, 436, 43, 19, 15], ⟨areaIndex (4,1,7), true, (6421/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [399, 8, 39, 435, 437, 420, 0], ⟨areaIndex (4,6,7), true, (52731/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [398, 1, 15, 428, 23, 11], ⟨areaIndex (2,3,7), true, (46779/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [399, 2, 16, 429, 399], ⟨areaIndex (4,1,7), false, (94647/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, true⟩, [4, 7, 39, 427, 13, 20], ⟨areaIndex (2,1,6), true, (40561/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [397, 417, 419, 4, 36, 451, 447], ⟨areaIndex (0,6,7), true, (26599/250000)⟩⟩, ⟨.polynomial 78, [39, 0, 35], ⟨areaIndex (0,2,7), true, (400059/1000000)⟩⟩, ⟨.polynomial 30, [8, 33, 421], ⟨areaIndex (0,4,8), true, (385787/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,4,8), true, (385787/1000000)⟩, ⟨areaIndex (0,2,7), true, (400059/1000000)⟩, ⟨areaIndex (0,6,7), true, (26599/250000)⟩, ⟨areaIndex (2,1,6), true, (40561/200000)⟩, ⟨areaIndex (4,1,7), false, (94647/250000)⟩, ⟨areaIndex (2,3,7), true, (46779/200000)⟩, ⟨areaIndex (4,6,7), true, (52731/500000)⟩, ⟨areaIndex (4,1,7), true, (6421/31250)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 31, [5, 444, 434], ⟨areaIndex (2,3,4), true, (83979/200000)⟩⟩, ⟨.polynomial 32, [39, 4, 13], ⟨areaIndex (2,4,1), true, (124609/200000)⟩⟩, ⟨.polynomial 68, [5, 39, 13], ⟨areaIndex (2,1,7), true, (121483/250000)⟩⟩, ⟨.polynomial 79, [25, 434, 15], ⟨areaIndex (3,4,1), true, (717797/1000000)⟩⟩, ⟨.polynomial 33, [438, 47, 10], ⟨areaIndex (3,4,6), true, (357423/1000000)⟩⟩, ⟨.polynomial 34, [436, 48, 16], ⟨areaIndex (3,1,7), true, (409691/1000000)⟩⟩, ⟨.polynomial 36, [13, 428, 426], ⟨areaIndex (4,1,8), true, (24467/62500)⟩⟩, ⟨.polynomial 37, [13, 429, 426], ⟨areaIndex (4,6,8), true, (145731/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (4,6,8), true, (145731/500000)⟩, ⟨areaIndex (4,1,8), true, (24467/62500)⟩, ⟨areaIndex (3,1,7), true, (409691/1000000)⟩, ⟨areaIndex (3,4,6), true, (357423/1000000)⟩, ⟨areaIndex (3,4,1), true, (717797/1000000)⟩, ⟨areaIndex (2,1,7), true, (121483/250000)⟩, ⟨areaIndex (2,4,1), true, (124609/200000)⟩, ⟨areaIndex (2,3,4), true, (83979/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [7, 2, 25, 442, 412], ⟨areaIndex (2,3,7), true, (119977/500000)⟩⟩, ⟨.polynomial 80, [7, 436, 453, 438, 13], ⟨areaIndex (2,4,5), true, (183389/1000000)⟩⟩, ⟨.polynomial 76, [476, 441, 464, 27, 24], ⟨areaIndex (0,3,1), true, (150887/1000000)⟩⟩, ⟨.polynomial 6, [0, 55, 463, 7, 412], ⟨areaIndex (0,4,1), true, (29519/250000)⟩⟩, ⟨.polynomial 81, [29, 23, 9, 443, 20], ⟨areaIndex (2,1,6), true, (25821/125000)⟩⟩, ⟨.polynomial 88, [467, 49, 463, 0, 45], ⟨areaIndex (1,6,8), true, (86913/500000)⟩⟩, ⟨.polynomial 83, [51, 3, 16, 31, 15, 445, 22], ⟨areaIndex (0,2,6), true, (93717/500000)⟩⟩, ⟨.polynomial 83, [52, 4, 17, 32, 16, 446, 47], ⟨areaIndex (3,1,7), true, (416049/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,1,7), true, (416049/1000000)⟩, ⟨areaIndex (0,2,6), true, (93717/500000)⟩, ⟨areaIndex (1,6,8), true, (86913/500000)⟩, ⟨areaIndex (2,1,6), true, (25821/125000)⟩, ⟨areaIndex (0,4,1), true, (29519/250000)⟩, ⟨areaIndex (0,3,1), true, (150887/1000000)⟩, ⟨areaIndex (2,4,5), true, (183389/1000000)⟩, ⟨areaIndex (2,3,7), true, (119977/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 84, [52, 5, 466, 33, 47, 447, 48], ⟨areaIndex (3,1,8), true, (126671/250000)⟩⟩, ⟨.polynomial 14, [9, 6, 467, 13, 17, 448, 419], ⟨areaIndex (0,4,6), true, (212479/1000000)⟩⟩, ⟨.polynomial 47, [8, 449, 31, 35, 460, 14, 421], ⟨areaIndex (2,4,6), true, (19811/125000)⟩⟩, ⟨.polynomial 61, [0, 3, 25, 36, 463, 450, 423], ⟨areaIndex (2,6,7), true, (134639/1000000)⟩⟩, ⟨.polynomial 48, [50, 424, 1, 3, 46, 451, 37], ⟨areaIndex (4,6,8), false, (397907/1000000)⟩⟩, ⟨.polynomial 48, [2, 4, 13, 38, 47, 452, 425], ⟨areaIndex (2,6,8), true, (33039/125000)⟩⟩, ⟨.polynomial 48, [3, 5, 14, 39, 48, 453, 52], ⟨areaIndex (3,4,1), true, (23033/31250)⟩⟩, ⟨.polynomial 89, [8, 16, 1, 11, 473, 21, 438], ⟨areaIndex (4,1,6), true, (28237/100000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,1,6), true, (28237/100000)⟩, ⟨areaIndex (3,4,1), true, (23033/31250)⟩, ⟨areaIndex (2,6,8), true, (33039/125000)⟩, ⟨areaIndex (4,6,8), false, (397907/1000000)⟩, ⟨areaIndex (2,6,7), true, (134639/1000000)⟩, ⟨areaIndex (2,4,6), true, (19811/125000)⟩, ⟨areaIndex (0,4,6), true, (212479/1000000)⟩, ⟨areaIndex (3,1,8), true, (126671/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 18, [487, 444, 12, 454, 13, 446, 428], ⟨areaIndex (0,7,8), true, (51087/500000)⟩⟩, ⟨.polynomial 19, [10, 7, 6], ⟨areaIndex (0,2,4), true, (558401/1000000)⟩⟩, ⟨.polynomial 51, [441, 476, 4], ⟨areaIndex (0,2,6), false, (21827/100000)⟩⟩, ⟨.polynomial 90, [36, 2, 449], ⟨areaIndex (0,4,8), true, (387881/1000000)⟩⟩, ⟨.polynomial 22, [19, 472, 462], ⟨areaIndex (2,3,4), true, (212977/500000)⟩⟩, ⟨.polynomial 74, [39, 43, 460], ⟨areaIndex (2,3,1), false, (274677/500000)⟩⟩, ⟨.polynomial 52, [11, 17, 6], ⟨areaIndex (2,4,1), true, (323713/500000)⟩⟩, ⟨.polynomial 86, [435, 26, 462], ⟨areaIndex (4,1,6), false, (53259/125000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,1,6), false, (53259/125000)⟩, ⟨areaIndex (2,4,1), true, (323713/500000)⟩, ⟨areaIndex (2,3,1), false, (274677/500000)⟩, ⟨areaIndex (2,3,4), true, (212977/500000)⟩, ⟨areaIndex (0,4,8), true, (387881/1000000)⟩, ⟨areaIndex (0,2,6), false, (21827/100000)⟩, ⟨areaIndex (0,2,4), true, (558401/1000000)⟩, ⟨areaIndex (0,7,8), true, (51087/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 91, [0, 11, 18], ⟨areaIndex (4,1,8), false, (650153/1000000)⟩⟩, ⟨.polynomial 26, [4], ⟨areaIndex (2,3,1), true, (212977/500000)⟩⟩, ⟨.polynomial 26, [4], ⟨areaIndex (2,3,4), false, (274677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,4, true⟩, [450, 13, 485, 20, 9, 7], ⟨areaIndex (0,4,6), true, (108267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [451, 14, 486, 21, 502, 441], ⟨areaIndex (2,1,6), false, (275581/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [2, 471, 481, 28, 3, 441], ⟨areaIndex (3,1,7), false, (253811/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [3, 472, 482, 29, 7, 15], ⟨areaIndex (4,1,7), true, (117189/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [6, 459, 461, 0, 3, 493, 489], ⟨areaIndex (0,6,7), true, (11067/100000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,6,7), true, (11067/100000)⟩, ⟨areaIndex (4,1,7), true, (117189/500000)⟩, ⟨areaIndex (3,1,7), false, (253811/500000)⟩, ⟨areaIndex (2,1,6), false, (275581/1000000)⟩, ⟨areaIndex (0,4,6), true, (108267/500000)⟩, ⟨areaIndex (2,3,4), false, (274677/500000)⟩, ⟨areaIndex (2,3,1), true, (212977/500000)⟩, ⟨areaIndex (4,1,8), false, (650153/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 78, [25, 0, 20], ⟨areaIndex (0,2,7), true, (432743/1000000)⟩⟩, ⟨.polynomial 76, [507, 472, 495, 7, 4], ⟨areaIndex (0,3,1), true, (17513/100000)⟩⟩, ⟨.polynomial 83, [22, 0, 2, 8, 1, 473, 4], ⟨areaIndex (0,2,6), true, (218597/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,2,6), true, (218597/1000000)⟩, ⟨areaIndex (0,3,1), true, (17513/100000)⟩, ⟨areaIndex (0,2,7), true, (432743/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hAPR hBEP hBFP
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
  exact false_of_endpoints (index := areaIndex (0,2,6))
    (l := 0) (u := 16) (low := (218597/1000000)) (high := (21827/100000))
    hstate55 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rppp
