module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/RE route rmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmpmpp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,7) false, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,5) false, Bracket.fact (1,7,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,5) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb1 := (Bracket.fact (6,0,5) false) :: tb0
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
  have hf5 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) ((hP 5).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (6,7,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb6 := (Bracket.fact (7,0,5) false) :: tb5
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
  have hf10 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,9,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,2) true) :: tb11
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
  have hf15 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb16 := (Bracket.fact (2,4,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,6,7,8⟩) ht16
      (by decide : Plucker.infer ⟨0,2,6,7,8⟩ tb16 = some (Bracket.fact (0,7,8) false))
  let tb17 := (Bracket.fact (0,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) :=
    Plucker.infer_sound (p := ⟨2,0,4,5,7⟩) ht17
      (by decide : Plucker.infer ⟨2,0,4,5,7⟩ tb17 = some (Bracket.fact (2,5,7) false))
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,4,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (347/500)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 2 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 4 8 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 3 5 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C56

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 47, 22], ⟨areaIndex (0,5,7), false, (100899/200000)⟩⟩, ⟨.polynomial 1, [10, 39, 17], ⟨areaIndex (0,4,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [8, 32, 24], ⟨areaIndex (2,3,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [57, 47, 54, 52, 15], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [58, 47, 57, 50, 15], ⟨areaIndex (0,2,8), true, (107811/1000000)⟩⟩, ⟨.polynomial 5, [59, 28, 1, 42, 15], ⟨areaIndex (2,3,1), true, (19703/125000)⟩⟩, ⟨.polynomial 6, [16, 3, 60, 28, 43], ⟨areaIndex (0,3,7), false, (58589/125000)⟩⟩, ⟨.polynomial 7, [56, 29, 54, 34, 17], ⟨areaIndex (3,4,7), true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (2259/20000)⟩, ⟨areaIndex (0,3,7), false, (58589/125000)⟩, ⟨areaIndex (2,3,1), true, (19703/125000)⟩, ⟨areaIndex (0,2,8), true, (107811/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,3,7), false, (380989/1000000)⟩, ⟨areaIndex (0,4,7), false, (380989/1000000)⟩, ⟨areaIndex (0,5,7), false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 29, 4, 33, 10], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [46, 33, 45, 36, 16], ⟨areaIndex (3,5,8), true, (23039/200000)⟩⟩, ⟨.polynomial 10, [7, 11, 4, 32, 47], ⟨areaIndex (3,1,7), false, (115013/250000)⟩⟩, ⟨.polynomial 11, [63, 33, 59, 41, 17], ⟨areaIndex (0,5,7), true, (276987/1000000)⟩⟩, ⟨.polynomial 12, [44, 34, 42, 35, 18], ⟨areaIndex (5,1,7), true, (288171/1000000)⟩⟩, ⟨.polynomial 13, [43, 3, 42, 35, 19], ⟨areaIndex (5,7,8), true, (32099/250000)⟩⟩, ⟨.polynomial 14, [10, 32, 55, 40, 14], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩, ⟨.polynomial 15, [11, 30, 56, 38, 15], ⟨areaIndex (0,5,1), true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (21567/200000)⟩, ⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (5,7,8), true, (32099/250000)⟩, ⟨areaIndex (5,1,7), true, (288171/1000000)⟩, ⟨areaIndex (0,5,7), true, (276987/1000000)⟩, ⟨areaIndex (3,1,7), false, (115013/250000)⟩, ⟨areaIndex (3,5,8), true, (23039/200000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 33, 56, 8, 14], ⟨areaIndex (3,6,7), true, (3827/40000)⟩⟩, ⟨.polynomial 17, [12, 41, 60, 53, 22], ⟨areaIndex (0,3,8), true, (14123/125000)⟩⟩, ⟨.polynomial 18, [39, 68, 32, 72, 1, 69, 7], ⟨areaIndex (0,2,6), true, (4727/50000)⟩⟩, ⟨.polynomial 19, [56, 59, 41, 0, 49, 10, 16], ⟨areaIndex (0,5,6), true, (135567/500000)⟩⟩, ⟨.polynomial 20, [57, 59, 10, 1, 56, 0, 23], ⟨areaIndex (0,3,6), true, (59957/500000)⟩⟩, ⟨.polynomial 21, [58, 59, 11, 71, 57, 9, 24], ⟨areaIndex (0,3,7), true, (299673/1000000)⟩⟩, ⟨.polynomial 22, [59, 60, 44, 17, 52, 4, 30], ⟨areaIndex (2,3,7), true, (268313/1000000)⟩⟩, ⟨.polynomial 23, [50, 61, 43, 5, 45, 66, 31], ⟨areaIndex (3,4,7), true, (62469/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,7), true, (62469/500000)⟩, ⟨areaIndex (2,3,7), true, (268313/1000000)⟩, ⟨areaIndex (0,3,7), true, (299673/1000000)⟩, ⟨areaIndex (0,3,6), true, (59957/500000)⟩, ⟨areaIndex (0,5,6), true, (135567/500000)⟩, ⟨areaIndex (0,2,6), true, (4727/50000)⟩, ⟨areaIndex (0,3,8), true, (14123/125000)⟩, ⟨areaIndex (3,6,7), true, (3827/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [72, 57, 46, 77, 2, 59, 23], ⟨areaIndex (2,3,4), true, (345093/1000000)⟩⟩, ⟨.polynomial 25, [4, 58, 65, 0, 3, 59, 37], ⟨areaIndex (3,6,7), true, (20613/200000)⟩⟩, ⟨.polynomial 26, [12, 79, 64, 61, 68, 59, 25], ⟨areaIndex (2,4,8), true, (70647/200000)⟩⟩, ⟨.polynomial 27, [67, 0, 65, 61, 66, 60, 39], ⟨areaIndex (6,7,8), true, (97749/1000000)⟩⟩, ⟨.polynomial 28, [81, 50, 61, 76, 78, 55, 34], ⟨areaIndex (0,4,7), true, (33187/200000)⟩⟩, ⟨.polynomial 29, [79, 19, 67, 66, 24, 51, 39], ⟨areaIndex (2,7,8), true, (269017/1000000)⟩⟩, ⟨.polynomial 30, [47, 26, 70, 56, 1, 51, 19], ⟨areaIndex (0,4,6), true, (195279/1000000)⟩⟩, ⟨.polynomial 31, [53, 74, 19, 55, 9, 50, 41], ⟨areaIndex (4,7,8), true, (67411/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,7,8), true, (67411/500000)⟩, ⟨areaIndex (0,4,6), true, (195279/1000000)⟩, ⟨areaIndex (2,7,8), true, (269017/1000000)⟩, ⟨areaIndex (0,4,7), true, (33187/200000)⟩, ⟨areaIndex (6,7,8), true, (97749/1000000)⟩, ⟨areaIndex (2,4,8), true, (70647/200000)⟩, ⟨areaIndex (3,6,7), true, (20613/200000)⟩, ⟨areaIndex (2,3,4), true, (345093/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [58, 72, 17, 6, 28, 49, 43], ⟨areaIndex (1,6,7), true, (101891/1000000)⟩⟩, ⟨.polynomial 33, [78, 5, 52, 73, 75, 50, 42], ⟨areaIndex (5,6,7), true, (59029/500000)⟩⟩, ⟨.polynomial 34, [71, 6, 24, 62, 70, 0, 37], ⟨areaIndex (3,6,7), true, (26667/250000)⟩⟩, ⟨.polynomial 35, [48, 45, 72], ⟨areaIndex (0,2,5), false, (615901/1000000)⟩⟩, ⟨.polynomial 36, [15, 76, 1], ⟨areaIndex (0,3,7), true, (159791/500000)⟩⟩, ⟨.polynomial 37, [6, 46, 76], ⟨areaIndex (4,6,8), false, (46471/100000)⟩⟩, ⟨.polynomial 38, [78, 77, 10], ⟨areaIndex (0,7,8), true, (283749/1000000)⟩⟩, ⟨.polynomial 39, [16, 72, 15], ⟨areaIndex (2,3,4), true, (486251/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,4), true, (486251/1000000)⟩, ⟨areaIndex (0,7,8), true, (283749/1000000)⟩, ⟨areaIndex (4,6,8), false, (46471/100000)⟩, ⟨areaIndex (0,3,7), true, (159791/500000)⟩, ⟨areaIndex (0,2,5), false, (615901/1000000)⟩, ⟨areaIndex (3,6,7), true, (26667/250000)⟩, ⟨areaIndex (5,6,7), true, (59029/500000)⟩, ⟨areaIndex (1,6,7), true, (101891/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [71, 68, 6], ⟨areaIndex (2,5,7), true, (152029/500000)⟩⟩, ⟨.polynomial 41, [0, 11, 27], ⟨areaIndex (2,5,8), true, (701471/1000000)⟩⟩, ⟨.polynomial 42, [64, 7, 8], ⟨areaIndex (3,5,6), true, (158863/500000)⟩⟩, ⟨.polynomial 43, [64, 8, 10], ⟨areaIndex (3,1,7), true, (301559/1000000)⟩⟩, ⟨.polynomial 44, [61, 12, 16], ⟨areaIndex (4,6,8), true, (325571/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨areaIndex (2,3,1), true, (486251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 68, 34, 9, 89, 70, 65], ⟨areaIndex (4,7,8), true, (4899/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [40, 12, 87, 26, 31, 70, 34], ⟨areaIndex (5,1,6), true, (67569/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,1,6), true, (67569/250000)⟩, ⟨areaIndex (4,7,8), true, (4899/31250)⟩, ⟨areaIndex (2,3,1), true, (486251/1000000)⟩, ⟨areaIndex (4,6,8), true, (325571/1000000)⟩, ⟨areaIndex (3,1,7), true, (301559/1000000)⟩, ⟨areaIndex (3,5,6), true, (158863/500000)⟩, ⟨areaIndex (2,5,8), true, (701471/1000000)⟩, ⟨areaIndex (2,5,7), true, (152029/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [57, 3, 87, 17, 57], ⟨areaIndex (0,4,6), false, (167209/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 35, 10, 37, 103, 86, 85], ⟨areaIndex (2,3,7), true, (143781/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [56, 72, 9, 0, 63, 14], ⟨areaIndex (0,2,7), false, (466141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [57, 73, 10, 1, 57], ⟨areaIndex (2,3,7), false, (355931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,5, false⟩, [58, 74, 11, 2, 58], ⟨areaIndex (2,5,7), false, (372427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [59, 75, 12, 3, 89, 56], ⟨areaIndex (2,7,8), false, (35919/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [60, 76, 13, 4, 8, 55], ⟨areaIndex (3,1,7), false, (70851/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,8, true⟩, [61, 77, 14, 5, 13, 45], ⟨areaIndex (5,7,8), true, (133153/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,7,8), true, (133153/1000000)⟩, ⟨areaIndex (3,1,7), false, (70851/200000)⟩, ⟨areaIndex (2,7,8), false, (35919/100000)⟩, ⟨areaIndex (2,5,7), false, (372427/1000000)⟩, ⟨areaIndex (2,3,7), false, (355931/1000000)⟩, ⟨areaIndex (0,2,7), false, (466141/1000000)⟩, ⟨areaIndex (2,3,7), true, (143781/500000)⟩, ⟨areaIndex (0,4,6), false, (167209/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,7,5), 6, 3,7, true⟩, [3, 22, 84, 87, 4, 78], ⟨areaIndex (3,6,7), false, (154947/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 7,8, false⟩, [4, 23, 85, 88, 3, 1], ⟨areaIndex (6,7,8), false, (146551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [59, 10, 79, 15, 95, 12], ⟨areaIndex (2,3,6), true, (2499/10000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,5, true⟩, [21, 31, 12, 76, 104, 39, 101], ⟨areaIndex (0,5,7), true, (304667/1000000)⟩⟩, ⟨.polynomial 46, [9, 100, 88], ⟨areaIndex (0,2,6), false, (280141/1000000)⟩⟩, ⟨.polynomial 0, [24, 1, 83], ⟨areaIndex (0,3,5), true, (717249/1000000)⟩⟩, ⟨.polynomial 47, [68, 3, 93], ⟨areaIndex (3,5,6), false, (410089/1000000)⟩⟩, ⟨.polynomial 48, [117, 47, 114, 1, 27], ⟨areaIndex (0,3,1), true, (62293/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,1), true, (62293/500000)⟩, ⟨areaIndex (3,5,6), false, (410089/1000000)⟩, ⟨areaIndex (0,3,5), true, (717249/1000000)⟩, ⟨areaIndex (0,2,6), false, (280141/1000000)⟩, ⟨areaIndex (0,5,7), true, (304667/1000000)⟩, ⟨areaIndex (2,3,6), true, (2499/10000)⟩, ⟨areaIndex (6,7,8), false, (146551/1000000)⟩, ⟨areaIndex (3,6,7), false, (154947/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 49, [0, 29, 27, 85, 9], ⟨areaIndex (0,3,6), true, (121411/1000000)⟩⟩, ⟨.polynomial 10, [102, 21, 19, 87, 13], ⟨areaIndex (3,5,1), true, (143007/200000)⟩⟩, ⟨.polynomial 50, [117, 0, 50, 20, 70], ⟨areaIndex (0,3,1), true, (1417/10000)⟩⟩, ⟨.polynomial 51, [2, 95, 107, 8, 10], ⟨areaIndex (0,2,6), true, (111431/500000)⟩⟩, ⟨.polynomial 52, [108, 21, 29, 85, 10], ⟨areaIndex (0,4,7), true, (69887/250000)⟩⟩, ⟨.polynomial 53, [1, 91, 97, 7, 109, 106, 6], ⟨areaIndex (0,2,7), true, (370583/1000000)⟩⟩, ⟨.polynomial 54, [98, 3, 110, 24, 0, 91, 15], ⟨areaIndex (0,2,6), true, (262137/1000000)⟩⟩, ⟨.polynomial 54, [99, 4, 111, 25, 1, 92, 10], ⟨areaIndex (3,1,7), true, (331489/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,1,7), true, (331489/1000000)⟩, ⟨areaIndex (0,2,6), true, (262137/1000000)⟩, ⟨areaIndex (0,2,7), true, (370583/1000000)⟩, ⟨areaIndex (0,4,7), true, (69887/250000)⟩, ⟨areaIndex (0,2,6), true, (111431/500000)⟩, ⟨areaIndex (0,3,1), true, (1417/10000)⟩, ⟨areaIndex (3,5,1), true, (143007/200000)⟩, ⟨areaIndex (0,3,6), true, (121411/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 54, [11, 17, 100, 5, 112, 26, 93], ⟨areaIndex (0,2,7), false, (439161/1000000)⟩⟩, ⟨.polynomial 30, [24, 18, 90, 6, 4, 94, 113], ⟨areaIndex (3,4,1), false, (170523/200000)⟩⟩, ⟨.polynomial 55, [108, 2, 91, 28, 107, 95, 0], ⟨areaIndex (2,6,7), true, (4967/50000)⟩⟩, ⟨.polynomial 56, [2, 115, 0], ⟨areaIndex (0,2,6), false, (246821/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,6), false, (246821/1000000)⟩, ⟨areaIndex (2,6,7), true, (4967/50000)⟩, ⟨areaIndex (3,4,1), false, (170523/200000)⟩, ⟨areaIndex (0,2,7), false, (439161/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hAPR hBEP hBFP hCFP hCFQ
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
  exact false_of_endpoints (index := areaIndex (0,2,6))
    (l := 5) (u := 0) (low := (262137/1000000)) (high := (246821/1000000))
    hstate9 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmpmpp
