module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rmppmm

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

open MixedSigns.AB_RE (base)

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,0) true, Bracket.fact (5,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (1,6,4) true) :: tb0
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
  have hf2 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb3 := (Bracket.fact (3,6,5) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb4 := (Bracket.fact (3,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb5 := (Bracket.fact (7,2,1) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (6,8,5) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,5,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb9 := (Bracket.fact (5,6,0) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,1) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,9,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,0) true) :: tb11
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
  have hf13 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,9,0) true) :: tb13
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
  have hf15 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (0,8,7) true
    change 0 < sarea (W 0) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (0,8,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 4) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hnear hfar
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
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,7), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 0 6 2 3 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 2 1 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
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
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 62, 39], ⟨areaIndex (0,5,6), false, (63/125)⟩⟩, ⟨.polynomial 1, [65, 60, 63, 61, 17], ⟨areaIndex (0,5,6), true, (75469/500000)⟩⟩, ⟨.polynomial 2, [67, 56, 63, 62, 16], ⟨areaIndex (0,3,9), true, (3269/15625)⟩⟩, ⟨.polynomial 3, [65, 0, 64, 62, 19], ⟨areaIndex (0,6,9), true, (104761/1000000)⟩⟩, ⟨.polynomial 4, [64, 57, 63, 59, 3], ⟨areaIndex (0,3,1), true, (3819/40000)⟩⟩, ⟨.polynomial 5, [52, 34, 50, 37, 14], ⟨areaIndex (3,1,8), true, (99119/1000000)⟩⟩, ⟨.polynomial 6, [53, 23, 42, 34, 10], ⟨areaIndex (3,1,9), true, (85997/500000)⟩⟩, ⟨.polynomial 7, [47, 66, 45, 67, 46, 2, 23], ⟨areaIndex (5,1,6), true, (6857/40000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,1,6), true, (6857/40000)⟩, ⟨areaIndex (3,1,9), true, (85997/500000)⟩, ⟨areaIndex (3,1,8), true, (99119/1000000)⟩, ⟨areaIndex (0,3,1), true, (3819/40000)⟩, ⟨areaIndex (0,6,9), true, (104761/1000000)⟩, ⟨areaIndex (0,3,9), true, (3269/15625)⟩, ⟨areaIndex (0,5,6), true, (75469/500000)⟩, ⟨areaIndex (0,5,6), false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 66, 43, 3, 45, 67, 24], ⟨areaIndex (1,6,7), true, (10031/100000)⟩⟩, ⟨.polynomial 9, [47, 6, 42, 4, 45, 68, 25], ⟨areaIndex (1,6,9), true, (125247/1000000)⟩⟩, ⟨.polynomial 10, [5, 52, 63, 58, 69, 53, 25], ⟨areaIndex (3,1,6), true, (26919/250000)⟩⟩, ⟨.polynomial 11, [76, 32, 71, 52, 75, 41, 19], ⟨areaIndex (0,4,7), true, (15167/125000)⟩⟩, ⟨.polynomial 12, [74, 10, 51], ⟨areaIndex (0,2,5), true, (168469/500000)⟩⟩, ⟨.polynomial 13, [75, 9, 46], ⟨areaIndex (0,2,9), true, (290761/1000000)⟩⟩, ⟨.polynomial 14, [60, 52, 3], ⟨areaIndex (2,3,1), true, (73419/250000)⟩⟩, ⟨.polynomial 15, [54, 53, 7], ⟨areaIndex (2,5,1), true, (14297/40000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,1), true, (14297/40000)⟩, ⟨areaIndex (2,3,1), true, (73419/250000)⟩, ⟨areaIndex (0,2,9), true, (290761/1000000)⟩, ⟨areaIndex (0,2,5), true, (168469/500000)⟩, ⟨areaIndex (0,4,7), true, (15167/125000)⟩, ⟨areaIndex (3,1,6), true, (26919/250000)⟩, ⟨areaIndex (1,6,9), true, (125247/1000000)⟩, ⟨areaIndex (1,6,7), true, (10031/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 51, 7], ⟨areaIndex (2,1,7), true, (28631/100000)⟩⟩, ⟨.polynomial 17, [55, 50, 7], ⟨areaIndex (2,1,9), true, (311247/1000000)⟩⟩, ⟨.polynomial 18, [61, 21], ⟨areaIndex (2,4,9), true, (185623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [35, 65, 78, 81, 6, 79], ⟨areaIndex (0,5,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [36, 66, 79, 82, 6, 17], ⟨areaIndex (0,6,9), true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, true⟩, [37, 67, 80, 83, 32, 30], ⟨areaIndex (3,4,6), false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [38, 68, 81, 84, 78, 65, 54], ⟨areaIndex (4,1,6), true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [39, 69, 82, 85, 78, 7, 51], ⟨areaIndex (5,1,6), true, (44171/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,1,6), true, (44171/200000)⟩, ⟨areaIndex (4,1,6), true, (23523/100000)⟩, ⟨areaIndex (3,4,6), false, (124149/200000)⟩, ⟨areaIndex (0,6,9), true, (26821/250000)⟩, ⟨areaIndex (0,5,6), true, (163371/1000000)⟩, ⟨areaIndex (2,4,9), true, (185623/1000000)⟩, ⟨areaIndex (2,1,9), true, (311247/1000000)⟩, ⟨areaIndex (2,1,7), true, (28631/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [40, 70, 83, 86, 76, 7, 50], ⟨areaIndex (1,6,7), true, (1681/12500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [41, 71, 84, 87, 76, 7, 18], ⟨areaIndex (1,6,9), true, (156781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, false⟩, [39, 60, 76, 88, 36, 31], ⟨areaIndex (4,6,8), false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [39, 60, 6, 89, 15, 68, 45], ⟨areaIndex (4,6,7), true, (48789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [38, 47, 77, 16, 93, 76, 73], ⟨areaIndex (2,3,7), true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [39, 48, 78, 17, 88, 60, 54], ⟨areaIndex (3,6,7), true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [33, 4, 63, 68, 44, 85, 84], ⟨areaIndex (0,5,6), false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [34, 5, 64, 69, 74, 12], ⟨areaIndex (2,4,6), true, (98567/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,4,6), true, (98567/1000000)⟩, ⟨areaIndex (0,5,6), false, (436973/1000000)⟩, ⟨areaIndex (3,6,7), true, (28993/250000)⟩, ⟨areaIndex (2,3,7), true, (2171/15625)⟩, ⟨areaIndex (4,6,7), true, (48789/500000)⟩, ⟨areaIndex (4,6,8), false, (308149/500000)⟩, ⟨areaIndex (1,6,9), true, (156781/1000000)⟩, ⟨areaIndex (1,6,7), true, (1681/12500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [35, 6, 65, 70, 77, 26, 55], ⟨areaIndex (3,6,8), true, (23497/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [11, 5, 3, 63, 28, 89, 86], ⟨areaIndex (0,1,7), true, (93389/1000000)⟩⟩, ⟨.polynomial 0, [96, 14, 73], ⟨areaIndex (0,2,5), true, (349371/1000000)⟩⟩, ⟨.polynomial 19, [97, 14, 68], ⟨areaIndex (0,2,9), true, (73321/250000)⟩⟩, ⟨.polynomial 20, [7, 77, 66], ⟨areaIndex (2,3,4), true, (20309/62500)⟩⟩, ⟨.polynomial 21, [5, 75, 14], ⟨areaIndex (2,4,1), true, (426797/1000000)⟩⟩, ⟨.polynomial 22, [77, 76, 14], ⟨areaIndex (2,5,1), true, (81371/200000)⟩⟩, ⟨.polynomial 23, [77, 74, 14], ⟨areaIndex (2,1,7), true, (2003/6250)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,7), true, (2003/6250)⟩, ⟨areaIndex (2,5,1), true, (81371/200000)⟩, ⟨areaIndex (2,4,1), true, (426797/1000000)⟩, ⟨areaIndex (2,3,4), true, (20309/62500)⟩, ⟨areaIndex (0,2,9), true, (73321/250000)⟩, ⟨areaIndex (0,2,5), true, (349371/1000000)⟩, ⟨areaIndex (0,1,7), true, (93389/1000000)⟩, ⟨areaIndex (3,6,8), true, (23497/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [78, 73, 14], ⟨areaIndex (2,1,9), true, (342781/1000000)⟩⟩, ⟨.polynomial 25, [71, 11, 13], ⟨areaIndex (3,4,6), true, (6131/20000)⟩⟩, ⟨.polynomial 1, [7, 101, 104, 102, 58], ⟨areaIndex (0,5,6), true, (166039/1000000)⟩⟩, ⟨.polynomial 2, [108, 97, 7, 103, 57], ⟨areaIndex (0,3,9), true, (109001/500000)⟩⟩, ⟨.polynomial 3, [106, 0, 8, 103, 60], ⟨areaIndex (0,6,9), true, (109711/1000000)⟩⟩, ⟨.polynomial 4, [105, 98, 104, 100, 14], ⟨areaIndex (0,3,1), true, (2753/25000)⟩⟩, ⟨.polynomial 26, [8, 79, 27, 84, 49], ⟨areaIndex (2,4,6), true, (12369/125000)⟩⟩, ⟨.polynomial 5, [32, 76, 92, 79, 56], ⟨areaIndex (3,1,8), true, (101187/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,1,8), true, (101187/1000000)⟩, ⟨areaIndex (2,4,6), true, (12369/125000)⟩, ⟨areaIndex (0,3,1), true, (2753/25000)⟩, ⟨areaIndex (0,6,9), true, (109711/1000000)⟩, ⟨areaIndex (0,3,9), true, (109001/500000)⟩, ⟨areaIndex (0,5,6), true, (166039/1000000)⟩, ⟨areaIndex (3,4,6), true, (6131/20000)⟩, ⟨areaIndex (2,1,9), true, (342781/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [33, 65, 7, 76, 52], ⟨areaIndex (3,1,9), true, (205871/1000000)⟩⟩, ⟨.polynomial 11, [114, 70, 109, 90, 14, 79, 57], ⟨areaIndex (0,4,7), true, (130027/1000000)⟩⟩, ⟨.polynomial 27, [78, 91, 11, 80, 35, 71, 58], ⟨areaIndex (4,1,7), true, (6947/50000)⟩⟩, ⟨.polynomial 12, [113, 8, 90], ⟨areaIndex (0,2,5), true, (352039/1000000)⟩⟩, ⟨.polynomial 13, [114, 7, 85], ⟨areaIndex (0,2,9), true, (295711/1000000)⟩⟩, ⟨.polynomial 28, [6, 91, 30], ⟨areaIndex (2,4,1), true, (213591/500000)⟩⟩, ⟨.polynomial 18, [0, 57], ⟨areaIndex (2,4,9), true, (186831/1000000)⟩⟩, ⟨.polynomial 29, [18], ⟨areaIndex (2,3,1), true, (20309/62500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,1), true, (20309/62500)⟩, ⟨areaIndex (2,4,9), true, (186831/1000000)⟩, ⟨areaIndex (2,4,1), true, (213591/500000)⟩, ⟨areaIndex (0,2,9), true, (295711/1000000)⟩, ⟨areaIndex (0,2,5), true, (352039/1000000)⟩, ⟨areaIndex (4,1,7), true, (6947/50000)⟩, ⟨areaIndex (0,4,7), true, (130027/1000000)⟩, ⟨areaIndex (3,1,9), true, (205871/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [72, 102, 115, 118, 4, 116], ⟨areaIndex (0,5,6), true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [73, 103, 116, 119, 4, 13], ⟨areaIndex (0,6,9), true, (13779/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [74, 104, 117, 120, 114, 4, 90], ⟨areaIndex (4,1,6), true, (14739/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [75, 105, 118, 121, 114, 20, 87], ⟨areaIndex (5,1,6), true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [76, 106, 119, 122, 26, 20, 86], ⟨areaIndex (1,6,7), true, (28379/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [77, 107, 120, 123, 112, 20, 12], ⟨areaIndex (1,6,9), true, (170817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [72, 81, 111, 12, 127, 25, 107], ⟨areaIndex (2,3,7), true, (144619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [73, 82, 112, 13, 122, 21, 30], ⟨areaIndex (3,6,7), true, (23909/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,7), true, (23909/200000)⟩, ⟨areaIndex (2,3,7), true, (144619/1000000)⟩, ⟨areaIndex (1,6,9), true, (170817/1000000)⟩, ⟨areaIndex (1,6,7), true, (28379/200000)⟩, ⟨areaIndex (5,1,6), true, (115731/500000)⟩, ⟨areaIndex (4,1,6), true, (14739/62500)⟩, ⟨areaIndex (0,6,9), true, (13779/125000)⟩, ⟨areaIndex (0,5,6), true, (166611/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [67, 2, 97, 102, 10, 9], ⟨areaIndex (2,4,6), true, (99209/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [68, 3, 98, 103, 110, 17, 88], ⟨areaIndex (3,6,8), true, (47161/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [69, 4, 99, 104, 107, 15, 84], ⟨areaIndex (4,6,7), true, (50211/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [45, 0, 3, 97, 21, 123, 120], ⟨areaIndex (0,1,7), true, (95769/1000000)⟩⟩, ⟨.polynomial 0, [130, 11, 107], ⟨areaIndex (0,2,5), true, (352611/1000000)⟩⟩, ⟨.polynomial 19, [131, 11, 102], ⟨areaIndex (0,2,9), true, (37029/125000)⟩⟩, ⟨.polynomial 20, [7, 111, 100], ⟨areaIndex (2,3,4), true, (330619/1000000)⟩⟩, ⟨.polynomial 21, [6, 109, 12], ⟨areaIndex (2,4,1), true, (428033/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,1), true, (428033/1000000)⟩, ⟨areaIndex (2,3,4), true, (330619/1000000)⟩, ⟨areaIndex (0,2,9), true, (37029/125000)⟩, ⟨areaIndex (0,2,5), true, (352611/1000000)⟩, ⟨areaIndex (0,1,7), true, (95769/1000000)⟩, ⟨areaIndex (4,6,7), true, (50211/500000)⟩, ⟨areaIndex (3,6,8), true, (47161/500000)⟩, ⟨areaIndex (2,4,6), true, (99209/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [111, 110, 12], ⟨areaIndex (2,5,1), true, (208731/500000)⟩⟩, ⟨.polynomial 23, [111, 108, 12], ⟨areaIndex (2,1,7), true, (65579/200000)⟩⟩, ⟨.polynomial 24, [112, 107, 12], ⟨areaIndex (2,1,9), true, (356817/1000000)⟩⟩, ⟨.polynomial 25, [105, 11, 8], ⟨areaIndex (3,4,6), true, (312967/1000000)⟩⟩, ⟨.polynomial 1, [7, 135, 138, 136, 92], ⟨areaIndex (0,5,6), true, (83367/500000)⟩⟩, ⟨.polynomial 30, [142, 22, 7, 6, 92], ⟨areaIndex (2,3,9), true, (108743/500000)⟩⟩, ⟨.polynomial 26, [6, 111, 23, 116, 81], ⟨areaIndex (2,4,6), true, (99347/1000000)⟩⟩, ⟨.polynomial 5, [23, 108, 124, 111, 88], ⟨areaIndex (3,1,8), true, (105593/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,8), true, (105593/1000000)⟩, ⟨areaIndex (2,4,6), true, (99347/1000000)⟩, ⟨areaIndex (2,3,9), true, (108743/500000)⟩, ⟨areaIndex (0,5,6), true, (83367/500000)⟩, ⟨areaIndex (3,4,6), true, (312967/1000000)⟩, ⟨areaIndex (2,1,9), true, (356817/1000000)⟩, ⟨areaIndex (2,1,7), true, (65579/200000)⟩, ⟨areaIndex (2,5,1), true, (208731/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [24, 97, 5, 108, 84], ⟨areaIndex (3,1,9), true, (216433/1000000)⟩⟩, ⟨.polynomial 31, [0, 143, 6, 140, 3, 134, 88], ⟨areaIndex (0,6,9), true, (111423/1000000)⟩⟩, ⟨.polynomial 32, [142, 7, 109, 145, 136, 26, 86], ⟨areaIndex (0,3,9), true, (113369/500000)⟩⟩, ⟨.polynomial 11, [148, 104, 143, 124, 14, 113, 91], ⟨areaIndex (0,4,7), true, (130427/1000000)⟩⟩, ⟨.polynomial 27, [112, 125, 11, 114, 28, 105, 92], ⟨areaIndex (4,1,7), true, (9007/62500)⟩⟩, ⟨.polynomial 12, [147, 8, 124], ⟨areaIndex (0,2,5), true, (176367/500000)⟩⟩, ⟨.polynomial 13, [148, 4, 119], ⟨areaIndex (0,2,9), true, (297423/1000000)⟩⟩, ⟨.polynomial 28, [8, 125, 28], ⟨areaIndex (2,4,1), true, (428171/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,1), true, (428171/1000000)⟩, ⟨areaIndex (0,2,9), true, (297423/1000000)⟩, ⟨areaIndex (0,2,5), true, (176367/500000)⟩, ⟨areaIndex (4,1,7), true, (9007/62500)⟩, ⟨areaIndex (0,4,7), true, (130427/1000000)⟩, ⟨areaIndex (0,3,9), true, (113369/500000)⟩, ⟨areaIndex (0,6,9), true, (111423/1000000)⟩, ⟨areaIndex (3,1,9), true, (216433/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [0, 91], ⟨areaIndex (2,4,9), true, (2926/15625)⟩⟩, ⟨.polynomial 29, [18], ⟨areaIndex (2,3,1), true, (330619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [106, 136, 149, 152, 4, 150], ⟨areaIndex (0,5,6), true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [107, 137, 150, 153, 4, 8], ⟨areaIndex (0,6,9), true, (56237/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [108, 138, 151, 154, 148, 4, 124], ⟨areaIndex (4,1,6), true, (59009/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [109, 139, 152, 155, 148, 20, 121], ⟨areaIndex (5,1,6), true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [110, 140, 153, 156, 26, 20, 120], ⟨areaIndex (1,6,7), true, (143997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [111, 141, 154, 157, 146, 20, 14], ⟨areaIndex (1,6,9), true, (35219/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,9), true, (35219/200000)⟩, ⟨areaIndex (1,6,7), true, (143997/1000000)⟩, ⟨areaIndex (5,1,6), true, (116869/500000)⟩, ⟨areaIndex (4,1,6), true, (59009/250000)⟩, ⟨areaIndex (0,6,9), true, (56237/500000)⟩, ⟨areaIndex (0,5,6), true, (4169/25000)⟩, ⟨areaIndex (2,3,1), true, (330619/1000000)⟩, ⟨areaIndex (2,4,9), true, (2926/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [106, 115, 145, 12, 161, 25, 141], ⟨areaIndex (2,3,7), true, (3633/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [107, 116, 146, 13, 156, 21, 31], ⟨areaIndex (3,6,7), true, (30099/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [101, 2, 131, 136, 10, 9], ⟨areaIndex (2,4,6), true, (99439/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [102, 3, 132, 137, 144, 19, 122], ⟨areaIndex (3,6,8), true, (47517/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [103, 4, 133, 138, 141, 15, 118], ⟨areaIndex (4,6,7), true, (50629/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [79, 0, 3, 131, 55, 157, 154], ⟨areaIndex (0,1,7), true, (5987/62500)⟩⟩, ⟨.polynomial 0, [164, 11, 141], ⟨areaIndex (0,2,5), true, (8819/25000)⟩⟩, ⟨.polynomial 19, [165, 11, 136], ⟨areaIndex (0,2,9), true, (149237/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,9), true, (149237/500000)⟩, ⟨areaIndex (0,2,5), true, (8819/25000)⟩, ⟨areaIndex (0,1,7), true, (5987/62500)⟩, ⟨areaIndex (4,6,7), true, (50629/500000)⟩, ⟨areaIndex (3,6,8), true, (47517/500000)⟩, ⟨areaIndex (2,4,6), true, (99439/1000000)⟩, ⟨areaIndex (3,6,7), true, (30099/250000)⟩, ⟨areaIndex (2,3,7), true, (3633/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [7, 145, 134], ⟨areaIndex (2,3,4), true, (8283/25000)⟩⟩, ⟨.polynomial 21, [6, 143, 12], ⟨areaIndex (2,4,1), true, (17139/40000)⟩⟩, ⟨.polynomial 22, [145, 144, 12], ⟨areaIndex (2,5,1), true, (209869/500000)⟩⟩, ⟨.polynomial 23, [145, 142, 12], ⟨areaIndex (2,1,7), true, (329997/1000000)⟩⟩, ⟨.polynomial 24, [146, 141, 12], ⟨areaIndex (2,1,9), true, (72419/200000)⟩⟩, ⟨.polynomial 25, [139, 11, 8], ⟨areaIndex (3,4,6), true, (157327/500000)⟩⟩, ⟨.polynomial 1, [7, 169, 172, 170, 126], ⟨areaIndex (0,5,6), true, (83383/500000)⟩⟩, ⟨.polynomial 30, [176, 22, 7, 6, 126], ⟨areaIndex (2,3,9), true, (219039/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,3,9), true, (219039/1000000)⟩, ⟨areaIndex (0,5,6), true, (83383/500000)⟩, ⟨areaIndex (3,4,6), true, (157327/500000)⟩, ⟨areaIndex (2,1,9), true, (72419/200000)⟩, ⟨areaIndex (2,1,7), true, (329997/1000000)⟩, ⟨areaIndex (2,5,1), true, (209869/500000)⟩, ⟨areaIndex (2,4,1), true, (17139/40000)⟩, ⟨areaIndex (2,3,4), true, (8283/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [6, 145, 23, 150, 115], ⟨areaIndex (2,4,6), true, (3109/31250)⟩⟩, ⟨.polynomial 5, [23, 142, 158, 145, 122], ⟨areaIndex (3,1,8), true, (106393/1000000)⟩⟩, ⟨.polynomial 6, [24, 131, 5, 142, 118], ⟨areaIndex (3,1,9), true, (219731/1000000)⟩⟩, ⟨.polynomial 31, [0, 177, 6, 174, 3, 168, 122], ⟨areaIndex (0,6,9), true, (2257/20000)⟩⟩, ⟨.polynomial 32, [176, 7, 143, 179, 170, 26, 120], ⟨areaIndex (0,3,9), true, (57509/250000)⟩⟩, ⟨.polynomial 11, [182, 138, 177, 158, 14, 147, 125], ⟨areaIndex (0,4,7), true, (65223/500000)⟩⟩, ⟨.polynomial 27, [146, 159, 11, 148, 28, 139, 126], ⟨areaIndex (4,1,7), true, (72547/500000)⟩⟩, ⟨.polynomial 12, [181, 8, 158], ⟨areaIndex (0,2,5), true, (176383/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,5), true, (176383/500000)⟩, ⟨areaIndex (4,1,7), true, (72547/500000)⟩, ⟨areaIndex (0,4,7), true, (65223/500000)⟩, ⟨areaIndex (0,3,9), true, (57509/250000)⟩, ⟨areaIndex (0,6,9), true, (2257/20000)⟩, ⟨areaIndex (3,1,9), true, (219731/1000000)⟩, ⟨areaIndex (3,1,8), true, (106393/1000000)⟩, ⟨areaIndex (2,4,6), true, (3109/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [182, 4, 153], ⟨areaIndex (0,2,9), true, (5977/20000)⟩⟩, ⟨.polynomial 28, [8, 159, 28], ⟨areaIndex (2,4,1), true, (107131/250000)⟩⟩, ⟨.polynomial 18, [0, 125], ⟨areaIndex (2,4,9), true, (93709/500000)⟩⟩, ⟨.polynomial 29, [18], ⟨areaIndex (2,3,1), true, (8283/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [140, 170, 183, 186, 4, 184], ⟨areaIndex (0,5,6), true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [141, 171, 184, 187, 4, 8], ⟨areaIndex (0,6,9), true, (113487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [142, 172, 185, 188, 182, 4, 158], ⟨areaIndex (4,1,6), true, (236111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [143, 173, 186, 189, 182, 20, 155], ⟨areaIndex (5,1,6), true, (117113/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,1,6), true, (117113/500000)⟩, ⟨areaIndex (4,1,6), true, (236111/1000000)⟩, ⟨areaIndex (0,6,9), true, (113487/1000000)⟩, ⟨areaIndex (0,5,6), true, (166767/1000000)⟩, ⟨areaIndex (2,3,1), true, (8283/25000)⟩, ⟨areaIndex (2,4,9), true, (93709/500000)⟩, ⟨areaIndex (2,4,1), true, (107131/250000)⟩, ⟨areaIndex (0,2,9), true, (5977/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [144, 174, 187, 190, 26, 20, 154], ⟨areaIndex (1,6,7), true, (144453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [145, 175, 188, 191, 180, 20, 14], ⟨areaIndex (1,6,9), true, (11121/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [140, 149, 179, 12, 195, 25, 175], ⟨areaIndex (2,3,7), true, (72703/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [141, 150, 180, 13, 190, 21, 31], ⟨areaIndex (3,6,7), true, (15091/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [135, 2, 165, 170, 10, 9], ⟨areaIndex (2,4,6), true, (99521/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [136, 3, 166, 171, 178, 19, 156], ⟨areaIndex (3,6,8), true, (95163/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [137, 4, 167, 172, 175, 15, 152], ⟨areaIndex (4,6,7), true, (101417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [113, 0, 3, 165, 89, 191, 188], ⟨areaIndex (0,1,7), true, (95797/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,7), true, (95797/1000000)⟩, ⟨areaIndex (4,6,7), true, (101417/1000000)⟩, ⟨areaIndex (3,6,8), true, (95163/1000000)⟩, ⟨areaIndex (2,4,6), true, (99521/1000000)⟩, ⟨areaIndex (3,6,7), true, (15091/125000)⟩, ⟨areaIndex (2,3,7), true, (72703/500000)⟩, ⟨areaIndex (1,6,9), true, (11121/62500)⟩, ⟨areaIndex (1,6,7), true, (144453/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 0, [198, 11, 175], ⟨areaIndex (0,2,5), true, (352767/1000000)⟩⟩, ⟨.polynomial 19, [199, 11, 170], ⟨areaIndex (0,2,9), true, (299487/1000000)⟩⟩, ⟨.polynomial 20, [7, 179, 168], ⟨areaIndex (2,3,4), true, (165703/500000)⟩⟩, ⟨.polynomial 21, [6, 177, 12], ⟨areaIndex (2,4,1), true, (53579/125000)⟩⟩, ⟨.polynomial 22, [179, 178, 12], ⟨areaIndex (2,5,1), true, (210113/500000)⟩⟩, ⟨.polynomial 23, [179, 176, 12], ⟨areaIndex (2,1,7), true, (330453/1000000)⟩⟩, ⟨.polynomial 24, [180, 175, 12], ⟨areaIndex (2,1,9), true, (11373/31250)⟩⟩, ⟨.polynomial 25, [173, 11, 8], ⟨areaIndex (3,4,6), true, (63029/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,6), true, (63029/200000)⟩, ⟨areaIndex (2,1,9), true, (11373/31250)⟩, ⟨areaIndex (2,1,7), true, (330453/1000000)⟩, ⟨areaIndex (2,5,1), true, (210113/500000)⟩, ⟨areaIndex (2,4,1), true, (53579/125000)⟩, ⟨areaIndex (2,3,4), true, (165703/500000)⟩, ⟨areaIndex (0,2,9), true, (299487/1000000)⟩, ⟨areaIndex (0,2,5), true, (352767/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 3, [206, 27, 6, 203, 160], ⟨areaIndex (0,6,9), true, (14203/125000)⟩⟩, ⟨.polynomial 26, [5, 178, 22, 183, 148], ⟨areaIndex (2,4,6), true, (49769/500000)⟩⟩, ⟨.polynomial 5, [22, 175, 191, 178, 155], ⟨areaIndex (3,1,8), true, (26623/250000)⟩⟩, ⟨.polynomial 6, [23, 164, 4, 175, 151], ⟨areaIndex (3,1,9), true, (11037/50000)⟩⟩, ⟨.polynomial 32, [208, 5, 175, 211, 202, 24, 152], ⟨areaIndex (0,3,9), true, (57761/250000)⟩⟩, ⟨.polynomial 11, [214, 170, 209, 190, 12, 179, 157], ⟨areaIndex (0,4,7), true, (130447/1000000)⟩⟩, ⟨.polynomial 27, [178, 191, 9, 180, 26, 171, 158], ⟨areaIndex (4,1,7), true, (3631/25000)⟩⟩, ⟨.polynomial 13, [213, 6, 184], ⟨areaIndex (0,2,9), true, (37453/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,2,9), true, (37453/125000)⟩, ⟨areaIndex (4,1,7), true, (3631/25000)⟩, ⟨areaIndex (0,4,7), true, (130447/1000000)⟩, ⟨areaIndex (0,3,9), true, (57761/250000)⟩, ⟨areaIndex (3,1,9), true, (11037/50000)⟩, ⟨areaIndex (3,1,8), true, (26623/250000)⟩, ⟨areaIndex (2,4,6), true, (49769/500000)⟩, ⟨areaIndex (0,6,9), true, (14203/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [2, 201, 171], ⟨areaIndex (0,4,8), true, (316447/1000000)⟩⟩, ⟨.polynomial 28, [7, 191, 26], ⟨areaIndex (2,4,1), true, (428649/1000000)⟩⟩, ⟨.polynomial 18, [0, 157], ⟨areaIndex (2,4,9), true, (187473/1000000)⟩⟩, ⟨.polynomial 29, [16], ⟨areaIndex (2,3,1), true, (165703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [172, 202, 215, 218, 4, 7], ⟨areaIndex (0,6,9), true, (11387/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [173, 203, 216, 219, 213, 3, 189], ⟨areaIndex (4,1,6), true, (118069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [174, 204, 217, 220, 213, 17, 186], ⟨areaIndex (5,1,6), true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [175, 205, 218, 221, 23, 17, 185], ⟨areaIndex (1,6,7), true, (18069/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (18069/125000)⟩, ⟨areaIndex (5,1,6), true, (234331/1000000)⟩, ⟨areaIndex (4,1,6), true, (118069/500000)⟩, ⟨areaIndex (0,6,9), true, (11387/100000)⟩, ⟨areaIndex (2,3,1), true, (165703/500000)⟩, ⟨areaIndex (2,4,9), true, (187473/1000000)⟩, ⟨areaIndex (2,4,1), true, (428649/1000000)⟩, ⟨areaIndex (0,4,8), true, (316447/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [176, 206, 219, 222, 211, 17, 12], ⟨areaIndex (1,6,9), true, (178547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [171, 180, 210, 11, 226, 22, 206], ⟨areaIndex (2,3,7), true, (145417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [172, 181, 211, 12, 221, 18, 28], ⟨areaIndex (3,6,7), true, (120811/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [166, 2, 196, 201, 9, 8], ⟨areaIndex (2,4,6), true, (1991/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [167, 3, 197, 202, 209, 17, 187], ⟨areaIndex (3,6,8), true, (95179/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [168, 4, 198, 203, 206, 14, 183], ⟨areaIndex (4,6,7), true, (317/3125)⟩⟩, ⟨.polynomial 19, [228, 9, 199], ⟨areaIndex (0,2,9), true, (29987/100000)⟩⟩, ⟨.polynomial 20, [5, 208, 197], ⟨areaIndex (2,3,4), true, (331417/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,4), true, (331417/1000000)⟩, ⟨areaIndex (0,2,9), true, (29987/100000)⟩, ⟨areaIndex (4,6,7), true, (317/3125)⟩, ⟨areaIndex (3,6,8), true, (95179/1000000)⟩, ⟨areaIndex (2,4,6), true, (1991/20000)⟩, ⟨areaIndex (3,6,7), true, (120811/1000000)⟩, ⟨areaIndex (2,3,7), true, (145417/1000000)⟩, ⟨areaIndex (1,6,9), true, (178547/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [4, 206, 10], ⟨areaIndex (2,4,1), true, (26793/62500)⟩⟩, ⟨.polynomial 22, [208, 207, 10], ⟨areaIndex (2,5,1), true, (420331/1000000)⟩⟩, ⟨.polynomial 23, [208, 205, 10], ⟨areaIndex (2,1,7), true, (41319/125000)⟩⟩, ⟨.polynomial 24, [209, 204, 10], ⟨areaIndex (2,1,9), true, (364547/1000000)⟩⟩, ⟨.polynomial 25, [202, 9, 6], ⟨areaIndex (3,4,6), true, (315251/1000000)⟩⟩, ⟨.polynomial 3, [235, 24, 6, 232, 189], ⟨areaIndex (0,6,9), true, (113923/1000000)⟩⟩, ⟨.polynomial 26, [5, 207, 19, 212, 177], ⟨areaIndex (2,4,6), true, (24889/250000)⟩⟩, ⟨.polynomial 5, [19, 204, 220, 207, 184], ⟨areaIndex (3,1,8), true, (13313/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,1,8), true, (13313/125000)⟩, ⟨areaIndex (2,4,6), true, (24889/250000)⟩, ⟨areaIndex (0,6,9), true, (113923/1000000)⟩, ⟨areaIndex (3,4,6), true, (315251/1000000)⟩, ⟨areaIndex (2,1,9), true, (364547/1000000)⟩, ⟨areaIndex (2,1,7), true, (41319/125000)⟩, ⟨areaIndex (2,5,1), true, (420331/1000000)⟩, ⟨areaIndex (2,4,1), true, (26793/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [20, 193, 4, 204, 180], ⟨areaIndex (3,1,9), true, (110529/500000)⟩⟩, ⟨.polynomial 34, [9, 230, 209, 239, 8, 236, 184], ⟨areaIndex (0,4,6), true, (2608/15625)⟩⟩, ⟨.polynomial 32, [238, 6, 205, 241, 232, 22, 182], ⟨areaIndex (0,3,9), true, (231363/1000000)⟩⟩, ⟨.polynomial 27, [207, 220, 9, 209, 23, 200, 187], ⟨areaIndex (4,1,7), true, (9079/62500)⟩⟩, ⟨.polynomial 13, [242, 6, 213], ⟨areaIndex (0,2,9), true, (299923/1000000)⟩⟩, ⟨.polynomial 28, [6, 219, 23], ⟨areaIndex (2,4,1), true, (214347/500000)⟩⟩, ⟨.polynomial 18, [0, 185], ⟨areaIndex (2,4,9), true, (187493/1000000)⟩⟩, ⟨.polynomial 29, [15], ⟨areaIndex (2,3,1), true, (331417/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,1), true, (331417/1000000)⟩, ⟨areaIndex (2,4,9), true, (187493/1000000)⟩, ⟨areaIndex (2,4,1), true, (214347/500000)⟩, ⟨areaIndex (0,2,9), true, (299923/1000000)⟩, ⟨areaIndex (4,1,7), true, (9079/62500)⟩, ⟨areaIndex (0,3,9), true, (231363/1000000)⟩, ⟨areaIndex (0,4,6), true, (2608/15625)⟩, ⟨areaIndex (3,1,9), true, (110529/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [200, 230, 243, 246, 3, 5], ⟨areaIndex (0,6,9), true, (57001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [201, 231, 244, 247, 241, 3, 217], ⟨areaIndex (4,1,6), true, (59037/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [202, 232, 245, 248, 241, 16, 214], ⟨areaIndex (5,1,6), true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [203, 233, 246, 249, 51, 16, 213], ⟨areaIndex (1,6,7), true, (144573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [204, 234, 247, 250, 239, 16, 11], ⟨areaIndex (1,6,9), true, (89373/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [199, 208, 238, 39, 254, 21, 234], ⟨areaIndex (2,3,7), true, (72709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [200, 209, 239, 40, 249, 17, 25], ⟨areaIndex (3,6,7), true, (120827/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [194, 2, 224, 229, 9, 8], ⟨areaIndex (2,4,6), true, (2489/25000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,6), true, (2489/25000)⟩, ⟨areaIndex (3,6,7), true, (120827/1000000)⟩, ⟨areaIndex (2,3,7), true, (72709/500000)⟩, ⟨areaIndex (1,6,9), true, (89373/500000)⟩, ⟨areaIndex (1,6,7), true, (144573/1000000)⟩, ⟨areaIndex (5,1,6), true, (234353/1000000)⟩, ⟨areaIndex (4,1,6), true, (59037/250000)⟩, ⟨areaIndex (0,6,9), true, (57001/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [195, 3, 225, 230, 237, 16, 215], ⟨areaIndex (3,6,8), true, (95181/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [196, 4, 226, 231, 234, 13, 211], ⟨areaIndex (4,6,7), true, (25361/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [196, 14, 220, 224, 253, 16, 247], ⟨areaIndex (0,6,7), true, (50421/500000)⟩⟩, ⟨.polynomial 35, [257, 17, 3], ⟨areaIndex (0,2,4), true, (22467/62500)⟩⟩, ⟨.polynomial 36, [258, 1, 231], ⟨areaIndex (0,2,7), true, (143421/500000)⟩⟩, ⟨.polynomial 19, [259, 12, 230], ⟨areaIndex (0,2,9), true, (150001/500000)⟩⟩, ⟨.polynomial 20, [8, 239, 228], ⟨areaIndex (2,3,4), true, (165709/500000)⟩⟩, ⟨.polynomial 21, [7, 237, 13], ⟨areaIndex (2,4,1), true, (107177/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,1), true, (107177/250000)⟩, ⟨areaIndex (2,3,4), true, (165709/500000)⟩, ⟨areaIndex (0,2,9), true, (150001/500000)⟩, ⟨areaIndex (0,2,7), true, (143421/500000)⟩, ⟨areaIndex (0,2,4), true, (22467/62500)⟩, ⟨areaIndex (0,6,7), true, (50421/500000)⟩, ⟨areaIndex (4,6,7), true, (25361/250000)⟩, ⟨areaIndex (3,6,8), true, (95181/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [239, 238, 13], ⟨areaIndex (2,5,1), true, (420353/1000000)⟩⟩, ⟨.polynomial 23, [239, 236, 13], ⟨areaIndex (2,1,7), true, (330573/1000000)⟩⟩, ⟨.polynomial 24, [240, 235, 13], ⟨areaIndex (2,1,9), true, (182373/500000)⟩⟩, ⟨.polynomial 25, [233, 12, 9], ⟨areaIndex (3,4,6), true, (315271/1000000)⟩⟩, ⟨.polynomial 3, [266, 25, 6, 263, 220], ⟨areaIndex (0,6,9), true, (114019/1000000)⟩⟩, ⟨.polynomial 26, [5, 238, 22, 243, 208], ⟨areaIndex (2,4,6), true, (99563/1000000)⟩⟩, ⟨.polynomial 6, [22, 223, 3, 234, 210], ⟨areaIndex (3,1,9), true, (5529/25000)⟩⟩, ⟨.polynomial 34, [8, 260, 239, 269, 7, 266, 214], ⟨areaIndex (0,4,6), true, (33383/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,6), true, (33383/200000)⟩, ⟨areaIndex (3,1,9), true, (5529/25000)⟩, ⟨areaIndex (2,4,6), true, (99563/1000000)⟩, ⟨areaIndex (0,6,9), true, (114019/1000000)⟩, ⟨areaIndex (3,4,6), true, (315271/1000000)⟩, ⟨areaIndex (2,1,9), true, (182373/500000)⟩, ⟨areaIndex (2,1,7), true, (330573/1000000)⟩, ⟨areaIndex (2,5,1), true, (420353/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [268, 5, 235, 271, 262, 24, 212], ⟨areaIndex (0,3,9), true, (46293/200000)⟩⟩, ⟨.polynomial 27, [237, 250, 8, 239, 25, 230, 217], ⟨areaIndex (4,1,7), true, (36317/250000)⟩⟩, ⟨.polynomial 37, [275, 229, 11, 259, 14, 234, 221], ⟨areaIndex (2,7,8), true, (53733/500000)⟩⟩, ⟨.polynomial 13, [273, 6, 244], ⟨areaIndex (0,2,9), true, (300019/1000000)⟩⟩, ⟨.polynomial 28, [6, 250, 26], ⟨areaIndex (2,4,1), true, (428711/1000000)⟩⟩, ⟨.polynomial 18, [0, 216], ⟨areaIndex (2,4,9), true, (3/16)⟩⟩, ⟨.polynomial 29, [15], ⟨areaIndex (2,3,1), true, (165709/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [231, 261, 274, 277, 3, 6], ⟨areaIndex (0,6,9), true, (22809/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,6,9), true, (22809/200000)⟩, ⟨areaIndex (2,3,1), true, (165709/500000)⟩, ⟨areaIndex (2,4,9), true, (3/16)⟩, ⟨areaIndex (2,4,1), true, (428711/1000000)⟩, ⟨areaIndex (0,2,9), true, (300019/1000000)⟩, ⟨areaIndex (2,7,8), true, (53733/500000)⟩, ⟨areaIndex (4,1,7), true, (36317/250000)⟩, ⟨areaIndex (0,3,9), true, (46293/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [232, 262, 275, 278, 272, 3, 248], ⟨areaIndex (4,1,6), true, (29519/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [233, 263, 276, 279, 272, 16, 245], ⟨areaIndex (5,1,6), true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [234, 264, 277, 280, 82, 16, 244], ⟨areaIndex (1,6,7), true, (72289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [235, 265, 278, 281, 270, 16, 12], ⟨areaIndex (1,6,9), true, (178811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [236, 266, 279, 282, 269, 9, 244], ⟨areaIndex (6,7,8), true, (12013/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [231, 240, 270, 71, 280, 17, 28], ⟨areaIndex (3,6,7), true, (12083/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [225, 2, 255, 260, 9, 8], ⟨areaIndex (2,4,6), true, (24891/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [226, 3, 256, 261, 264, 13, 241], ⟨areaIndex (4,6,7), true, (20289/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,6,7), true, (20289/200000)⟩, ⟨areaIndex (2,4,6), true, (24891/250000)⟩, ⟨areaIndex (3,6,7), true, (12083/100000)⟩, ⟨areaIndex (6,7,8), true, (12013/125000)⟩, ⟨areaIndex (1,6,9), true, (178811/1000000)⟩, ⟨areaIndex (1,6,7), true, (72289/500000)⟩, ⟨areaIndex (5,1,6), true, (117179/500000)⟩, ⟨areaIndex (4,1,6), true, (29519/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [286, 16, 1], ⟨areaIndex (0,2,4), true, (359479/1000000)⟩⟩, ⟨.polynomial 19, [287, 9, 258], ⟨areaIndex (0,2,9), true, (60009/200000)⟩⟩, ⟨.polynomial 21, [3, 264, 9], ⟨areaIndex (2,4,1), true, (107179/250000)⟩⟩, ⟨.polynomial 22, [266, 265, 9], ⟨areaIndex (2,5,1), true, (210179/500000)⟩⟩, ⟨.polynomial 23, [266, 263, 9], ⟨areaIndex (2,1,7), true, (165289/500000)⟩⟩, ⟨.polynomial 24, [267, 262, 9], ⟨areaIndex (2,1,9), true, (364811/1000000)⟩⟩, ⟨.polynomial 25, [260, 8, 6], ⟨areaIndex (3,4,6), true, (12611/40000)⟩⟩, ⟨.polynomial 38, [7, 250, 10], ⟨areaIndex (4,6,8), true, (290549/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,6,8), true, (290549/1000000)⟩, ⟨areaIndex (3,4,6), true, (12611/40000)⟩, ⟨areaIndex (2,1,9), true, (364811/1000000)⟩, ⟨areaIndex (2,1,7), true, (165289/500000)⟩, ⟨areaIndex (2,5,1), true, (210179/500000)⟩, ⟨areaIndex (2,4,1), true, (107179/250000)⟩, ⟨areaIndex (0,2,9), true, (60009/200000)⟩, ⟨areaIndex (0,2,4), true, (359479/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [294, 23, 6, 291, 248], ⟨areaIndex (0,6,9), true, (114051/1000000)⟩⟩, ⟨.polynomial 26, [6, 266, 19, 271, 236], ⟨areaIndex (2,4,6), true, (19913/200000)⟩⟩, ⟨.polynomial 39, [278, 251, 6, 254, 235], ⟨areaIndex (2,5,9), true, (2347/25000)⟩⟩, ⟨.polynomial 6, [20, 252, 5, 263, 239], ⟨areaIndex (3,1,9), true, (221193/1000000)⟩⟩, ⟨.polynomial 40, [9, 253, 6, 258, 240], ⟨areaIndex (4,1,9), true, (1581/15625)⟩⟩, ⟨.polynomial 32, [297, 7, 264, 300, 291, 22, 241], ⟨areaIndex (0,3,9), true, (115749/500000)⟩⟩, ⟨.polynomial 37, [303, 257, 39, 287, 13, 262, 249], ⟨areaIndex (2,7,8), true, (107467/1000000)⟩⟩, ⟨.polynomial 13, [301, 6, 272], ⟨areaIndex (0,2,9), true, (300051/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,2,9), true, (300051/1000000)⟩, ⟨areaIndex (2,7,8), true, (107467/1000000)⟩, ⟨areaIndex (0,3,9), true, (115749/500000)⟩, ⟨areaIndex (4,1,9), true, (1581/15625)⟩, ⟨areaIndex (3,1,9), true, (221193/1000000)⟩, ⟨areaIndex (2,5,9), true, (2347/25000)⟩, ⟨areaIndex (2,4,6), true, (19913/200000)⟩, ⟨areaIndex (0,6,9), true, (114051/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 28, [6, 278, 23], ⟨areaIndex (2,4,1), true, (428717/1000000)⟩⟩, ⟨.polynomial 41, [282, 2, 260], ⟨areaIndex (2,4,8), true, (293467/1000000)⟩⟩, ⟨.polynomial 18, [1, 245], ⟨areaIndex (2,4,9), true, (187503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [259, 289, 302, 305, 3, 5], ⟨areaIndex (0,6,9), true, (114059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [260, 290, 303, 306, 300, 3, 276], ⟨areaIndex (4,1,6), true, (236153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [261, 291, 304, 307, 109, 16, 271], ⟨areaIndex (1,6,7), true, (144579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [262, 292, 305, 308, 297, 16, 10], ⟨areaIndex (1,6,9), true, (11177/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [256, 277, 288, 57, 12, 274, 267], ⟨areaIndex (5,7,9), true, (23281/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,7,9), true, (23281/250000)⟩, ⟨areaIndex (1,6,9), true, (11177/62500)⟩, ⟨areaIndex (1,6,7), true, (144579/1000000)⟩, ⟨areaIndex (4,1,6), true, (236153/1000000)⟩, ⟨areaIndex (0,6,9), true, (114059/1000000)⟩, ⟨areaIndex (2,4,9), true, (187503/1000000)⟩, ⟨areaIndex (2,4,8), true, (293467/1000000)⟩, ⟨areaIndex (2,4,1), true, (428717/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [254, 3, 286, 14, 13, 268, 265], ⟨areaIndex (5,6,9), true, (93237/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [252, 2, 282, 287, 8, 6], ⟨areaIndex (2,4,6), true, (49783/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [253, 3, 283, 288, 256, 13], ⟨areaIndex (4,1,6), false, (115381/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 4,1, true⟩, [224, 30, 270, 27, 0, 251], ⟨areaIndex (4,1,7), false, (304499/500000)⟩⟩, ⟨.polynomial 19, [314, 8, 285], ⟨areaIndex (0,2,9), true, (300059/1000000)⟩⟩, ⟨.polynomial 21, [3, 291, 8], ⟨areaIndex (2,4,1), true, (428719/1000000)⟩⟩, ⟨.polynomial 23, [292, 289, 8], ⟨areaIndex (2,1,7), true, (330579/1000000)⟩⟩, ⟨.polynomial 24, [293, 288, 8], ⟨areaIndex (2,1,9), true, (11401/31250)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,1,9), true, (11401/31250)⟩, ⟨areaIndex (2,1,7), true, (330579/1000000)⟩, ⟨areaIndex (2,4,1), true, (428719/1000000)⟩, ⟨areaIndex (0,2,9), true, (300059/1000000)⟩, ⟨areaIndex (4,1,7), false, (304499/500000)⟩, ⟨areaIndex (4,1,6), false, (115381/200000)⟩, ⟨areaIndex (2,4,6), true, (49783/500000)⟩, ⟨areaIndex (5,6,9), true, (93237/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 3, [318, 18, 3, 315, 272], ⟨areaIndex (0,6,9), true, (114061/1000000)⟩⟩, ⟨.polynomial 6, [42, 274, 1, 285, 261], ⟨areaIndex (3,1,9), true, (55301/250000)⟩⟩, ⟨.polynomial 32, [318, 2, 285, 321, 312, 43, 262], ⟨areaIndex (0,3,9), true, (57877/250000)⟩⟩, ⟨.polynomial 42, [316, 3, 279, 322, 313, 5, 263], ⟨areaIndex (0,4,9), true, (63823/500000)⟩⟩, ⟨.polynomial 13, [322, 3, 293], ⟨areaIndex (0,2,9), true, (300061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [277, 307, 320, 323, 0, 2], ⟨areaIndex (0,6,9), true, (114063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [278, 308, 321, 324, 313, 6, 4], ⟨areaIndex (1,6,9), true, (178839/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [266, 0, 296, 301, 278, 319, 3], ⟨areaIndex (0,4,6), false, (3451/8000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,6), false, (3451/8000)⟩, ⟨areaIndex (1,6,9), true, (178839/1000000)⟩, ⟨areaIndex (0,6,9), true, (114063/1000000)⟩, ⟨areaIndex (0,2,9), true, (300061/1000000)⟩, ⟨areaIndex (0,4,9), true, (63823/500000)⟩, ⟨areaIndex (0,3,9), true, (57877/250000)⟩, ⟨areaIndex (3,1,9), true, (55301/250000)⟩, ⟨areaIndex (0,6,9), true, (114061/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 19, [326, 2, 297], ⟨areaIndex (0,2,9), true, (300063/1000000)⟩⟩, ⟨.polynomial 24, [303, 298, 2], ⟨areaIndex (2,1,9), true, (364839/1000000)⟩⟩, ⟨.polynomial 3, [328, 7, 1, 325, 282], ⟨areaIndex (0,6,9), true, (7129/62500)⟩⟩, ⟨.polynomial 6, [52, 284, 1, 295, 271], ⟨areaIndex (3,1,9), true, (221207/1000000)⟩⟩, ⟨.polynomial 40, [14, 285, 2, 290, 272], ⟨areaIndex (4,1,9), true, (25297/250000)⟩⟩, ⟨.polynomial 43, [328, 24, 322, 38, 5], ⟨areaIndex (3,1,6), true, (59441/500000)⟩⟩, ⟨.polynomial 13, [332, 3, 303], ⟨areaIndex (0,2,9), true, (9377/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [287, 317, 330, 333, 322, 5, 3], ⟨areaIndex (1,6,9), true, (178841/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,9), true, (178841/1000000)⟩, ⟨areaIndex (0,2,9), true, (9377/31250)⟩, ⟨areaIndex (3,1,6), true, (59441/500000)⟩, ⟨areaIndex (4,1,9), true, (25297/250000)⟩, ⟨areaIndex (3,1,9), true, (221207/1000000)⟩, ⟨areaIndex (0,6,9), true, (7129/62500)⟩, ⟨areaIndex (2,1,9), true, (364839/1000000)⟩, ⟨areaIndex (0,2,9), true, (300063/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-9377/31250),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-316447/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-165709/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-293467/1000000),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-364839/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-25297/250000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-290549/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-93237/1000000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-178841/1000000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-59441/500000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-143421/500000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-72709/500000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-23281/250000),[])]
def factor22 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-130447/1000000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-12611/40000),[])]
def factor24 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-20289/200000),[])]
def factor25 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-330579/1000000),[])]
def factor30 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5]),(-1,[3])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation40
def factor40 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (1,0,2,7,4) true (131171209/100000000)
end CoordinateRelation42
def factor42 : Polynomial := [((-70271409/100000000),[5]), ((70271409/100000000),[0]), ((131171209/100000000),[5, 8]), ((-131171209/100000000),[0, 8])]
def factor43 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-12013/125000),[])]
def factor46 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,9), true, (9377/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((9377/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (316447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((316447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (165709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((165709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (293467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((293467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (364839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((364839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (25297/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((25297/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (290549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((290549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (93237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((93237/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,6,9), true, (178841/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((178841/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (59441/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((59441/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (143421/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((143421/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (72709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((72709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (23281/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((23281/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (130447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((130447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (12611/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((12611/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,7), true, (20289/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((20289/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (330579/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((330579/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 7 4 true (3049/10000) (1071/2000) (3049/10000) (131171209/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,0,2), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (1071/2000) (143421/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,7), true, (143421/500000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,7,4), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (4,1,7), false, (304499/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((304499/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,8), true, (12013/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((12013/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((498593/1000000),(536689/1000000)), ((139037/500000),(158637/500000)), ((792553/1000000),(171533/200000)), ((651427/1000000),(162723/200000)), ((361081/500000),(858499/1000000)), ((753531/1000000),(101381/125000)), ((311257/1000000),(338971/1000000)), ((21309/100000),(237657/1000000)), ((317219/500000),(836989/1000000)), ((9713/31250),(133799/250000)), ((29209/31250),1), ((160227/1000000),(197903/500000)), ((45789/125000),(502649/1000000)), ((29953/31250),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(35003/62500)), ((144269/1000000),(31657/55000)), ((290119/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,12,true,(144269/1000000)⟩, ⟨2,1,true,(45951/250000)⟩, ⟨2,5,true,(151977/250000)⟩, ⟨3,11,false,(35003/62500)⟩, ⟨4,13,true,(290119/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((493813/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((128729/200000),1), ((134259/1000000),(25847/50000)), ((34747/100000),(31657/55000)), ((290119/500000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(45951/250000)⟩, ⟨6,11,true,(134259/1000000)⟩, ⟨7,3,true,(9569/20000)⟩, ⟨8,3,true,(493813/1000000)⟩, ⟨8,10,true,(128729/200000)⟩, ⟨8,11,false,(25847/50000)⟩, ⟨9,12,true,(34747/100000)⟩, ⟨10,2,false,(874703/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((493813/1000000),(220/251)), ((584659/1000000),(220/251)), ((151977/250000),(164841/200000)), ((31/251),(608549/1000000)), ((134607/1000000),(823757/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(25847/50000)), ((34747/100000),(31657/55000)), ((17389/20000),1)]
def cutGroup2 : List Cut := [⟨10,10,true,(387173/500000)⟩, ⟨11,13,true,(20107/31250)⟩, ⟨12,4,true,(584659/1000000)⟩, ⟨12,5,false,(164841/200000)⟩, ⟨12,13,true,(17389/20000)⟩, ⟨13,7,true,(134607/1000000)⟩, ⟨14,6,false,(608549/1000000)⟩, ⟨15,7,false,(823757/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((493813/1000000),(220/251)), ((584659/1000000),(220/251)), ((151977/250000),(164841/200000)), ((204989/1000000),(587611/1000000)), ((134607/1000000),(24757/50000)), ((59793/250000),(220/251)), ((52619/250000),(708883/1000000)), ((387173/500000),1), ((134259/1000000),(25847/50000)), ((34747/100000),(31657/55000)), ((17389/20000),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(97489/125000)⟩, ⟨17,6,true,(204989/1000000)⟩, ⟨18,6,false,(587611/1000000)⟩, ⟨18,7,false,(24757/50000)⟩, ⟨19,8,true,(59793/250000)⟩, ⟨20,9,true,(52619/250000)⟩, ⟨21,9,false,(823971/1000000)⟩, ⟨22,9,false,(708883/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((493813/1000000),(220/251)), ((584659/1000000),(220/251)), ((151977/250000),(164841/200000)), ((27759/125000),(360231/1000000)), ((134607/1000000),(334371/1000000)), ((86219/200000),(220/251)), ((52619/250000),(689649/1000000)), ((387173/500000),1), ((134259/1000000),(25847/50000)), ((34747/100000),(31657/55000)), ((17389/20000),1)]
def cutGroup4 : List Cut := [⟨23,6,false,(117157/200000)⟩, ⟨24,9,false,(689649/1000000)⟩, ⟨25,6,false,(63571/125000)⟩, ⟨25,7,false,(334371/1000000)⟩, ⟨26,6,false,(460847/1000000)⟩, ⟨27,6,true,(27759/125000)⟩, ⟨28,6,false,(360231/1000000)⟩, ⟨29,8,true,(86219/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(865139/1000000)), ((493813/1000000),(820349/1000000)), ((584659/1000000),(865139/1000000)), ((151977/250000),(164841/200000)), ((27759/125000),(360231/1000000)), ((134607/1000000),(334371/1000000)), ((30369/62500),(220/251)), ((52619/250000),(629921/1000000)), ((387173/500000),1), ((134607/1000000),(25847/50000)), ((34747/100000),(31657/55000)), ((17389/20000),1)]
def cutGroup5 : List Cut := [⟨30,8,true,(30369/62500)⟩, ⟨30,9,false,(629921/1000000)⟩, ⟨31,3,false,(164841/200000)⟩, ⟨32,4,false,(874703/1000000)⟩, ⟨33,11,true,(134607/1000000)⟩, ⟨34,2,false,(865139/1000000)⟩, ⟨35,4,false,(865139/1000000)⟩, ⟨36,3,false,(820349/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((370523/1000000),(142503/250000)), ((103373/500000),(48971/125000)), ((640707/1000000),(865139/1000000)), ((588907/1000000),(820349/1000000)), ((295483/500000),(865139/1000000)), ((151977/250000),(820349/1000000)), ((27759/125000),(360231/1000000)), ((134607/1000000),(334371/1000000)), ((267861/500000),(220/251)), ((52619/250000),(629921/1000000)), ((388101/500000),1), ((134607/1000000),(25847/50000)), ((34747/100000),(31657/55000)), ((17389/20000),1)]
def cutGroup6 : List Cut := [⟨37,5,false,(820349/1000000)⟩, ⟨38,1,true,(103373/500000)⟩, ⟨39,0,false,(142503/250000)⟩, ⟨39,4,true,(295483/500000)⟩, ⟨40,2,true,(640707/1000000)⟩, ⟨41,3,true,(588907/1000000)⟩, ⟨41,10,true,(388101/500000)⟩, ⟨42,8,true,(267861/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((423759/1000000),(142503/250000)), ((234499/1000000),(93919/250000)), ((696209/1000000),(865139/1000000)), ((588907/1000000),(820349/1000000)), ((295483/500000),(865139/1000000)), ((41957/62500),(820349/1000000)), ((27759/125000),(360231/1000000)), ((134607/1000000),(334371/1000000)), ((267861/500000),(220/251)), ((52619/250000),(629921/1000000)), ((388101/500000),1), ((147469/1000000),(54623/125000)), ((34747/100000),(31657/55000)), ((17389/20000),1)]
def cutGroup7 : List Cut := [⟨0,0,true,(423759/1000000)⟩, ⟨0,1,false,(93919/250000)⟩, ⟨0,2,true,(696209/1000000)⟩, ⟨2,1,true,(234499/1000000)⟩, ⟨2,5,true,(41957/62500)⟩, ⟨3,11,false,(251951/500000)⟩, ⟨6,11,true,(147469/1000000)⟩, ⟨8,11,false,(54623/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((423759/1000000),(142503/250000)), ((234499/1000000),(93919/250000)), ((696209/1000000),(861789/1000000)), ((588907/1000000),(820349/1000000)), ((25699/40000),(865139/1000000)), ((41957/62500),(816063/1000000)), ((52019/200000),(360231/1000000)), ((4633/31250),(334371/1000000)), ((267861/500000),(220/251)), ((52619/250000),(629921/1000000)), ((172837/200000),1), ((147469/1000000),(54623/125000)), ((89883/250000),(31657/55000)), ((228851/250000),1)]
def cutGroup8 : List Cut := [⟨9,12,true,(89883/250000)⟩, ⟨10,2,false,(861789/1000000)⟩, ⟨10,10,true,(172837/200000)⟩, ⟨12,4,true,(25699/40000)⟩, ⟨12,5,false,(816063/1000000)⟩, ⟨12,13,true,(228851/250000)⟩, ⟨43,6,true,(52019/200000)⟩, ⟨13,7,true,(4633/31250)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((423759/1000000),(69737/125000)), ((234499/1000000),(93919/250000)), ((696209/1000000),(861789/1000000)), ((588907/1000000),(820349/1000000)), ((25699/40000),(865139/1000000)), ((340963/500000),(816063/1000000)), ((52019/200000),(360231/1000000)), ((4633/31250),(70401/250000)), ((267861/500000),(861789/1000000)), ((138751/500000),(296233/500000)), ((172837/200000),1), ((147469/1000000),(85533/200000)), ((89883/250000),(31657/55000)), ((228851/250000),1)]
def cutGroup9 : List Cut := [⟨14,11,false,(85533/200000)⟩, ⟨17,0,false,(69737/125000)⟩, ⟨17,5,true,(340963/500000)⟩, ⟨20,9,true,(231819/1000000)⟩, ⟨44,8,false,(861789/1000000)⟩, ⟨45,9,true,(138751/500000)⟩, ⟨24,9,false,(296233/500000)⟩, ⟨25,7,false,(70401/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((423759/1000000),(69737/125000)), ((55249/200000),(93919/250000)), ((696209/1000000),(861789/1000000)), ((588907/1000000),(816063/1000000)), ((25699/40000),(861789/1000000)), ((340963/500000),(816063/1000000)), ((13377/50000),(338971/1000000)), ((4633/31250),(70401/250000)), ((317219/500000),(861789/1000000)), ((138751/500000),(133799/250000)), ((172837/200000),1), ((79413/500000),(85533/200000)), ((89883/250000),(31657/55000)), ((228851/250000),1)]
def cutGroup10 : List Cut := [⟨27,6,true,(13377/50000)⟩, ⟨28,1,true,(55249/200000)⟩, ⟨28,6,false,(338971/1000000)⟩, ⟨30,8,true,(317219/500000)⟩, ⟨30,9,false,(133799/250000)⟩, ⟨31,3,false,(816063/1000000)⟩, ⟨32,4,false,(861789/1000000)⟩, ⟨33,11,true,(79413/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((119793/250000),(69737/125000)), ((55249/200000),(93919/250000)), ((696209/1000000),(858499/1000000)), ((651427/1000000),(162723/200000)), ((162979/250000),(858499/1000000)), ((340963/500000),(162723/200000)), ((13377/50000),(338971/1000000)), ((4633/31250),(70401/250000)), ((317219/500000),(861789/1000000)), ((138751/500000),(133799/250000)), ((172837/200000),1), ((79413/500000),(85533/200000)), ((89883/250000),(113223/200000)), ((228851/250000),1)]
def cutGroup11 : List Cut := [⟨34,2,false,(858499/1000000)⟩, ⟨35,4,false,(858499/1000000)⟩, ⟨36,3,false,(162723/200000)⟩, ⟨37,4,true,(162979/250000)⟩, ⟨37,5,false,(162723/200000)⟩, ⟨37,12,false,(113223/200000)⟩, ⟨41,3,true,(651427/1000000)⟩, ⟨0,0,true,(119793/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((119793/250000),(554133/1000000)), ((139037/500000),(179203/500000)), ((388169/500000),(858499/1000000)), ((651427/1000000),(162723/200000)), ((162979/250000),(858499/1000000)), ((369327/500000),(162723/200000)), ((13377/50000),(338971/1000000)), ((4633/31250),(70401/250000)), ((317219/500000),(861789/1000000)), ((138751/500000),(133799/250000)), ((172837/200000),1), ((160227/1000000),(40711/100000)), ((45789/125000),(113223/200000)), ((228851/250000),1)]
def cutGroup12 : List Cut := [⟨0,1,false,(179203/500000)⟩, ⟨0,2,true,(388169/500000)⟩, ⟨2,0,false,(554133/1000000)⟩, ⟨2,1,true,(139037/500000)⟩, ⟨2,5,true,(369327/500000)⟩, ⟨6,11,true,(160227/1000000)⟩, ⟨8,11,false,(40711/100000)⟩, ⟨9,12,true,(45789/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((119793/250000),(554133/1000000)), ((139037/500000),(351401/1000000)), ((388169/500000),(171533/200000)), ((651427/1000000),(162723/200000)), ((361081/500000),(858499/1000000)), ((369327/500000),(101381/125000)), ((13377/50000),(338971/1000000)), ((4633/31250),(70401/250000)), ((317219/500000),(861789/1000000)), ((138751/500000),(133799/250000)), ((29209/31250),1), ((160227/1000000),(39781/100000)), ((45789/125000),(502649/1000000)), ((29953/31250),1)]
def cutGroup13 : List Cut := [⟨10,2,false,(171533/200000)⟩, ⟨10,10,true,(29209/31250)⟩, ⟨10,11,false,(39781/100000)⟩, ⟨12,4,true,(361081/500000)⟩, ⟨12,5,false,(101381/125000)⟩, ⟨12,12,false,(502649/1000000)⟩, ⟨12,13,true,(29953/31250)⟩, ⟨43,1,false,(351401/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((119793/250000),(536689/1000000)), ((139037/500000),(351401/1000000)), ((388169/500000),(171533/200000)), ((651427/1000000),(162723/200000)), ((361081/500000),(858499/1000000)), ((753531/1000000),(101381/125000)), ((304589/1000000),(338971/1000000)), ((21309/100000),(70401/250000)), ((317219/500000),(836989/1000000)), ((9713/31250),(133799/250000)), ((29209/31250),1), ((160227/1000000),(197903/500000)), ((45789/125000),(502649/1000000)), ((29953/31250),1)]
def cutGroup14 : List Cut := [⟨43,6,true,(304589/1000000)⟩, ⟨43,7,true,(21309/100000)⟩, ⟨14,11,false,(197903/500000)⟩, ⟨17,0,false,(536689/1000000)⟩, ⟨17,5,true,(753531/1000000)⟩, ⟨44,8,false,(171533/200000)⟩, ⟨46,8,false,(836989/1000000)⟩, ⟨45,9,true,(9713/31250)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨25,0,true,(498593/1000000)⟩, ⟨25,2,true,(792553/1000000)⟩, ⟨25,7,false,(237657/1000000)⟩, ⟨27,1,false,(158637/500000)⟩, ⟨27,6,true,(311257/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor28.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor28 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hACP hBEP hBFP hBHP hBPS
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
  exact coordinate_false p hs hstate33

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rmppmm
