module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rpppm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open MixedSigns.AB_FS (base)

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (2,9,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩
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
  have hf3 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb4 := (Bracket.fact (7,2,1) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) ((hP 4).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (6,2,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,2,4) true) :: tb4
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
  have hf6 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (6,8,5) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,1) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,8,5) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb10 := (Bracket.fact (6,8,0) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb11 := (Bracket.fact (6,8,2) false) :: tb10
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
  have hf12 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb13 := (Bracket.fact (6,9,3) false) :: tb12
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
  have hf16 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (0,5,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (9,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,5,6) false
    exact h
  let tb18 := (Bracket.fact (0,5,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb19 := (Bracket.fact (2,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) :=
    Plucker.infer_sound (p := ⟨0,2,4,5,7⟩) ht19
      (by decide : Plucker.infer ⟨0,2,4,5,7⟩ tb19 = some (Bracket.fact (0,4,7) true))
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht20
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb20 = some (Bracket.fact (0,7,8) false))
  let tb21 := (Bracket.fact (0,7,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (347/500)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 6 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 6 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 5 9 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (0,2,3,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 5 2 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 1 7 0 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 5 6 2 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,4,7) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 32, 26], ⟨areaIndex (4,1,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [4, 32, 13], ⟨areaIndex (0,1,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [2, 22, 14], ⟨areaIndex (2,4,7), false, (100899/200000)⟩⟩, ⟨.polynomial 3, [35, 30, 33, 32, 7], ⟨areaIndex (0,6,9), true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [41, 16, 37, 24, 4], ⟨areaIndex (0,1,7), true, (230777/1000000)⟩⟩, ⟨.polynomial 5, [38, 16, 30, 19, 6], ⟨areaIndex (4,1,9), true, (23039/200000)⟩⟩, ⟨.polynomial 6, [29, 30, 18, 42, 26, 38, 3], ⟨areaIndex (0,1,6), true, (196509/1000000)⟩⟩, ⟨.polynomial 7, [40, 26, 19, 43, 38, 28, 5], ⟨areaIndex (2,4,6), true, (65053/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,6), true, (65053/250000)⟩, ⟨areaIndex (0,1,6), true, (196509/1000000)⟩, ⟨areaIndex (4,1,9), true, (23039/200000)⟩, ⟨areaIndex (0,1,7), true, (230777/1000000)⟩, ⟨areaIndex (0,6,9), true, (131143/1000000)⟩, ⟨areaIndex (2,4,7), false, (100899/200000)⟩, ⟨areaIndex (0,1,7), false, (380989/1000000)⟩, ⟨areaIndex (4,1,6), false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 24, 37, 26, 40, 25, 13], ⟨areaIndex (4,5,6), true, (39731/250000)⟩⟩, ⟨.polynomial 9, [41, 24, 33, 27, 40, 25, 14], ⟨areaIndex (4,6,7), true, (3507/31250)⟩⟩, ⟨.polynomial 10, [34, 4, 18, 43, 6, 22, 9], ⟨areaIndex (0,7,9), true, (77119/500000)⟩⟩, ⟨.polynomial 11, [23, 38, 6, 24, 42, 22, 14], ⟨areaIndex (5,7,9), true, (4871/50000)⟩⟩, ⟨.polynomial 12, [45, 20, 6, 36, 37, 2, 14], ⟨areaIndex (1,6,7), true, (20419/200000)⟩⟩, ⟨.polynomial 13, [19, 46, 13], ⟨areaIndex (0,2,4), false, (615901/1000000)⟩⟩, ⟨.polynomial 14, [46, 43, 5], ⟨areaIndex (0,4,5), true, (86231/250000)⟩⟩, ⟨.polynomial 15, [18, 47, 8], ⟨areaIndex (4,1,6), false, (11587/25000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,6), false, (11587/25000)⟩, ⟨areaIndex (0,4,5), true, (86231/250000)⟩, ⟨areaIndex (0,2,4), false, (615901/1000000)⟩, ⟨areaIndex (1,6,7), true, (20419/200000)⟩, ⟨areaIndex (5,7,9), true, (4871/50000)⟩, ⟨areaIndex (0,7,9), true, (77119/500000)⟩, ⟨areaIndex (4,6,7), true, (3507/31250)⟩, ⟨areaIndex (4,5,6), true, (39731/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [19, 11, 28], ⟨areaIndex (0,4,7), false, (107303/250000)⟩⟩, ⟨.polynomial 17, [49, 41, 7], ⟨areaIndex (0,4,7), true, (18639/62500)⟩⟩, ⟨.polynomial 18, [0, 20, 7], ⟨areaIndex (4,7,9), false, (96717/250000)⟩⟩, ⟨.polynomial 19, [40, 38, 6], ⟨areaIndex (2,1,7), true, (57619/200000)⟩⟩, ⟨.polynomial 20, [32, 10, 7], ⟨areaIndex (4,1,6), true, (307319/1000000)⟩⟩, ⟨.polynomial 21, [31, 9, 29], ⟨areaIndex (5,6,9), true, (14171/50000)⟩⟩, ⟨.polynomial 22, [57, 5], ⟨areaIndex (0,2,4), true, (80971/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [26, 35, 18, 5, 9, 29], ⟨areaIndex (0,2,7), false, (93511/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,7), false, (93511/200000)⟩, ⟨areaIndex (0,2,4), true, (80971/500000)⟩, ⟨areaIndex (5,6,9), true, (14171/50000)⟩, ⟨areaIndex (4,1,6), true, (307319/1000000)⟩, ⟨areaIndex (2,1,7), true, (57619/200000)⟩, ⟨areaIndex (4,7,9), false, (96717/250000)⟩, ⟨areaIndex (0,4,7), true, (18639/62500)⟩, ⟨areaIndex (0,4,7), false, (107303/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [27, 36, 19, 6, 27], ⟨areaIndex (0,1,7), false, (72353/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [28, 37, 20, 7, 2, 48], ⟨areaIndex (2,4,7), true, (147431/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [29, 38, 21, 8, 63, 26], ⟨areaIndex (2,1,7), false, (81923/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [30, 39, 22, 9, 57, 21], ⟨areaIndex (4,7,9), true, (131337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,2, false⟩, [11, 18, 52, 60, 5, 63], ⟨areaIndex (0,2,6), true, (95541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,1, true⟩, [12, 19, 53, 61, 62, 24], ⟨areaIndex (0,1,6), true, (200377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, true⟩, [13, 20, 54, 62, 60, 19], ⟨areaIndex (0,6,9), true, (11487/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, true⟩, [14, 21, 55, 63, 33, 12], ⟨areaIndex (4,6,9), false, (55943/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,9), false, (55943/100000)⟩, ⟨areaIndex (0,6,9), true, (11487/62500)⟩, ⟨areaIndex (0,1,6), true, (200377/1000000)⟩, ⟨areaIndex (0,2,6), true, (95541/1000000)⟩, ⟨areaIndex (4,7,9), true, (131337/1000000)⟩, ⟨areaIndex (2,1,7), false, (81923/200000)⟩, ⟨areaIndex (2,4,7), true, (147431/500000)⟩, ⟨areaIndex (0,1,7), false, (72353/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 1,7, false⟩, [15, 22, 56, 64, 7, 44], ⟨areaIndex (1,6,7), false, (184843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [33, 45, 13, 7, 10, 36], ⟨areaIndex (0,4,7), false, (408411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [34, 46, 14, 8, 71, 67], ⟨areaIndex (0,1,7), true, (118989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [35, 47, 15, 9, 35], ⟨areaIndex (2,4,7), false, (2477/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [36, 48, 16, 10, 58, 50], ⟨areaIndex (5,1,7), true, (114231/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [10, 24, 56, 58, 43, 12], ⟨areaIndex (0,1,6), false, (15937/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [11, 25, 57, 59, 11], ⟨areaIndex (2,1,6), false, (5363/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 26, 29, 51, 52, 50, 17], ⟨areaIndex (5,7,9), true, (16401/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,7,9), true, (16401/125000)⟩, ⟨areaIndex (2,1,6), false, (5363/25000)⟩, ⟨areaIndex (0,1,6), false, (15937/50000)⟩, ⟨areaIndex (5,1,7), true, (114231/1000000)⟩, ⟨areaIndex (2,4,7), false, (2477/5000)⟩, ⟨areaIndex (0,1,7), true, (118989/500000)⟩, ⟨areaIndex (0,4,7), false, (408411/1000000)⟩, ⟨areaIndex (1,6,7), false, (184843/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,9, true⟩, [8, 48, 12, 30, 70, 9], ⟨areaIndex (0,7,9), true, (158519/1000000)⟩⟩, ⟨.polynomial 23, [12, 65, 60], ⟨areaIndex (0,2,7), true, (281541/1000000)⟩⟩, ⟨.polynomial 0, [45, 74, 12], ⟨areaIndex (4,1,6), false, (114903/250000)⟩⟩, ⟨.polynomial 24, [9, 67, 33], ⟨areaIndex (0,4,6), false, (203187/1000000)⟩⟩, ⟨.polynomial 25, [72, 9, 7], ⟨areaIndex (0,5,1), true, (445209/1000000)⟩⟩, ⟨.polynomial 26, [8, 55, 32], ⟨areaIndex (5,1,6), true, (154663/500000)⟩⟩, ⟨.polynomial 27, [56, 6, 54], ⟨areaIndex (5,6,9), true, (39651/125000)⟩⟩, ⟨.polynomial 28, [80, 71, 79, 12, 13], ⟨areaIndex (0,1,6), true, (106111/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,1,6), true, (106111/500000)⟩, ⟨areaIndex (5,6,9), true, (39651/125000)⟩, ⟨areaIndex (5,1,6), true, (154663/500000)⟩, ⟨areaIndex (0,5,1), true, (445209/1000000)⟩, ⟨areaIndex (0,4,6), false, (203187/1000000)⟩, ⟨areaIndex (4,1,6), false, (114903/250000)⟩, ⟨areaIndex (0,2,7), true, (281541/1000000)⟩, ⟨areaIndex (0,7,9), true, (158519/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [80, 7, 78, 72, 14], ⟨areaIndex (0,6,9), true, (12133/62500)⟩⟩, ⟨.polynomial 30, [34, 43, 82, 62, 51], ⟨areaIndex (4,5,1), true, (31059/250000)⟩⟩, ⟨.polynomial 5, [83, 61, 75, 0, 51], ⟨areaIndex (4,1,9), true, (57649/500000)⟩⟩, ⟨.polynomial 31, [3, 70, 75, 72, 18], ⟨areaIndex (0,2,6), true, (76783/500000)⟩⟩, ⟨.polynomial 32, [84, 6, 81, 31, 14], ⟨areaIndex (4,5,6), true, (2249/12500)⟩⟩, ⟨.polynomial 33, [11, 65, 35, 33, 28], ⟨areaIndex (2,4,7), true, (30987/100000)⟩⟩, ⟨.polynomial 34, [46, 82, 73, 39, 0, 83, 61], ⟨areaIndex (4,6,7), true, (61663/500000)⟩⟩, ⟨.polynomial 35, [76, 83, 74, 10, 35, 84, 62], ⟨areaIndex (1,6,7), true, (111371/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7), true, (111371/1000000)⟩, ⟨areaIndex (4,6,7), true, (61663/500000)⟩, ⟨areaIndex (2,4,7), true, (30987/100000)⟩, ⟨areaIndex (4,5,6), true, (2249/12500)⟩, ⟨areaIndex (0,2,6), true, (76783/500000)⟩, ⟨areaIndex (4,1,9), true, (57649/500000)⟩, ⟨areaIndex (4,5,1), true, (31059/250000)⟩, ⟨areaIndex (0,6,9), true, (12133/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [79, 80, 68, 4, 36, 88, 18], ⟨areaIndex (2,4,7), true, (82839/250000)⟩⟩, ⟨.polynomial 6, [80, 81, 69, 5, 37, 89, 21], ⟨areaIndex (0,1,6), true, (106597/500000)⟩⟩, ⟨.polynomial 7, [91, 77, 70, 6, 40, 79, 33], ⟨areaIndex (2,4,6), true, (294551/1000000)⟩⟩, ⟨.polynomial 10, [83, 8, 67, 92, 10, 71, 16], ⟨areaIndex (0,7,9), true, (203037/1000000)⟩⟩, ⟨.polynomial 36, [8, 16, 1], ⟨areaIndex (0,2,4), true, (24493/100000)⟩⟩, ⟨.polynomial 37, [9, 3, 22], ⟨areaIndex (0,2,1), true, (1903/12500)⟩⟩, ⟨.polynomial 38, [10, 86, 81], ⟨areaIndex (0,2,7), true, (169783/500000)⟩⟩, ⟨.polynomial 14, [95, 92, 10], ⟨areaIndex (0,4,5), true, (2287/6250)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,5), true, (2287/6250)⟩, ⟨areaIndex (0,2,7), true, (169783/500000)⟩, ⟨areaIndex (0,2,1), true, (1903/12500)⟩, ⟨areaIndex (0,2,4), true, (24493/100000)⟩, ⟨areaIndex (0,7,9), true, (203037/1000000)⟩, ⟨areaIndex (2,4,6), true, (294551/1000000)⟩, ⟨areaIndex (0,1,6), true, (106597/500000)⟩, ⟨areaIndex (2,4,7), true, (82839/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [67, 96, 6], ⟨areaIndex (4,1,6), false, (89359/200000)⟩⟩, ⟨.polynomial 17, [97, 89, 10], ⟨areaIndex (0,4,7), true, (154663/500000)⟩⟩, ⟨.polynomial 39, [9, 46, 78], ⟨areaIndex (2,4,1), true, (712451/1000000)⟩⟩, ⟨.polynomial 19, [88, 86, 11], ⟨areaIndex (2,1,7), true, (297371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,1, false⟩, [44, 87, 92, 16, 101, 1, 80], ⟨areaIndex (4,1,6), true, (83939/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,7, false⟩, [45, 88, 93, 17, 3, 12], ⟨areaIndex (4,6,7), true, (31859/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [73, 82, 35, 4, 73], ⟨areaIndex (0,1,7), false, (350663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [74, 83, 36, 5, 9, 71], ⟨areaIndex (2,1,7), false, (6084/15625)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,1,7), false, (6084/15625)⟩, ⟨areaIndex (0,1,7), false, (350663/1000000)⟩, ⟨areaIndex (4,6,7), true, (31859/250000)⟩, ⟨areaIndex (4,1,6), true, (83939/250000)⟩, ⟨areaIndex (2,1,7), true, (297371/1000000)⟩, ⟨areaIndex (2,4,1), true, (712451/1000000)⟩, ⟨areaIndex (0,4,7), true, (154663/500000)⟩, ⟨areaIndex (4,1,6), false, (89359/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 1,7, false⟩, [38, 2, 96, 104, 1, 84], ⟨areaIndex (1,6,7), false, (84893/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [73, 85, 5, 16, 12, 76], ⟨areaIndex (0,4,7), false, (97909/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [74, 86, 6, 17, 12, 107], ⟨areaIndex (0,1,7), true, (251609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [75, 87, 7, 18, 75], ⟨areaIndex (2,4,7), false, (121531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [76, 88, 8, 19, 98, 26], ⟨areaIndex (5,1,7), true, (57893/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [5, 21, 96, 98, 83, 6], ⟨areaIndex (0,1,6), false, (19383/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [6, 22, 97, 99, 6], ⟨areaIndex (2,1,6), false, (37001/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 23, 9, 91, 92, 90, 32], ⟨areaIndex (5,7,9), true, (34917/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,7,9), true, (34917/250000)⟩, ⟨areaIndex (2,1,6), false, (37001/200000)⟩, ⟨areaIndex (0,1,6), false, (19383/62500)⟩, ⟨areaIndex (5,1,7), true, (57893/500000)⟩, ⟨areaIndex (2,4,7), false, (121531/250000)⟩, ⟨areaIndex (0,1,7), true, (251609/1000000)⟩, ⟨areaIndex (0,4,7), false, (97909/250000)⟩, ⟨areaIndex (1,6,7), false, (84893/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [112, 104, 10], ⟨areaIndex (0,4,7), true, (78359/250000)⟩⟩, ⟨.polynomial 24, [7, 105, 11], ⟨areaIndex (0,4,6), false, (107/625)⟩⟩, ⟨.polynomial 24, [8, 114, 106], ⟨areaIndex (4,6,7), false, (51409/250000)⟩⟩, ⟨.polynomial 25, [111, 8, 6], ⟨areaIndex (0,5,1), true, (92079/200000)⟩⟩, ⟨.polynomial 40, [112, 24, 4], ⟨areaIndex (0,5,9), true, (87141/200000)⟩⟩, ⟨.polynomial 41, [26, 106, 16], ⟨areaIndex (2,4,1), true, (723307/1000000)⟩⟩, ⟨.polynomial 26, [9, 96, 30], ⟨areaIndex (5,1,6), true, (320157/1000000)⟩⟩, ⟨.polynomial 27, [97, 7, 95], ⟨areaIndex (5,6,9), true, (81417/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,6,9), true, (81417/250000)⟩, ⟨areaIndex (5,1,6), true, (320157/1000000)⟩, ⟨areaIndex (2,4,1), true, (723307/1000000)⟩, ⟨areaIndex (0,5,9), true, (87141/200000)⟩, ⟨areaIndex (0,5,1), true, (92079/200000)⟩, ⟨areaIndex (4,6,7), false, (51409/250000)⟩, ⟨areaIndex (0,4,6), false, (107/625)⟩, ⟨areaIndex (0,4,7), true, (78359/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [120, 28, 118, 112, 14], ⟨areaIndex (0,6,9), true, (42603/200000)⟩⟩, ⟨.polynomial 30, [25, 38, 122, 102, 91], ⟨areaIndex (4,5,1), true, (127163/1000000)⟩⟩, ⟨.polynomial 5, [123, 101, 115, 0, 91], ⟨areaIndex (4,1,9), true, (115711/1000000)⟩⟩, ⟨.polynomial 42, [113, 103, 23, 1, 91], ⟨areaIndex (5,1,7), true, (116779/1000000)⟩⟩, ⟨.polynomial 43, [124, 111, 116, 33, 9], ⟨areaIndex (0,2,6), true, (21909/125000)⟩⟩, ⟨.polynomial 32, [125, 6, 122, 24, 15], ⟨areaIndex (4,5,6), true, (49173/250000)⟩⟩, ⟨.polynomial 33, [31, 106, 13, 26, 18], ⟨areaIndex (0,1,7), true, (32087/125000)⟩⟩, ⟨.polynomial 33, [32, 107, 14, 27, 24], ⟨areaIndex (2,4,7), true, (177929/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,7), true, (177929/500000)⟩, ⟨areaIndex (0,1,7), true, (32087/125000)⟩, ⟨areaIndex (4,5,6), true, (49173/250000)⟩, ⟨areaIndex (0,2,6), true, (21909/125000)⟩, ⟨areaIndex (5,1,7), true, (116779/1000000)⟩, ⟨areaIndex (4,1,9), true, (115711/1000000)⟩, ⟨areaIndex (4,5,1), true, (127163/1000000)⟩, ⟨areaIndex (0,6,9), true, (42603/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 44, [28, 106, 115, 4, 23], ⟨areaIndex (2,5,7), true, (226849/1000000)⟩⟩, ⟨.polynomial 34, [38, 125, 116, 33, 1, 126, 104], ⟨areaIndex (4,6,7), true, (136983/1000000)⟩⟩, ⟨.polynomial 35, [119, 126, 117, 14, 30, 127, 105], ⟨areaIndex (1,6,7), true, (28667/250000)⟩⟩, ⟨.polynomial 6, [13, 123, 111, 6, 31, 131, 21], ⟨areaIndex (2,4,7), true, (89659/250000)⟩⟩, ⟨.polynomial 6, [14, 124, 112, 7, 32, 132, 24], ⟨areaIndex (0,1,6), true, (57199/250000)⟩⟩, ⟨.polynomial 7, [134, 120, 113, 8, 20, 122, 30], ⟨areaIndex (2,4,6), true, (78417/250000)⟩⟩, ⟨.polynomial 10, [126, 11, 110, 135, 13, 114, 37], ⟨areaIndex (0,7,9), true, (212879/1000000)⟩⟩, ⟨.polynomial 45, [39, 112, 116, 8, 18, 115, 105], ⟨areaIndex (5,1,7), true, (7329/62500)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,1,7), true, (7329/62500)⟩, ⟨areaIndex (0,7,9), true, (212879/1000000)⟩, ⟨areaIndex (2,4,6), true, (78417/250000)⟩, ⟨areaIndex (0,1,6), true, (57199/250000)⟩, ⟨areaIndex (2,4,7), true, (89659/250000)⟩, ⟨areaIndex (1,6,7), true, (28667/250000)⟩, ⟨areaIndex (4,6,7), true, (136983/1000000)⟩, ⟨areaIndex (2,5,7), true, (226849/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [11, 22, 2], ⟨areaIndex (0,2,4), true, (15887/50000)⟩⟩, ⟨.polynomial 37, [12, 4, 26], ⟨areaIndex (0,2,1), true, (219063/1000000)⟩⟩, ⟨.polynomial 38, [13, 130, 125], ⟨areaIndex (0,2,7), true, (45159/125000)⟩⟩, ⟨.polynomial 14, [139, 136, 13], ⟨areaIndex (0,4,5), true, (95673/250000)⟩⟩, ⟨.polynomial 15, [111, 140, 7], ⟨areaIndex (4,1,6), false, (431193/1000000)⟩⟩, ⟨.polynomial 17, [141, 133, 11], ⟨areaIndex (0,4,7), true, (322983/1000000)⟩⟩, ⟨.polynomial 39, [10, 42, 122], ⟨areaIndex (2,4,1), true, (749007/1000000)⟩⟩, ⟨.polynomial 19, [132, 130, 12], ⟨areaIndex (2,1,7), true, (75167/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,7), true, (75167/250000)⟩, ⟨areaIndex (2,4,1), true, (749007/1000000)⟩, ⟨areaIndex (0,4,7), true, (322983/1000000)⟩, ⟨areaIndex (4,1,6), false, (431193/1000000)⟩, ⟨areaIndex (0,4,5), true, (95673/250000)⟩, ⟨areaIndex (0,2,7), true, (45159/125000)⟩, ⟨areaIndex (0,2,1), true, (219063/1000000)⟩, ⟨areaIndex (0,2,4), true, (15887/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 20, [124, 14, 13], ⟨areaIndex (4,1,6), true, (344651/1000000)⟩⟩, ⟨.polynomial 46, [9, 123, 14], ⟨areaIndex (5,1,6), true, (81233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [117, 126, 19, 4, 117], ⟨areaIndex (0,1,7), false, (168503/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [118, 127, 20, 5, 10, 4], ⟨areaIndex (2,4,7), true, (180259/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [119, 128, 21, 6, 10, 116], ⟨areaIndex (2,1,7), false, (14609/40000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,7, false⟩, [43, 19, 141, 149, 2, 129], ⟨areaIndex (1,6,7), false, (38717/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [118, 130, 6, 2, 13, 121], ⟨areaIndex (0,4,7), false, (190539/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [119, 131, 7, 3, 13, 152], ⟨areaIndex (0,1,7), true, (261309/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,1,7), true, (261309/1000000)⟩, ⟨areaIndex (0,4,7), false, (190539/500000)⟩, ⟨areaIndex (1,6,7), false, (38717/250000)⟩, ⟨areaIndex (2,1,7), false, (14609/40000)⟩, ⟨areaIndex (2,4,7), true, (180259/500000)⟩, ⟨areaIndex (0,1,7), false, (168503/500000)⟩, ⟨areaIndex (5,1,6), true, (81233/250000)⟩, ⟨areaIndex (4,1,6), true, (344651/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [120, 132, 8, 4, 120], ⟨areaIndex (2,4,7), false, (482827/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [4, 22, 140, 142, 127, 6], ⟨areaIndex (0,1,6), false, (149249/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 23, 141, 143, 144, 25], ⟨areaIndex (2,5,6), true, (117241/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [6, 24, 142, 144, 6], ⟨areaIndex (2,1,6), false, (157557/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 25, 26, 136, 137, 135, 36], ⟨areaIndex (5,7,9), true, (143181/1000000)⟩⟩, ⟨.polynomial 47, [32, 154, 2], ⟨areaIndex (0,2,5), true, (251377/500000)⟩⟩, ⟨.polynomial 24, [7, 150, 28], ⟨areaIndex (0,4,6), false, (30219/200000)⟩⟩, ⟨.polynomial 40, [155, 24, 2], ⟨areaIndex (0,5,9), true, (22453/50000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,5,9), true, (22453/50000)⟩, ⟨areaIndex (0,4,6), false, (30219/200000)⟩, ⟨areaIndex (0,2,5), true, (251377/500000)⟩, ⟨areaIndex (5,7,9), true, (143181/1000000)⟩, ⟨areaIndex (2,1,6), false, (157557/1000000)⟩, ⟨areaIndex (2,5,6), true, (117241/500000)⟩, ⟨areaIndex (0,1,6), false, (149249/500000)⟩, ⟨areaIndex (2,4,7), false, (482827/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 2, [12, 16, 140], ⟨areaIndex (2,4,1), true, (377093/500000)⟩⟩, ⟨.polynomial 28, [162, 153, 161, 9, 10], ⟨areaIndex (0,1,6), true, (233137/1000000)⟩⟩, ⟨.polynomial 30, [22, 39, 163, 143, 132], ⟨areaIndex (4,5,1), true, (25931/200000)⟩⟩, ⟨.polynomial 42, [153, 143, 19, 0, 131], ⟨areaIndex (5,1,7), true, (3691/31250)⟩⟩, ⟨.polynomial 31, [2, 151, 156, 153, 14], ⟨areaIndex (0,2,6), true, (24481/125000)⟩⟩, ⟨.polynomial 32, [165, 19, 162, 20, 11], ⟨areaIndex (4,5,6), true, (41723/200000)⟩⟩, ⟨.polynomial 33, [27, 146, 24, 22, 13], ⟨areaIndex (0,1,7), true, (54143/200000)⟩⟩, ⟨.polynomial 33, [28, 147, 25, 23, 20], ⟨areaIndex (2,4,7), true, (387853/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,7), true, (387853/1000000)⟩, ⟨areaIndex (0,1,7), true, (54143/200000)⟩, ⟨areaIndex (4,5,6), true, (41723/200000)⟩, ⟨areaIndex (0,2,6), true, (24481/125000)⟩, ⟨areaIndex (5,1,7), true, (3691/31250)⟩, ⟨areaIndex (4,5,1), true, (25931/200000)⟩, ⟨areaIndex (0,1,6), true, (233137/1000000)⟩, ⟨areaIndex (2,4,1), true, (377093/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [24, 146, 155, 4, 18], ⟨areaIndex (2,5,7), true, (125741/500000)⟩⟩, ⟨.polynomial 48, [8, 165, 149, 11, 25, 29, 16], ⟨areaIndex (0,5,1), true, (480417/1000000)⟩⟩, ⟨.polynomial 34, [36, 166, 157, 30, 2, 167, 145], ⟨areaIndex (4,6,7), true, (146133/1000000)⟩⟩, ⟨.polynomial 35, [160, 167, 158, 1, 27, 168, 146], ⟨areaIndex (1,6,7), true, (117811/1000000)⟩⟩, ⟨.polynomial 6, [11, 164, 152, 7, 28, 172, 18], ⟨areaIndex (2,4,7), true, (97417/250000)⟩⟩, ⟨.polynomial 6, [12, 165, 153, 8, 29, 173, 20], ⟨areaIndex (0,1,6), true, (30113/125000)⟩⟩, ⟨.polynomial 7, [175, 161, 154, 9, 32, 163, 27], ⟨areaIndex (2,4,6), true, (83673/250000)⟩⟩, ⟨.polynomial 45, [35, 152, 156, 8, 15, 155, 145], ⟨areaIndex (5,1,7), true, (30539/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,7), true, (30539/250000)⟩, ⟨areaIndex (2,4,6), true, (83673/250000)⟩, ⟨areaIndex (0,1,6), true, (30113/125000)⟩, ⟨areaIndex (2,4,7), true, (97417/250000)⟩, ⟨areaIndex (1,6,7), true, (117811/1000000)⟩, ⟨areaIndex (4,6,7), true, (146133/1000000)⟩, ⟨areaIndex (0,5,1), true, (480417/1000000)⟩, ⟨areaIndex (2,5,7), true, (125741/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 36, [11, 17, 1], ⟨areaIndex (0,2,4), true, (75889/200000)⟩⟩, ⟨.polynomial 37, [12, 3, 21], ⟨areaIndex (0,2,1), true, (55839/200000)⟩⟩, ⟨.polynomial 38, [13, 170, 165], ⟨areaIndex (0,2,7), true, (47731/125000)⟩⟩, ⟨.polynomial 14, [179, 176, 13], ⟨areaIndex (0,4,5), true, (78923/200000)⟩⟩, ⟨.polynomial 17, [180, 172, 9], ⟨areaIndex (0,4,7), true, (332133/1000000)⟩⟩, ⟨.polynomial 39, [8, 37, 161], ⟨areaIndex (2,4,1), true, (97917/125000)⟩⟩, ⟨.polynomial 19, [171, 169, 10], ⟨areaIndex (2,1,7), true, (303811/1000000)⟩⟩, ⟨.polynomial 20, [163, 12, 11], ⟨areaIndex (4,1,6), true, (22309/62500)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,1,6), true, (22309/62500)⟩, ⟨areaIndex (2,1,7), true, (303811/1000000)⟩, ⟨areaIndex (2,4,1), true, (97917/125000)⟩, ⟨areaIndex (0,4,7), true, (332133/1000000)⟩, ⟨areaIndex (0,4,5), true, (78923/200000)⟩, ⟨areaIndex (0,2,7), true, (47731/125000)⟩, ⟨areaIndex (0,2,1), true, (55839/200000)⟩, ⟨areaIndex (0,2,4), true, (75889/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [8, 162, 12], ⟨areaIndex (5,1,6), true, (332967/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [156, 165, 18, 4, 156], ⟨areaIndex (0,1,7), false, (20491/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [157, 166, 19, 5, 9, 4], ⟨areaIndex (2,4,7), true, (392383/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [158, 167, 20, 6, 9, 155], ⟨areaIndex (2,1,7), false, (86787/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,7, false⟩, [37, 17, 180, 188, 2, 168], ⟨areaIndex (1,6,7), false, (145137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [157, 169, 6, 2, 12, 160], ⟨areaIndex (0,4,7), false, (371831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [158, 170, 7, 3, 158], ⟨areaIndex (2,4,7), false, (119921/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [3, 19, 178, 180, 165, 5], ⟨areaIndex (0,1,6), false, (144511/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,1,6), false, (144511/500000)⟩, ⟨areaIndex (2,4,7), false, (119921/250000)⟩, ⟨areaIndex (0,4,7), false, (371831/1000000)⟩, ⟨areaIndex (1,6,7), false, (145137/1000000)⟩, ⟨areaIndex (2,1,7), false, (86787/250000)⟩, ⟨areaIndex (2,4,7), true, (392383/1000000)⟩, ⟨areaIndex (0,1,7), false, (20491/62500)⟩, ⟨areaIndex (5,1,6), true, (332967/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [4, 20, 179, 181, 182, 23], ⟨areaIndex (2,5,6), true, (63323/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [5, 21, 180, 182, 5], ⟨areaIndex (2,1,6), false, (136337/1000000)⟩⟩, ⟨.polynomial 47, [29, 191, 1], ⟨areaIndex (0,2,5), true, (27107/50000)⟩⟩, ⟨.polynomial 1, [14, 28, 175], ⟨areaIndex (0,4,1), true, (86981/125000)⟩⟩, ⟨.polynomial 24, [6, 188, 25], ⟨areaIndex (0,4,6), false, (66349/500000)⟩⟩, ⟨.polynomial 24, [7, 197, 189], ⟨areaIndex (4,6,7), false, (185831/1000000)⟩⟩, ⟨.polynomial 2, [11, 15, 178], ⟨areaIndex (2,4,1), true, (394597/500000)⟩⟩, ⟨.polynomial 28, [3, 191, 199, 32, 9], ⟨areaIndex (0,1,6), true, (967/4000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,1,6), true, (967/4000)⟩, ⟨areaIndex (2,4,1), true, (394597/500000)⟩, ⟨areaIndex (4,6,7), false, (185831/1000000)⟩, ⟨areaIndex (0,4,6), false, (66349/500000)⟩, ⟨areaIndex (0,4,1), true, (86981/125000)⟩, ⟨areaIndex (0,2,5), true, (27107/50000)⟩, ⟨areaIndex (2,1,6), false, (136337/1000000)⟩, ⟨areaIndex (2,5,6), true, (63323/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [0, 187, 192, 189, 11], ⟨areaIndex (0,2,6), true, (214499/1000000)⟩⟩, ⟨.polynomial 32, [201, 16, 198, 17, 9], ⟨areaIndex (4,5,6), true, (44399/200000)⟩⟩, ⟨.polynomial 49, [27, 180, 189, 0, 4], ⟨areaIndex (2,5,6), true, (69649/250000)⟩⟩, ⟨.polynomial 33, [24, 183, 22, 20, 12], ⟨areaIndex (0,1,7), true, (28439/100000)⟩⟩, ⟨.polynomial 33, [25, 184, 23, 21, 18], ⟨areaIndex (2,4,7), true, (416089/1000000)⟩⟩, ⟨.polynomial 44, [22, 183, 192, 29, 16], ⟨areaIndex (2,5,7), true, (68237/250000)⟩⟩, ⟨.polynomial 48, [7, 202, 186, 11, 23, 26, 15], ⟨areaIndex (0,5,1), true, (508047/1000000)⟩⟩, ⟨.polynomial 34, [32, 203, 194, 27, 2, 204, 182], ⟨areaIndex (4,6,7), true, (154379/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,6,7), true, (154379/1000000)⟩, ⟨areaIndex (0,5,1), true, (508047/1000000)⟩, ⟨areaIndex (2,5,7), true, (68237/250000)⟩, ⟨areaIndex (2,4,7), true, (416089/1000000)⟩, ⟨areaIndex (0,1,7), true, (28439/100000)⟩, ⟨areaIndex (2,5,6), true, (69649/250000)⟩, ⟨areaIndex (4,5,6), true, (44399/200000)⟩, ⟨areaIndex (0,2,6), true, (214499/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [197, 204, 195, 1, 25, 205, 183], ⟨areaIndex (1,6,7), true, (121959/1000000)⟩⟩, ⟨.polynomial 6, [10, 201, 189, 8, 26, 209, 17], ⟨areaIndex (2,4,7), true, (420721/1000000)⟩⟩, ⟨.polynomial 6, [11, 202, 190, 9, 27, 210, 19], ⟨areaIndex (0,1,6), true, (50699/200000)⟩⟩, ⟨.polynomial 7, [15, 198, 191, 10, 30, 200, 25], ⟨areaIndex (2,4,6), true, (352443/1000000)⟩⟩, ⟨.polynomial 50, [13, 190, 192, 9, 29, 10, 21], ⟨areaIndex (5,1,6), true, (173811/500000)⟩⟩, ⟨.polynomial 36, [12, 16, 1], ⟨areaIndex (0,2,4), true, (108561/250000)⟩⟩, ⟨.polynomial 37, [13, 3, 20], ⟨areaIndex (0,2,1), true, (331657/1000000)⟩⟩, ⟨.polynomial 38, [14, 207, 202], ⟨areaIndex (0,2,7), true, (400499/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,2,7), true, (400499/1000000)⟩, ⟨areaIndex (0,2,1), true, (331657/1000000)⟩, ⟨areaIndex (0,2,4), true, (108561/250000)⟩, ⟨areaIndex (5,1,6), true, (173811/500000)⟩, ⟨areaIndex (2,4,6), true, (352443/1000000)⟩, ⟨areaIndex (0,1,6), true, (50699/200000)⟩, ⟨areaIndex (2,4,7), true, (420721/1000000)⟩, ⟨areaIndex (1,6,7), true, (121959/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [187, 216, 5], ⟨areaIndex (4,1,6), false, (203247/500000)⟩⟩, ⟨.polynomial 16, [36, 13, 197], ⟨areaIndex (0,4,1), true, (709523/1000000)⟩⟩, ⟨.polynomial 17, [218, 210, 10], ⟨areaIndex (0,4,7), true, (340379/1000000)⟩⟩, ⟨.polynomial 39, [9, 36, 199], ⟨areaIndex (2,4,1), true, (204383/250000)⟩⟩, ⟨.polynomial 51, [17, 209, 7], ⟨areaIndex (2,5,1), true, (359609/500000)⟩⟩, ⟨.polynomial 19, [210, 208, 12], ⟨areaIndex (2,1,7), true, (307959/1000000)⟩⟩, ⟨.polynomial 52, [20, 5, 9], ⟨areaIndex (4,5,1), true, (163123/1000000)⟩⟩, ⟨.polynomial 20, [203, 15, 14], ⟨areaIndex (4,1,6), true, (184669/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,1,6), true, (184669/500000)⟩, ⟨areaIndex (4,5,1), true, (163123/1000000)⟩, ⟨areaIndex (2,1,7), true, (307959/1000000)⟩, ⟨areaIndex (2,5,1), true, (359609/500000)⟩, ⟨areaIndex (2,4,1), true, (204383/250000)⟩, ⟨areaIndex (0,4,7), true, (340379/1000000)⟩, ⟨areaIndex (0,4,1), true, (709523/1000000)⟩, ⟨areaIndex (4,1,6), false, (203247/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,1, false⟩, [195, 204, 20, 5, 195], ⟨areaIndex (0,1,7), false, (31961/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [196, 205, 21, 6, 11, 5], ⟨areaIndex (2,4,7), true, (423187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [197, 206, 22, 7, 11, 194], ⟨areaIndex (2,1,7), false, (33107/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,7, false⟩, [37, 19, 219, 227, 2, 207], ⟨areaIndex (1,6,7), false, (17059/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [196, 208, 6, 2, 14, 199], ⟨areaIndex (0,4,7), false, (362453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [197, 209, 7, 3, 14, 11], ⟨areaIndex (0,1,7), true, (284483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [198, 210, 8, 4, 198], ⟨areaIndex (2,4,7), false, (29721/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [199, 211, 9, 5, 10, 8], ⟨areaIndex (5,1,7), true, (66813/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,1,7), true, (66813/500000)⟩, ⟨areaIndex (2,4,7), false, (29721/62500)⟩, ⟨areaIndex (0,1,7), true, (284483/1000000)⟩, ⟨areaIndex (0,4,7), false, (362453/1000000)⟩, ⟨areaIndex (1,6,7), false, (17059/125000)⟩, ⟨areaIndex (2,1,7), false, (33107/100000)⟩, ⟨areaIndex (2,4,7), true, (423187/1000000)⟩, ⟨areaIndex (0,1,7), false, (31961/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [5, 23, 219, 221, 206, 7], ⟨areaIndex (0,1,6), false, (139847/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [6, 24, 220, 222, 12, 27], ⟨areaIndex (2,5,6), true, (139353/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [7, 25, 221, 223, 7], ⟨areaIndex (2,1,6), false, (116111/1000000)⟩⟩, ⟨.polynomial 47, [34, 232, 1], ⟨areaIndex (0,2,5), true, (117241/200000)⟩⟩, ⟨.polynomial 1, [17, 6, 216], ⟨areaIndex (0,4,1), true, (358931/500000)⟩⟩, ⟨.polynomial 25, [233, 7, 5], ⟨areaIndex (0,5,1), true, (511109/1000000)⟩⟩, ⟨.polynomial 2, [12, 16, 218], ⟨areaIndex (2,4,1), true, (412073/500000)⟩⟩, ⟨.polynomial 53, [2, 236, 239, 1, 6], ⟨areaIndex (0,4,5), true, (1277/3125)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,5), true, (1277/3125)⟩, ⟨areaIndex (2,4,1), true, (412073/500000)⟩, ⟨areaIndex (0,5,1), true, (511109/1000000)⟩, ⟨areaIndex (0,4,1), true, (358931/500000)⟩, ⟨areaIndex (0,2,5), true, (117241/200000)⟩, ⟨areaIndex (2,1,6), false, (116111/1000000)⟩, ⟨areaIndex (2,5,6), true, (139353/500000)⟩, ⟨areaIndex (0,1,6), false, (139847/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [3, 232, 240, 10, 11], ⟨areaIndex (0,1,6), true, (128593/500000)⟩⟩, ⟨.polynomial 31, [0, 228, 233, 230, 13], ⟨areaIndex (0,2,6), true, (238637/1000000)⟩⟩, ⟨.polynomial 54, [242, 33, 234, 18, 9], ⟨areaIndex (4,6,7), true, (163359/1000000)⟩⟩, ⟨.polynomial 55, [232, 0, 230, 19, 15], ⟨areaIndex (2,4,6), true, (36301/100000)⟩⟩, ⟨.polynomial 33, [28, 224, 25, 22, 13], ⟨areaIndex (0,1,7), true, (59751/200000)⟩⟩, ⟨.polynomial 33, [29, 225, 26, 23, 20], ⟨areaIndex (2,4,7), true, (444507/1000000)⟩⟩, ⟨.polynomial 48, [7, 242, 226, 10, 24, 6, 15], ⟨areaIndex (0,5,1), true, (540457/1000000)⟩⟩, ⟨.polynomial 34, [3, 243, 234, 7, 1, 244, 222], ⟨areaIndex (4,6,7), true, (40979/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,6,7), true, (40979/250000)⟩, ⟨areaIndex (0,5,1), true, (540457/1000000)⟩, ⟨areaIndex (2,4,7), true, (444507/1000000)⟩, ⟨areaIndex (0,1,7), true, (59751/200000)⟩, ⟨areaIndex (2,4,6), true, (36301/100000)⟩, ⟨areaIndex (4,6,7), true, (163359/1000000)⟩, ⟨areaIndex (0,2,6), true, (238637/1000000)⟩, ⟨areaIndex (0,1,6), true, (128593/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [237, 244, 235, 1, 26, 245, 223], ⟨areaIndex (1,6,7), true, (63443/500000)⟩⟩, ⟨.polynomial 6, [10, 241, 229, 7, 27, 249, 18], ⟨areaIndex (0,1,6), true, (134037/500000)⟩⟩, ⟨.polynomial 37, [8, 0, 15], ⟨areaIndex (0,2,1), true, (1953/5000)⟩⟩, ⟨.polynomial 17, [251, 243, 3], ⟨areaIndex (0,4,7), true, (87479/250000)⟩⟩, ⟨.polynomial 19, [241, 239, 3], ⟨areaIndex (2,1,7), true, (156443/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [224, 233, 8, 1, 2, 221], ⟨areaIndex (2,1,7), false, (312689/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,1,7), false, (312689/1000000)⟩, ⟨areaIndex (2,1,7), true, (156443/500000)⟩, ⟨areaIndex (0,4,7), true, (87479/250000)⟩, ⟨areaIndex (0,2,1), true, (1953/5000)⟩, ⟨areaIndex (0,1,6), true, (134037/500000)⟩, ⟨areaIndex (1,6,7), true, (63443/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAEP hBHP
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
  exact false_of_endpoints (index := areaIndex (2,1,7))
    (l := 1) (u := 0) (low := (156443/500000)) (high := (312689/1000000))
    hstate27 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rpppm
