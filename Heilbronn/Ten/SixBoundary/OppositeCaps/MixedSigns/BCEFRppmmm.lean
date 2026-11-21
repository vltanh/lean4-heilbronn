module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmmm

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

open MixedSigns.BC_EF (base)

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (0,7,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf3 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (1,6,4) true) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb6 := (Bracket.fact (7,2,1) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (6,8,1) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb8 := (Bracket.fact (6,5,3) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb9 := (Bracket.fact (6,5,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,9,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,9,2) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,9,0) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,9,2) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb14 := (Bracket.fact (6,9,3) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb15 := (Bracket.fact (6,9,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb16 := (Bracket.fact (6,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb17 := (Bracket.fact (7,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 1) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 2 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 1 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,4,7) true
    change 0 < sarea (W 2) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (2,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb19 := (Bracket.fact (2,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,6,7,8⟩) ht19
      (by decide : Plucker.infer ⟨0,2,6,7,8⟩ tb19 = some (Bracket.fact (0,7,8) false))
  let tb20 := (Bracket.fact (0,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,7,8) false) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,8⟩) ht20
      (by decide : Plucker.infer ⟨2,0,4,7,8⟩ tb20 = some (Bracket.fact (2,7,8) false))
  let tb21 := (Bracket.fact (2,7,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,8), false, (27134527/55220000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,8,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (105001787101/607420000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,8), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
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
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 5 6 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (9,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (1,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 0 4 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 0 8 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,0,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (4,5,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,1,0,6) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 58, 54], ⟨areaIndex (3,4,6), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [10, 50, 20], ⟨areaIndex (0,4,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [11, 56, 51], ⟨areaIndex (4,6,8), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [12, 56, 51], ⟨areaIndex (4,7,8), false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [69, 56, 68, 60, 17], ⟨areaIndex (0,2,8), true, (107811/1000000)⟩⟩, ⟨.polynomial 4, [66, 56, 64, 60, 17], ⟨areaIndex (0,4,1), true, (6239/50000)⟩⟩, ⟨.polynomial 5, [67, 55, 62, 60, 15], ⟨areaIndex (0,3,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [68, 37, 0, 42, 18], ⟨areaIndex (3,4,6), true, (175071/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6), true, (175071/1000000)⟩, ⟨areaIndex (0,3,6), true, (120173/1000000)⟩, ⟨areaIndex (0,4,1), true, (6239/50000)⟩, ⟨areaIndex (0,2,8), true, (107811/1000000)⟩, ⟨areaIndex (4,7,8), false, (380989/1000000)⟩, ⟨areaIndex (4,6,8), false, (380989/1000000)⟩, ⟨areaIndex (0,4,6), false, (566989/1000000)⟩, ⟨areaIndex (3,4,6), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [68, 38, 1, 40, 19], ⟨areaIndex (3,5,6), true, (34271/250000)⟩⟩, ⟨.polynomial 8, [44, 37, 43, 39, 8], ⟨areaIndex (3,1,8), true, (102967/1000000)⟩⟩, ⟨.polynomial 9, [71, 30, 63, 2, 8], ⟨areaIndex (3,4,7), true, (35637/250000)⟩⟩, ⟨.polynomial 10, [24, 8, 65, 45, 63], ⟨areaIndex (3,4,6), false, (52923/125000)⟩⟩, ⟨.polynomial 11, [71, 29, 62, 44, 13], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 12, [6, 35, 67, 43, 1], ⟨areaIndex (0,1,6), true, (5619/40000)⟩⟩, ⟨.polynomial 13, [7, 32, 68, 41, 2], ⟨areaIndex (0,6,9), true, (5619/40000)⟩⟩, ⟨.polynomial 14, [68, 52, 63, 56, 11], ⟨areaIndex (0,2,7), true, (8513/62500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,2,7), true, (8513/62500)⟩, ⟨areaIndex (0,6,9), true, (5619/40000)⟩, ⟨areaIndex (0,1,6), true, (5619/40000)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (3,4,6), false, (52923/125000)⟩, ⟨areaIndex (3,4,7), true, (35637/250000)⟩, ⟨areaIndex (3,1,8), true, (102967/1000000)⟩, ⟨areaIndex (3,5,6), true, (34271/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [11, 50, 68, 60, 19], ⟨areaIndex (0,3,8), true, (14123/125000)⟩⟩, ⟨.polynomial 16, [47, 69, 45, 11, 7, 71, 30], ⟨areaIndex (1,6,8), true, (2499/20000)⟩⟩, ⟨.polynomial 17, [54, 4, 43, 11, 50, 72, 20], ⟨areaIndex (0,5,6), true, (6873/40000)⟩⟩, ⟨.polynomial 18, [54, 68, 41, 2, 49, 71, 25], ⟨areaIndex (3,4,6), true, (44999/250000)⟩⟩, ⟨.polynomial 18, [55, 69, 42, 3, 50, 72, 8], ⟨areaIndex (0,1,8), true, (80031/250000)⟩⟩, ⟨.polynomial 19, [14, 62, 50, 85, 78, 63, 26], ⟨areaIndex (0,6,7), true, (47781/500000)⟩⟩, ⟨.polynomial 20, [4, 86, 71, 65, 1, 64, 25], ⟨areaIndex (0,1,6), true, (31547/200000)⟩⟩, ⟨.polynomial 21, [20, 35, 77, 54, 72, 59, 75], ⟨areaIndex (3,5,6), false, (106809/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,6), false, (106809/250000)⟩, ⟨areaIndex (0,1,6), true, (31547/200000)⟩, ⟨areaIndex (0,6,7), true, (47781/500000)⟩, ⟨areaIndex (0,1,8), true, (80031/250000)⟩, ⟨areaIndex (3,4,6), true, (44999/250000)⟩, ⟨areaIndex (0,5,6), true, (6873/40000)⟩, ⟨areaIndex (1,6,8), true, (2499/20000)⟩, ⟨areaIndex (0,3,8), true, (14123/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [78, 14, 73, 59, 76, 54, 35], ⟨areaIndex (4,6,8), true, (1609/8000)⟩⟩, ⟨.polynomial 22, [79, 15, 74, 60, 77, 55, 22], ⟨areaIndex (0,3,1), true, (34841/100000)⟩⟩, ⟨.polynomial 23, [58, 79, 13, 15, 0, 49, 38], ⟨areaIndex (4,1,7), true, (97419/1000000)⟩⟩, ⟨.polynomial 24, [61, 8, 79, 18, 10, 51, 40], ⟨areaIndex (5,6,8), true, (169943/1000000)⟩⟩, ⟨.polynomial 25, [62, 5, 80, 58, 11, 50, 41], ⟨areaIndex (1,6,8), true, (131931/1000000)⟩⟩, ⟨.polynomial 26, [63, 7, 81, 58, 12, 49, 42], ⟨areaIndex (6,7,8), true, (25001/250000)⟩⟩, ⟨.polynomial 27, [62, 69, 70, 59, 77, 46, 34], ⟨areaIndex (1,6,7), true, (23581/200000)⟩⟩, ⟨.polynomial 28, [65, 16, 83, 58, 14, 49, 44], ⟨areaIndex (6,8,9), true, (65009/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (6,8,9), true, (65009/500000)⟩, ⟨areaIndex (1,6,7), true, (23581/200000)⟩, ⟨areaIndex (6,7,8), true, (25001/250000)⟩, ⟨areaIndex (1,6,8), true, (131931/1000000)⟩, ⟨areaIndex (5,6,8), true, (169943/1000000)⟩, ⟨areaIndex (4,1,7), true, (97419/1000000)⟩, ⟨areaIndex (0,3,1), true, (34841/100000)⟩, ⟨areaIndex (4,6,8), true, (1609/8000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [16, 85, 73], ⟨areaIndex (0,2,4), true, (10069/31250)⟩⟩, ⟨.polynomial 30, [26, 14, 24], ⟨areaIndex (0,3,5), true, (214541/500000)⟩⟩, ⟨.polynomial 31, [86, 41, 34], ⟨areaIndex (0,4,5), false, (168471/250000)⟩⟩, ⟨.polynomial 32, [88, 13, 55], ⟨areaIndex (0,4,6), true, (140781/500000)⟩⟩, ⟨.polynomial 33, [45, 85, 11], ⟨areaIndex (0,4,6), false, (28679/62500)⟩⟩, ⟨.polynomial 33, [1, 46, 86], ⟨areaIndex (4,6,8), false, (378427/1000000)⟩⟩, ⟨.polynomial 34, [19, 87, 10], ⟨areaIndex (0,5,8), true, (27173/62500)⟩⟩, ⟨.polynomial 35, [16, 88, 10], ⟨areaIndex (0,1,8), true, (191333/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,1,8), true, (191333/500000)⟩, ⟨areaIndex (0,5,8), true, (27173/62500)⟩, ⟨areaIndex (4,6,8), false, (378427/1000000)⟩, ⟨areaIndex (0,4,6), false, (28679/62500)⟩, ⟨areaIndex (0,4,6), true, (140781/500000)⟩, ⟨areaIndex (0,4,5), false, (168471/250000)⟩, ⟨areaIndex (0,3,5), true, (214541/500000)⟩, ⟨areaIndex (0,2,4), true, (10069/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [18, 89, 10], ⟨areaIndex (0,7,8), true, (144283/500000)⟩⟩, ⟨.polynomial 37, [90, 26, 9], ⟨areaIndex (0,8,9), true, (363493/1000000)⟩⟩, ⟨.polynomial 38, [88, 84, 22], ⟨areaIndex (2,3,4), true, (91499/250000)⟩⟩, ⟨.polynomial 39, [16, 63, 12], ⟨areaIndex (4,1,6), true, (77081/250000)⟩⟩, ⟨.polynomial 40, [68, 20], ⟨areaIndex (3,4,5), true, (162481/1000000)⟩⟩, ⟨.polynomial 41, [2], ⟨areaIndex (2,3,1), true, (91499/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [57, 76, 23, 39, 12, 78], ⟨areaIndex (3,5,6), true, (137741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [58, 77, 24, 40, 5, 73, 62], ⟨areaIndex (6,8,9), true, (26223/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (6,8,9), true, (26223/200000)⟩, ⟨areaIndex (3,5,6), true, (137741/1000000)⟩, ⟨areaIndex (2,3,1), true, (91499/250000)⟩, ⟨areaIndex (3,4,5), true, (162481/1000000)⟩, ⟨areaIndex (4,1,6), true, (77081/250000)⟩, ⟨areaIndex (2,3,4), true, (91499/250000)⟩, ⟨areaIndex (0,8,9), true, (363493/1000000)⟩, ⟨areaIndex (0,7,8), true, (144283/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [11, 68, 26, 101, 100, 23], ⟨areaIndex (4,7,8), true, (90709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [58, 24, 98, 13, 110, 32], ⟨areaIndex (0,3,6), true, (63981/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [59, 25, 99, 14, 44, 10], ⟨areaIndex (0,1,6), true, (317/2000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [60, 26, 100, 15, 64, 85], ⟨areaIndex (3,4,6), false, (96761/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [61, 27, 101, 16, 64, 7, 83], ⟨areaIndex (3,5,6), false, (192827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [62, 28, 102, 17, 63, 86, 79], ⟨areaIndex (3,6,9), false, (365693/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [63, 29, 103, 18, 19, 54], ⟨areaIndex (4,5,6), false, (104483/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [64, 6, 14, 108, 64], ⟨areaIndex (0,7,8), false, (478571/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,8), false, (478571/1000000)⟩, ⟨areaIndex (4,5,6), false, (104483/200000)⟩, ⟨areaIndex (3,6,9), false, (365693/1000000)⟩, ⟨areaIndex (3,5,6), false, (192827/500000)⟩, ⟨areaIndex (3,4,6), false, (96761/250000)⟩, ⟨areaIndex (0,1,6), true, (317/2000)⟩, ⟨areaIndex (0,3,6), true, (63981/500000)⟩, ⟨areaIndex (4,7,8), true, (90709/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [65, 7, 15, 109, 69, 90], ⟨areaIndex (3,4,7), false, (16101/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 27, 106, 35, 122, 102, 101], ⟨areaIndex (2,3,6), true, (25829/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [61, 33, 96, 100, 121, 113, 19], ⟨areaIndex (0,5,6), true, (199293/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [4, 75, 79, 82, 26, 122, 121], ⟨areaIndex (0,2,7), true, (2917/20000)⟩⟩, ⟨.polynomial 42, [0, 113, 101], ⟨areaIndex (0,2,4), true, (6637/20000)⟩⟩, ⟨.polynomial 43, [11, 2, 14], ⟨areaIndex (0,3,5), true, (116249/250000)⟩⟩, ⟨.polynomial 44, [12, 11, 92], ⟨areaIndex (0,3,1), true, (189731/500000)⟩⟩, ⟨.polynomial 45, [13, 41, 92], ⟨areaIndex (0,3,7), true, (79131/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,7), true, (79131/250000)⟩, ⟨areaIndex (0,3,1), true, (189731/500000)⟩, ⟨areaIndex (0,3,5), true, (116249/250000)⟩, ⟨areaIndex (0,2,4), true, (6637/20000)⟩, ⟨areaIndex (0,2,7), true, (2917/20000)⟩, ⟨areaIndex (0,5,6), true, (199293/1000000)⟩, ⟨areaIndex (2,3,6), true, (25829/200000)⟩, ⟨areaIndex (3,4,7), false, (16101/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [6, 103, 93], ⟨areaIndex (2,3,7), true, (63029/200000)⟩⟩, ⟨.polynomial 3, [130, 117, 4, 48, 78], ⟨areaIndex (0,2,8), true, (3799/31250)⟩⟩, ⟨.polynomial 6, [127, 96, 16, 101, 77], ⟨areaIndex (3,4,6), true, (2251/12500)⟩⟩, ⟨.polynomial 7, [5, 97, 17, 99, 78], ⟨areaIndex (3,5,6), true, (147811/1000000)⟩⟩, ⟨.polynomial 47, [100, 96, 99, 98, 15], ⟨areaIndex (3,1,8), true, (62387/500000)⟩⟩, ⟨.polynomial 9, [130, 89, 122, 2, 32], ⟨areaIndex (3,4,7), true, (177153/1000000)⟩⟩, ⟨.polynomial 11, [7, 87, 120, 102, 71], ⟨areaIndex (0,5,1), true, (108349/1000000)⟩⟩, ⟨.polynomial 48, [21, 95, 35, 3, 19], ⟨areaIndex (0,5,6), true, (24971/125000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,6), true, (24971/125000)⟩, ⟨areaIndex (0,5,1), true, (108349/1000000)⟩, ⟨areaIndex (3,4,7), true, (177153/1000000)⟩, ⟨areaIndex (3,1,8), true, (62387/500000)⟩, ⟨areaIndex (3,5,6), true, (147811/1000000)⟩, ⟨areaIndex (3,4,6), true, (2251/12500)⟩, ⟨areaIndex (0,2,8), true, (3799/31250)⟩, ⟨areaIndex (2,3,7), true, (63029/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [36, 24, 121, 90, 34], ⟨areaIndex (0,6,9), true, (166119/1000000)⟩⟩, ⟨.polynomial 50, [9, 114, 126, 8, 16], ⟨areaIndex (0,2,7), true, (145941/1000000)⟩⟩, ⟨.polynomial 15, [8, 108, 126, 118, 77], ⟨areaIndex (0,3,8), true, (57461/500000)⟩⟩, ⟨.polynomial 51, [95, 0, 104, 127, 5, 124, 19], ⟨areaIndex (3,4,6), true, (95811/500000)⟩⟩, ⟨.polynomial 52, [13, 118, 106, 15, 26, 119, 81], ⟨areaIndex (0,1,6), true, (4563/25000)⟩⟩, ⟨.polynomial 19, [27, 118, 106, 16, 13, 119, 82], ⟨areaIndex (0,6,7), true, (54697/500000)⟩⟩, ⟨.polynomial 22, [42, 9, 127, 113, 130, 108, 89], ⟨areaIndex (4,6,8), true, (52707/250000)⟩⟩, ⟨.polynomial 23, [111, 132, 8, 9, 16, 102, 91], ⟨areaIndex (4,1,7), true, (53597/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,1,7), true, (53597/500000)⟩, ⟨areaIndex (4,6,8), true, (52707/250000)⟩, ⟨areaIndex (0,6,7), true, (54697/500000)⟩, ⟨areaIndex (0,1,6), true, (4563/25000)⟩, ⟨areaIndex (3,4,6), true, (95811/500000)⟩, ⟨areaIndex (0,3,8), true, (57461/500000)⟩, ⟨areaIndex (0,2,7), true, (145941/1000000)⟩, ⟨areaIndex (0,6,9), true, (166119/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [114, 8, 132, 12, 5, 104, 93], ⟨areaIndex (5,6,8), true, (182553/1000000)⟩⟩, ⟨.polynomial 25, [115, 4, 133, 111, 6, 37, 94], ⟨areaIndex (1,6,8), true, (17417/125000)⟩⟩, ⟨.polynomial 26, [116, 4, 134, 111, 7, 102, 95], ⟨areaIndex (6,7,8), true, (101751/1000000)⟩⟩, ⟨.polynomial 27, [115, 122, 123, 112, 37, 99, 87], ⟨areaIndex (1,6,7), true, (128649/1000000)⟩⟩, ⟨.polynomial 28, [118, 11, 136, 111, 9, 102, 97], ⟨areaIndex (6,8,9), true, (2086/15625)⟩⟩, ⟨.polynomial 29, [11, 138, 126], ⟨areaIndex (0,2,4), true, (331941/1000000)⟩⟩, ⟨.polynomial 53, [99, 139, 16], ⟨areaIndex (0,3,7), false, (569177/1000000)⟩⟩, ⟨.polynomial 30, [37, 15, 19], ⟨areaIndex (0,3,5), true, (475541/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,5), true, (475541/1000000)⟩, ⟨areaIndex (0,3,7), false, (569177/1000000)⟩, ⟨areaIndex (0,2,4), true, (331941/1000000)⟩, ⟨areaIndex (6,8,9), true, (2086/15625)⟩, ⟨areaIndex (1,6,7), true, (128649/1000000)⟩, ⟨areaIndex (6,7,8), true, (101751/1000000)⟩, ⟨areaIndex (1,6,8), true, (17417/125000)⟩, ⟨areaIndex (5,6,8), true, (182553/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [141, 10, 108], ⟨areaIndex (0,4,6), true, (147697/500000)⟩⟩, ⟨.polynomial 33, [98, 138, 10], ⟨areaIndex (0,4,6), false, (449161/1000000)⟩⟩, ⟨.polynomial 33, [1, 99, 139], ⟨areaIndex (4,6,8), false, (72919/200000)⟩⟩, ⟨.polynomial 34, [19, 140, 10], ⟨areaIndex (0,5,8), true, (475321/1000000)⟩⟩, ⟨.polynomial 35, [15, 141, 10], ⟨areaIndex (0,1,8), true, (51857/125000)⟩⟩, ⟨.polynomial 36, [15, 142, 10], ⟨areaIndex (0,7,8), true, (60829/200000)⟩⟩, ⟨.polynomial 37, [143, 21, 9], ⟨areaIndex (0,8,9), true, (392623/1000000)⟩⟩, ⟨.polynomial 38, [37, 137, 19], ⟨areaIndex (2,3,4), true, (413767/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,4), true, (413767/1000000)⟩, ⟨areaIndex (0,8,9), true, (392623/1000000)⟩, ⟨areaIndex (0,7,8), true, (60829/200000)⟩, ⟨areaIndex (0,1,8), true, (51857/125000)⟩, ⟨areaIndex (0,5,8), true, (475321/1000000)⟩, ⟨areaIndex (4,6,8), false, (72919/200000)⟩, ⟨areaIndex (0,4,6), false, (449161/1000000)⟩, ⟨areaIndex (0,4,6), true, (147697/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 39, [16, 116, 12], ⟨areaIndex (4,1,6), true, (328843/1000000)⟩⟩, ⟨.polynomial 54, [115, 7], ⟨areaIndex (0,4,9), true, (156501/1000000)⟩⟩, ⟨.polynomial 40, [122, 45], ⟨areaIndex (3,4,5), true, (173821/1000000)⟩⟩, ⟨.polynomial 55, [117, 45], ⟨areaIndex (3,4,9), true, (35853/200000)⟩⟩, ⟨.polynomial 41, [4], ⟨areaIndex (2,3,1), true, (413767/1000000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,5,1), false, (826179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [113, 132, 25, 52, 14, 134], ⟨areaIndex (3,5,6), true, (149297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [114, 133, 26, 53, 8, 129, 118], ⟨areaIndex (6,8,9), true, (6761/50000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (6,8,9), true, (6761/50000)⟩, ⟨areaIndex (3,5,6), true, (149297/1000000)⟩, ⟨areaIndex (3,5,1), false, (826179/1000000)⟩, ⟨areaIndex (2,3,1), true, (413767/1000000)⟩, ⟨areaIndex (3,4,9), true, (35853/200000)⟩, ⟨areaIndex (3,4,5), true, (173821/1000000)⟩, ⟨areaIndex (0,4,9), true, (156501/1000000)⟩, ⟨areaIndex (4,1,6), true, (328843/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [17, 133, 26, 54, 156, 138, 55], ⟨areaIndex (4,6,8), true, (211077/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [15, 125, 27, 158, 157, 0], ⟨areaIndex (4,7,8), true, (93699/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [115, 1, 155, 17, 167, 31], ⟨areaIndex (0,3,6), true, (130797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [116, 2, 156, 18, 116], ⟨areaIndex (0,4,6), false, (28057/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [117, 3, 157, 19, 163, 16], ⟨areaIndex (0,5,6), true, (20631/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [118, 4, 158, 20, 11, 14], ⟨areaIndex (0,6,9), true, (173353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [119, 5, 159, 21, 123, 144], ⟨areaIndex (3,4,6), false, (369917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [120, 6, 160, 22, 123, 12, 142], ⟨areaIndex (3,5,6), false, (91611/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,5,6), false, (91611/250000)⟩, ⟨areaIndex (3,4,6), false, (369917/1000000)⟩, ⟨areaIndex (0,6,9), true, (173353/1000000)⟩, ⟨areaIndex (0,5,6), true, (20631/100000)⟩, ⟨areaIndex (0,4,6), false, (28057/62500)⟩, ⟨areaIndex (0,3,6), true, (130797/1000000)⟩, ⟨areaIndex (4,7,8), true, (93699/500000)⟩, ⟨areaIndex (4,6,8), true, (211077/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [121, 7, 161, 23, 122, 12, 138], ⟨areaIndex (3,6,9), false, (347777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,2, false⟩, [122, 7, 19, 166, 27, 47], ⟨areaIndex (0,2,7), true, (149091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [123, 8, 20, 167, 123], ⟨areaIndex (0,7,8), false, (472591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [124, 9, 21, 168, 128, 149], ⟨areaIndex (3,4,7), false, (9629/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 33, 165, 38, 181, 51, 160], ⟨areaIndex (2,3,6), true, (27343/200000)⟩⟩, ⟨.polynomial 42, [3, 170, 158], ⟨areaIndex (0,2,4), true, (335091/1000000)⟩⟩, ⟨.polynomial 43, [11, 9, 15], ⟨areaIndex (0,3,5), true, (121601/250000)⟩⟩, ⟨.polynomial 44, [12, 42, 149], ⟨areaIndex (0,3,1), true, (406317/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,1), true, (406317/1000000)⟩, ⟨areaIndex (0,3,5), true, (121601/250000)⟩, ⟨areaIndex (0,2,4), true, (335091/1000000)⟩, ⟨areaIndex (2,3,6), true, (27343/200000)⟩, ⟨areaIndex (3,4,7), false, (9629/25000)⟩, ⟨areaIndex (0,7,8), false, (472591/1000000)⟩, ⟨areaIndex (0,2,7), true, (149091/1000000)⟩, ⟨areaIndex (3,6,9), false, (347777/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [13, 42, 149], ⟨areaIndex (0,3,7), true, (333191/1000000)⟩⟩, ⟨.polynomial 57, [14, 11, 148], ⟨areaIndex (0,3,9), true, (7943/20000)⟩⟩, ⟨.polynomial 46, [5, 161, 151], ⟨areaIndex (2,3,7), true, (64543/200000)⟩⟩, ⟨.polynomial 3, [188, 175, 5, 48, 136], ⟨areaIndex (0,2,8), true, (61389/500000)⟩⟩, ⟨.polynomial 7, [5, 154, 17, 156, 135], ⟨areaIndex (3,5,6), true, (152651/1000000)⟩⟩, ⟨.polynomial 47, [157, 153, 156, 155, 13], ⟨areaIndex (3,1,8), true, (26263/200000)⟩⟩, ⟨.polynomial 9, [187, 146, 179, 50, 18], ⟨areaIndex (3,4,7), true, (11467/62500)⟩⟩, ⟨.polynomial 11, [7, 144, 177, 159, 128], ⟨areaIndex (0,5,1), true, (3499/31250)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,5,1), true, (3499/31250)⟩, ⟨areaIndex (3,4,7), true, (11467/62500)⟩, ⟨areaIndex (3,1,8), true, (26263/200000)⟩, ⟨areaIndex (3,5,6), true, (152651/1000000)⟩, ⟨areaIndex (0,2,8), true, (61389/500000)⟩, ⟨areaIndex (2,3,7), true, (64543/200000)⟩, ⟨areaIndex (0,3,9), true, (7943/20000)⟩, ⟨areaIndex (0,3,7), true, (333191/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [21, 152, 39, 3, 17], ⟨areaIndex (0,5,6), true, (55137/250000)⟩⟩, ⟨.polynomial 58, [40, 47, 178, 32, 38], ⟨areaIndex (0,1,6), true, (19677/100000)⟩⟩, ⟨.polynomial 49, [41, 26, 179, 148, 39], ⟨areaIndex (0,6,9), true, (180721/1000000)⟩⟩, ⟨.polynomial 50, [10, 172, 184, 8, 15], ⟨areaIndex (0,2,7), true, (158373/1000000)⟩⟩, ⟨.polynomial 15, [8, 166, 184, 176, 135], ⟨areaIndex (0,3,8), true, (115093/1000000)⟩⟩, ⟨.polynomial 59, [34, 40, 158, 0, 165, 185, 140], ⟨areaIndex (3,4,1), true, (434539/1000000)⟩⟩, ⟨.polynomial 51, [154, 1, 163, 186, 7, 183, 19], ⟨areaIndex (3,4,6), true, (48831/250000)⟩⟩, ⟨.polynomial 19, [28, 176, 164, 17, 14, 177, 140], ⟨areaIndex (0,6,7), true, (112599/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,6,7), true, (112599/1000000)⟩, ⟨areaIndex (3,4,6), true, (48831/250000)⟩, ⟨areaIndex (3,4,1), true, (434539/1000000)⟩, ⟨areaIndex (0,3,8), true, (115093/1000000)⟩, ⟨areaIndex (0,2,7), true, (158373/1000000)⟩, ⟨areaIndex (0,6,9), true, (180721/1000000)⟩, ⟨areaIndex (0,1,6), true, (19677/100000)⟩, ⟨areaIndex (0,5,6), true, (55137/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [45, 147, 185, 2, 188, 166, 47], ⟨areaIndex (3,1,8), false, (459301/1000000)⟩⟩, ⟨.polynomial 22, [48, 11, 186, 3, 189, 167, 148], ⟨areaIndex (4,6,8), true, (217797/1000000)⟩⟩, ⟨.polynomial 23, [170, 191, 10, 11, 18, 161, 150], ⟨areaIndex (4,1,7), true, (55791/500000)⟩⟩, ⟨.polynomial 60, [200, 156, 39, 11, 17, 164, 37], ⟨areaIndex (0,4,9), true, (80893/500000)⟩⟩, ⟨.polynomial 24, [174, 11, 192, 15, 7, 164, 153], ⟨areaIndex (5,6,8), true, (94457/500000)⟩⟩, ⟨.polynomial 25, [175, 11, 193, 171, 8, 44, 154], ⟨areaIndex (1,6,8), true, (8987/62500)⟩⟩, ⟨.polynomial 26, [176, 6, 194, 171, 9, 162, 155], ⟨areaIndex (6,7,8), true, (817/8000)⟩⟩, ⟨.polynomial 27, [175, 182, 183, 172, 42, 159, 147], ⟨areaIndex (1,6,7), true, (2691/20000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,6,7), true, (2691/20000)⟩, ⟨areaIndex (6,7,8), true, (817/8000)⟩, ⟨areaIndex (1,6,8), true, (8987/62500)⟩, ⟨areaIndex (5,6,8), true, (94457/500000)⟩, ⟨areaIndex (0,4,9), true, (80893/500000)⟩, ⟨areaIndex (4,1,7), true, (55791/500000)⟩, ⟨areaIndex (4,6,8), true, (217797/1000000)⟩, ⟨areaIndex (3,1,8), false, (459301/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [12, 197, 185], ⟨areaIndex (0,2,4), true, (344373/1000000)⟩⟩, ⟨.polynomial 30, [38, 16, 20], ⟨areaIndex (0,3,5), true, (125999/250000)⟩⟩, ⟨.polynomial 32, [199, 10, 166], ⟨areaIndex (0,4,6), true, (298599/1000000)⟩⟩, ⟨.polynomial 33, [156, 196, 9], ⟨areaIndex (0,4,6), false, (27637/62500)⟩⟩, ⟨.polynomial 33, [1, 157, 197], ⟨areaIndex (4,6,8), false, (36139/100000)⟩⟩, ⟨.polynomial 34, [20, 198, 8], ⟨areaIndex (0,5,8), true, (251231/500000)⟩⟩, ⟨.polynomial 35, [20, 199, 8], ⟨areaIndex (0,1,8), true, (216781/500000)⟩⟩, ⟨.polynomial 36, [15, 200, 8], ⟨areaIndex (0,7,8), true, (76931/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,7,8), true, (76931/250000)⟩, ⟨areaIndex (0,1,8), true, (216781/500000)⟩, ⟨areaIndex (0,5,8), true, (251231/500000)⟩, ⟨areaIndex (4,6,8), false, (36139/100000)⟩, ⟨areaIndex (0,4,6), false, (27637/62500)⟩, ⟨areaIndex (0,4,6), true, (298599/1000000)⟩, ⟨areaIndex (0,3,5), true, (125999/250000)⟩, ⟨areaIndex (0,2,4), true, (344373/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [201, 21, 48], ⟨areaIndex (0,8,9), true, (408941/1000000)⟩⟩, ⟨.polynomial 38, [36, 195, 18], ⟨areaIndex (2,3,4), true, (425039/1000000)⟩⟩, ⟨.polynomial 39, [15, 174, 10], ⟨areaIndex (4,1,6), true, (84783/250000)⟩⟩, ⟨.polynomial 61, [187, 18], ⟨areaIndex (5,1,8), true, (46773/200000)⟩⟩, ⟨.polynomial 40, [180, 44], ⟨areaIndex (3,4,5), true, (8953/50000)⟩⟩, ⟨.polynomial 55, [175, 44], ⟨areaIndex (3,4,9), true, (184151/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨areaIndex (2,3,1), true, (425039/1000000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,5,1), false, (41047/50000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,5,1), false, (41047/50000)⟩, ⟨areaIndex (2,3,1), true, (425039/1000000)⟩, ⟨areaIndex (3,4,9), true, (184151/1000000)⟩, ⟨areaIndex (3,4,5), true, (8953/50000)⟩, ⟨areaIndex (5,1,8), true, (46773/200000)⟩, ⟨areaIndex (4,1,6), true, (84783/250000)⟩, ⟨areaIndex (2,3,4), true, (425039/1000000)⟩, ⟨areaIndex (0,8,9), true, (408941/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [171, 190, 30, 53, 14, 192], ⟨areaIndex (3,5,6), true, (15513/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [172, 191, 31, 54, 8, 187, 176], ⟨areaIndex (6,8,9), true, (137519/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [14, 182, 26, 215, 223, 27], ⟨areaIndex (3,4,7), true, (93519/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,6, false⟩, [15, 183, 27, 216, 56, 52], ⟨areaIndex (3,6,7), false, (18681/100000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [16, 184, 28, 217, 216, 26], ⟨areaIndex (4,7,8), true, (38353/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [174, 27, 214, 18, 226, 32], ⟨areaIndex (0,3,6), true, (65677/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [175, 28, 215, 19, 26, 13], ⟨areaIndex (0,6,9), true, (45537/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [176, 29, 216, 20, 180, 201], ⟨areaIndex (3,4,6), false, (365949/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,6), false, (365949/1000000)⟩, ⟨areaIndex (0,6,9), true, (45537/250000)⟩, ⟨areaIndex (0,3,6), true, (65677/500000)⟩, ⟨areaIndex (4,7,8), true, (38353/200000)⟩, ⟨areaIndex (3,6,7), false, (18681/100000)⟩, ⟨areaIndex (3,4,7), true, (93519/500000)⟩, ⟨areaIndex (6,8,9), true, (137519/1000000)⟩, ⟨areaIndex (3,5,6), true, (15513/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [177, 30, 217, 21, 180, 11, 199], ⟨areaIndex (3,5,6), false, (36167/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [178, 31, 218, 22, 179, 11, 195], ⟨areaIndex (3,6,9), false, (68641/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [179, 5, 18, 223, 179], ⟨areaIndex (0,7,8), false, (7316/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [180, 6, 19, 224, 184, 205], ⟨areaIndex (3,4,7), false, (381171/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 29, 221, 36, 237, 49, 216], ⟨areaIndex (2,3,6), true, (69313/500000)⟩⟩, ⟨.polynomial 43, [7, 44, 12], ⟨areaIndex (0,3,5), true, (63379/125000)⟩⟩, ⟨.polynomial 44, [8, 44, 204], ⟨areaIndex (0,3,1), true, (105281/250000)⟩⟩, ⟨.polynomial 45, [9, 39, 204], ⟨areaIndex (0,3,7), true, (336953/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,7), true, (336953/1000000)⟩, ⟨areaIndex (0,3,1), true, (105281/250000)⟩, ⟨areaIndex (0,3,5), true, (63379/125000)⟩, ⟨areaIndex (2,3,6), true, (69313/500000)⟩, ⟨areaIndex (3,4,7), false, (381171/1000000)⟩, ⟨areaIndex (0,7,8), false, (7316/15625)⟩, ⟨areaIndex (3,6,9), false, (68641/200000)⟩, ⟨areaIndex (3,5,6), false, (36167/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 57, [10, 9, 203], ⟨areaIndex (0,3,9), true, (203251/500000)⟩⟩, ⟨.polynomial 62, [4, 219, 42], ⟨areaIndex (2,3,4), true, (8539/20000)⟩⟩, ⟨.polynomial 46, [5, 217, 207], ⟨areaIndex (2,3,7), true, (162313/500000)⟩⟩, ⟨.polynomial 3, [244, 231, 34, 46, 192], ⟨areaIndex (0,2,8), true, (124119/1000000)⟩⟩, ⟨.polynomial 7, [6, 210, 14, 212, 191], ⟨areaIndex (3,5,6), true, (38979/250000)⟩⟩, ⟨.polynomial 8, [47, 209, 215, 211, 13], ⟨areaIndex (3,1,8), true, (26813/200000)⟩⟩, ⟨.polynomial 11, [7, 199, 232, 214, 183], ⟨areaIndex (0,5,1), true, (28491/250000)⟩⟩, ⟨.polynomial 63, [32, 200, 233, 27, 191], ⟨areaIndex (1,8,9), true, (2939/31250)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,8,9), true, (2939/31250)⟩, ⟨areaIndex (0,5,1), true, (28491/250000)⟩, ⟨areaIndex (3,1,8), true, (26813/200000)⟩, ⟨areaIndex (3,5,6), true, (38979/250000)⟩, ⟨areaIndex (0,2,8), true, (124119/1000000)⟩, ⟨areaIndex (2,3,7), true, (162313/500000)⟩, ⟨areaIndex (2,3,4), true, (8539/20000)⟩, ⟨areaIndex (0,3,9), true, (203251/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [37, 43, 233, 208, 35], ⟨areaIndex (0,5,6), true, (14243/62500)⟩⟩, ⟨.polynomial 58, [38, 43, 234, 30, 36], ⟨areaIndex (0,1,6), true, (644/3125)⟩⟩, ⟨.polynomial 49, [39, 24, 235, 204, 37], ⟨areaIndex (0,6,9), true, (185423/1000000)⟩⟩, ⟨.polynomial 65, [14, 203, 226, 6, 23], ⟨areaIndex (2,5,6), true, (18329/125000)⟩⟩, ⟨.polynomial 50, [12, 229, 241, 9, 16], ⟨areaIndex (0,2,7), true, (32283/200000)⟩⟩, ⟨.polynomial 15, [9, 223, 241, 233, 192], ⟨areaIndex (0,3,8), true, (57641/500000)⟩⟩, ⟨.polynomial 66, [2, 243, 206, 45, 229, 245, 42], ⟨areaIndex (2,5,7), true, (137057/1000000)⟩⟩, ⟨.polynomial 67, [207, 11, 230, 41, 0, 240, 20], ⟨areaIndex (2,5,6), true, (6067/40000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,6), true, (6067/40000)⟩, ⟨areaIndex (2,5,7), true, (137057/1000000)⟩, ⟨areaIndex (0,3,8), true, (57641/500000)⟩, ⟨areaIndex (0,2,7), true, (32283/200000)⟩, ⟨areaIndex (2,5,6), true, (18329/125000)⟩, ⟨areaIndex (0,6,9), true, (185423/1000000)⟩, ⟨areaIndex (0,1,6), true, (644/3125)⟩, ⟨areaIndex (0,5,6), true, (14243/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 59, [35, 41, 217, 2, 224, 244, 199], ⟨areaIndex (3,4,1), true, (440867/1000000)⟩⟩, ⟨.polynomial 51, [213, 3, 222, 245, 30, 242, 22], ⟨areaIndex (3,4,6), true, (197891/1000000)⟩⟩, ⟨.polynomial 19, [28, 235, 223, 49, 18, 236, 199], ⟨areaIndex (0,6,7), true, (22903/200000)⟩⟩, ⟨.polynomial 22, [46, 206, 244, 2, 247, 225, 48], ⟨areaIndex (3,1,8), false, (445317/1000000)⟩⟩, ⟨.polynomial 22, [49, 14, 245, 3, 248, 226, 207], ⟨areaIndex (4,6,8), true, (22057/100000)⟩⟩, ⟨.polynomial 23, [229, 250, 14, 34, 22, 220, 209], ⟨areaIndex (4,1,7), true, (22807/200000)⟩⟩, ⟨.polynomial 60, [259, 215, 40, 15, 21, 223, 38], ⟨areaIndex (0,4,9), true, (165339/1000000)⟩⟩, ⟨.polynomial 24, [233, 14, 251, 18, 9, 223, 212], ⟨areaIndex (5,6,8), true, (19249/100000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,8), true, (19249/100000)⟩, ⟨areaIndex (0,4,9), true, (165339/1000000)⟩, ⟨areaIndex (4,1,7), true, (22807/200000)⟩, ⟨areaIndex (4,6,8), true, (22057/100000)⟩, ⟨areaIndex (3,1,8), false, (445317/1000000)⟩, ⟨areaIndex (0,6,7), true, (22903/200000)⟩, ⟨areaIndex (3,4,6), true, (197891/1000000)⟩, ⟨areaIndex (3,4,1), true, (440867/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [234, 14, 252, 230, 10, 45, 213], ⟨areaIndex (1,6,8), true, (146311/1000000)⟩⟩, ⟨.polynomial 26, [235, 6, 253, 230, 11, 221, 214], ⟨areaIndex (6,7,8), true, (102359/1000000)⟩⟩, ⟨.polynomial 27, [234, 241, 242, 231, 43, 218, 206], ⟨areaIndex (1,6,7), true, (67971/500000)⟩⟩, ⟨.polynomial 68, [268, 6, 25, 252, 58, 231, 216], ⟨areaIndex (2,6,8), true, (6869/62500)⟩⟩, ⟨.polynomial 29, [15, 257, 245], ⟨areaIndex (0,2,4), true, (69483/200000)⟩⟩, ⟨.polynomial 30, [39, 20, 24], ⟨areaIndex (0,3,5), true, (257579/500000)⟩⟩, ⟨.polynomial 32, [259, 11, 226], ⟨areaIndex (0,4,6), true, (60103/200000)⟩⟩, ⟨.polynomial 33, [216, 256, 10], ⟨areaIndex (0,4,6), false, (439419/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,6), false, (439419/1000000)⟩, ⟨areaIndex (0,4,6), true, (60103/200000)⟩, ⟨areaIndex (0,3,5), true, (257579/500000)⟩, ⟨areaIndex (0,2,4), true, (69483/200000)⟩, ⟨areaIndex (2,6,8), true, (6869/62500)⟩, ⟨areaIndex (1,6,7), true, (67971/500000)⟩, ⟨areaIndex (6,7,8), true, (102359/1000000)⟩, ⟨areaIndex (1,6,8), true, (146311/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [1, 217, 257], ⟨areaIndex (4,6,8), false, (179737/500000)⟩⟩, ⟨.polynomial 34, [24, 258, 9], ⟨areaIndex (0,5,8), true, (256689/500000)⟩⟩, ⟨.polynomial 35, [24, 259, 9], ⟨areaIndex (0,1,8), true, (445391/1000000)⟩⟩, ⟨.polynomial 36, [16, 260, 9], ⟨areaIndex (0,7,8), true, (154937/500000)⟩⟩, ⟨.polynomial 37, [261, 25, 50], ⟨areaIndex (0,8,9), true, (207971/500000)⟩⟩, ⟨.polynomial 38, [40, 255, 19], ⟨areaIndex (2,3,4), true, (429517/1000000)⟩⟩, ⟨.polynomial 69, [253, 10, 12], ⟨areaIndex (2,7,8), true, (305263/1000000)⟩⟩, ⟨.polynomial 39, [17, 235, 12], ⟨areaIndex (4,1,6), true, (342977/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,1,6), true, (342977/1000000)⟩, ⟨areaIndex (2,7,8), true, (305263/1000000)⟩, ⟨areaIndex (2,3,4), true, (429517/1000000)⟩, ⟨areaIndex (0,8,9), true, (207971/500000)⟩, ⟨areaIndex (0,7,8), true, (154937/500000)⟩, ⟨areaIndex (0,1,8), true, (445391/1000000)⟩, ⟨areaIndex (0,5,8), true, (256689/500000)⟩, ⟨areaIndex (4,6,8), false, (179737/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 61, [248, 20], ⟨areaIndex (5,1,8), true, (119833/500000)⟩⟩, ⟨.polynomial 40, [241, 48], ⟨areaIndex (3,4,5), true, (90181/500000)⟩⟩, ⟨.polynomial 55, [236, 48], ⟨areaIndex (3,4,9), true, (92699/500000)⟩⟩, ⟨.polynomial 41, [5], ⟨areaIndex (2,3,1), true, (429517/1000000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,5,1), false, (409819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [232, 251, 35, 55, 15, 253], ⟨areaIndex (3,5,6), true, (157061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [233, 252, 36, 56, 9, 248, 38], ⟨areaIndex (6,8,9), true, (69357/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [15, 243, 28, 276, 284, 29], ⟨areaIndex (3,4,7), true, (94381/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,7), true, (94381/500000)⟩, ⟨areaIndex (6,8,9), true, (69357/500000)⟩, ⟨areaIndex (3,5,6), true, (157061/1000000)⟩, ⟨areaIndex (3,5,1), false, (409819/500000)⟩, ⟨areaIndex (2,3,1), true, (429517/1000000)⟩, ⟨areaIndex (3,4,9), true, (92699/500000)⟩, ⟨areaIndex (3,4,5), true, (90181/500000)⟩, ⟨areaIndex (5,1,8), true, (119833/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 4,5, false⟩, [16, 244, 29, 277, 279, 248], ⟨areaIndex (4,5,7), true, (93053/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [17, 245, 30, 278, 277, 28], ⟨areaIndex (4,7,8), true, (96781/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,9, false⟩, [18, 246, 31, 279, 27, 244], ⟨areaIndex (4,7,9), true, (94041/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [236, 30, 276, 20, 288, 37], ⟨areaIndex (0,3,6), true, (131723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [237, 31, 277, 21, 29, 15], ⟨areaIndex (0,6,9), true, (186421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [238, 32, 278, 22, 242, 263], ⟨areaIndex (3,4,6), false, (363577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [239, 33, 279, 23, 242, 12, 261], ⟨areaIndex (3,5,6), false, (359043/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [240, 34, 280, 24, 241, 12, 257], ⟨areaIndex (3,6,9), false, (170339/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,6,9), false, (170339/500000)⟩, ⟨areaIndex (3,5,6), false, (359043/1000000)⟩, ⟨areaIndex (3,4,6), false, (363577/1000000)⟩, ⟨areaIndex (0,6,9), true, (186421/1000000)⟩, ⟨areaIndex (0,3,6), true, (131723/1000000)⟩, ⟨areaIndex (4,7,9), true, (94041/1000000)⟩, ⟨areaIndex (4,7,8), true, (96781/500000)⟩, ⟨areaIndex (4,5,7), true, (93053/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [241, 6, 20, 285, 241], ⟨areaIndex (0,7,8), false, (466427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [242, 7, 21, 286, 242], ⟨areaIndex (4,7,8), false, (70023/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 32, 283, 39, 299, 55, 278], ⟨areaIndex (2,3,6), true, (139183/1000000)⟩⟩, ⟨.polynomial 43, [7, 50, 13], ⟨areaIndex (0,3,5), true, (8073/15625)⟩⟩, ⟨.polynomial 44, [8, 50, 266], ⟨areaIndex (0,3,1), true, (430803/1000000)⟩⟩, ⟨.polynomial 45, [9, 42, 266], ⟨areaIndex (0,3,7), true, (169619/500000)⟩⟩, ⟨.polynomial 57, [10, 9, 265], ⟨areaIndex (0,3,9), true, (51393/125000)⟩⟩, ⟨.polynomial 62, [4, 281, 45], ⟨areaIndex (2,3,4), true, (215037/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,4), true, (215037/500000)⟩, ⟨areaIndex (0,3,9), true, (51393/125000)⟩, ⟨areaIndex (0,3,7), true, (169619/500000)⟩, ⟨areaIndex (0,3,1), true, (430803/1000000)⟩, ⟨areaIndex (0,3,5), true, (8073/15625)⟩, ⟨areaIndex (2,3,6), true, (139183/1000000)⟩, ⟨areaIndex (4,7,8), false, (70023/200000)⟩, ⟨areaIndex (0,7,8), false, (466427/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [5, 279, 269], ⟨areaIndex (2,3,7), true, (325183/1000000)⟩⟩, ⟨.polynomial 70, [16, 261, 257], ⟨areaIndex (4,5,6), true, (279053/1000000)⟩⟩, ⟨.polynomial 71, [262, 15, 256], ⟨areaIndex (4,6,9), true, (280041/1000000)⟩⟩, ⟨.polynomial 3, [308, 295, 38, 53, 256], ⟨areaIndex (0,2,8), true, (62307/500000)⟩⟩, ⟨.polynomial 7, [8, 274, 16, 276, 255], ⟨areaIndex (3,5,6), true, (157511/1000000)⟩⟩, ⟨.polynomial 8, [52, 273, 279, 275, 15], ⟨areaIndex (3,1,8), true, (68279/500000)⟩⟩, ⟨.polynomial 72, [301, 266, 299, 4, 38], ⟨areaIndex (4,5,7), true, (11633/125000)⟩⟩, ⟨.polynomial 73, [300, 4, 48, 267, 39], ⟨areaIndex (4,7,9), true, (94261/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,7,9), true, (94261/1000000)⟩, ⟨areaIndex (4,5,7), true, (11633/125000)⟩, ⟨areaIndex (3,1,8), true, (68279/500000)⟩, ⟨areaIndex (3,5,6), true, (157511/1000000)⟩, ⟨areaIndex (0,2,8), true, (62307/500000)⟩, ⟨areaIndex (4,6,9), true, (280041/1000000)⟩, ⟨areaIndex (4,5,6), true, (279053/1000000)⟩, ⟨areaIndex (2,3,7), true, (325183/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [11, 265, 298, 280, 249], ⟨areaIndex (0,5,1), true, (28817/250000)⟩⟩, ⟨.polynomial 63, [38, 266, 299, 32, 257], ⟨areaIndex (1,8,9), true, (24133/250000)⟩⟩, ⟨.polynomial 64, [43, 50, 299, 8, 41], ⟨areaIndex (0,5,6), true, (29139/125000)⟩⟩, ⟨.polynomial 58, [44, 50, 300, 35, 42], ⟨areaIndex (0,1,6), true, (42209/200000)⟩⟩, ⟨.polynomial 49, [45, 29, 301, 9, 43], ⟨areaIndex (0,6,9), true, (47103/250000)⟩⟩, ⟨.polynomial 14, [306, 38, 41, 294, 19], ⟨areaIndex (0,2,7), true, (163397/1000000)⟩⟩, ⟨.polynomial 15, [10, 288, 306, 298, 257], ⟨areaIndex (0,3,8), true, (115351/1000000)⟩⟩, ⟨.polynomial 66, [63, 308, 271, 50, 294, 310, 47], ⟨areaIndex (2,5,7), true, (139633/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,7), true, (139633/1000000)⟩, ⟨areaIndex (0,3,8), true, (115351/1000000)⟩, ⟨areaIndex (0,2,7), true, (163397/1000000)⟩, ⟨areaIndex (0,6,9), true, (47103/250000)⟩, ⟨areaIndex (0,1,6), true, (42209/200000)⟩, ⟨areaIndex (0,5,6), true, (29139/125000)⟩, ⟨areaIndex (1,8,9), true, (24133/250000)⟩, ⟨areaIndex (0,5,1), true, (28817/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [272, 12, 295, 46, 0, 305, 23], ⟨areaIndex (2,5,6), true, (155049/1000000)⟩⟩, ⟨.polynomial 59, [39, 46, 282, 2, 289, 309, 264], ⟨areaIndex (3,4,1), true, (88791/200000)⟩⟩, ⟨.polynomial 51, [278, 3, 287, 310, 34, 307, 25], ⟨areaIndex (3,4,6), true, (199011/1000000)⟩⟩, ⟨.polynomial 19, [31, 300, 288, 54, 21, 301, 264], ⟨areaIndex (0,6,7), true, (57659/500000)⟩⟩, ⟨.polynomial 22, [51, 271, 309, 2, 312, 290, 53], ⟨areaIndex (3,1,8), false, (218657/500000)⟩⟩, ⟨.polynomial 22, [54, 15, 310, 3, 313, 291, 272], ⟨areaIndex (4,6,8), true, (22253/100000)⟩⟩, ⟨.polynomial 23, [294, 315, 13, 38, 25, 15, 274], ⟨areaIndex (4,1,7), true, (57799/500000)⟩⟩, ⟨.polynomial 60, [324, 280, 44, 14, 24, 288, 42], ⟨areaIndex (0,4,9), true, (16677/100000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,9), true, (16677/100000)⟩, ⟨areaIndex (4,1,7), true, (57799/500000)⟩, ⟨areaIndex (4,6,8), true, (22253/100000)⟩, ⟨areaIndex (3,1,8), false, (218657/500000)⟩, ⟨areaIndex (0,6,7), true, (57659/500000)⟩, ⟨areaIndex (3,4,6), true, (199011/1000000)⟩, ⟨areaIndex (3,4,1), true, (88791/200000)⟩, ⟨areaIndex (2,5,6), true, (155049/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [298, 13, 316, 19, 9, 22, 277], ⟨areaIndex (5,6,8), true, (97209/500000)⟩⟩, ⟨.polynomial 25, [299, 13, 317, 295, 10, 49, 278], ⟨areaIndex (1,6,8), true, (147417/1000000)⟩⟩, ⟨.polynomial 26, [300, 6, 318, 295, 11, 286, 279], ⟨areaIndex (6,7,8), true, (20491/200000)⟩⟩, ⟨.polynomial 27, [299, 306, 307, 296, 47, 283, 271], ⟨areaIndex (1,6,7), true, (27299/200000)⟩⟩, ⟨.polynomial 68, [333, 6, 28, 317, 63, 296, 281], ⟨areaIndex (2,6,8), true, (27701/250000)⟩⟩, ⟨.polynomial 29, [15, 322, 310], ⟨areaIndex (0,2,4), true, (349397/1000000)⟩⟩, ⟨.polynomial 30, [42, 19, 25], ⟨areaIndex (0,3,5), true, (261173/500000)⟩⟩, ⟨.polynomial 32, [324, 11, 291], ⟨areaIndex (0,4,6), true, (150659/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,6), true, (150659/500000)⟩, ⟨areaIndex (0,3,5), true, (261173/500000)⟩, ⟨areaIndex (0,2,4), true, (349397/1000000)⟩, ⟨areaIndex (2,6,8), true, (27701/250000)⟩, ⟨areaIndex (1,6,7), true, (27299/200000)⟩, ⟨areaIndex (6,7,8), true, (20491/200000)⟩, ⟨areaIndex (1,6,8), true, (147417/1000000)⟩, ⟨areaIndex (5,6,8), true, (97209/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [281, 321, 10], ⟨areaIndex (0,4,6), false, (437459/1000000)⟩⟩, ⟨.polynomial 33, [1, 282, 322], ⟨areaIndex (4,6,8), false, (358671/1000000)⟩⟩, ⟨.polynomial 34, [23, 323, 9], ⟨areaIndex (0,5,8), true, (52053/100000)⟩⟩, ⟨.polynomial 35, [23, 324, 9], ⟨areaIndex (0,1,8), true, (225731/500000)⟩⟩, ⟨.polynomial 36, [16, 325, 9], ⟨areaIndex (0,7,8), true, (310773/1000000)⟩⟩, ⟨.polynomial 37, [326, 24, 54], ⟨areaIndex (0,8,9), true, (210063/500000)⟩⟩, ⟨.polynomial 38, [43, 320, 19], ⟨areaIndex (2,3,4), true, (215597/500000)⟩⟩, ⟨.polynomial 69, [318, 10, 12], ⟨areaIndex (2,7,8), true, (306259/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,7,8), true, (306259/1000000)⟩, ⟨areaIndex (2,3,4), true, (215597/500000)⟩, ⟨areaIndex (0,8,9), true, (210063/500000)⟩, ⟨areaIndex (0,7,8), true, (310773/1000000)⟩, ⟨areaIndex (0,1,8), true, (225731/500000)⟩, ⟨areaIndex (0,5,8), true, (52053/100000)⟩, ⟨areaIndex (4,6,8), false, (358671/1000000)⟩, ⟨areaIndex (0,4,6), false, (437459/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 74, [33, 300, 296], ⟨areaIndex (4,5,6), true, (34883/125000)⟩⟩, ⟨.polynomial 39, [18, 301, 13], ⟨areaIndex (4,1,6), true, (345093/1000000)⟩⟩, ⟨.polynomial 75, [302, 34, 296], ⟨areaIndex (4,6,9), true, (280261/1000000)⟩⟩, ⟨.polynomial 61, [315, 22], ⟨areaIndex (5,1,8), true, (242987/1000000)⟩⟩, ⟨.polynomial 40, [3, 53], ⟨areaIndex (3,4,5), true, (566/3125)⟩⟩, ⟨.polynomial 55, [2, 53], ⟨areaIndex (3,4,9), true, (11683/62500)⟩⟩, ⟨.polynomial 41, [7], ⟨areaIndex (2,3,1), true, (215597/500000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,5,1), false, (2559/3125)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,5,1), false, (2559/3125)⟩, ⟨areaIndex (2,3,1), true, (215597/500000)⟩, ⟨areaIndex (3,4,9), true, (11683/62500)⟩, ⟨areaIndex (3,4,5), true, (566/3125)⟩, ⟨areaIndex (5,1,8), true, (242987/1000000)⟩, ⟨areaIndex (4,6,9), true, (280261/1000000)⟩, ⟨areaIndex (4,1,6), true, (345093/1000000)⟩, ⟨areaIndex (4,5,6), true, (34883/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [299, 318, 36, 60, 17, 320], ⟨areaIndex (3,5,6), true, (158311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [300, 319, 37, 61, 11, 315, 39], ⟨areaIndex (6,8,9), true, (699/5000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [17, 310, 30, 343, 351, 31], ⟨areaIndex (3,4,7), true, (94923/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,5, false⟩, [18, 311, 31, 344, 346, 10], ⟨areaIndex (4,5,7), true, (93483/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [19, 312, 32, 345, 344, 30], ⟨areaIndex (4,7,8), true, (97423/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,9, false⟩, [20, 313, 33, 346, 29, 10], ⟨areaIndex (4,7,9), true, (47517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [303, 32, 343, 22, 355, 39], ⟨areaIndex (0,3,6), true, (131873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [304, 33, 344, 23, 31, 17], ⟨areaIndex (0,6,9), true, (47179/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,6,9), true, (47179/250000)⟩, ⟨areaIndex (0,3,6), true, (131873/1000000)⟩, ⟨areaIndex (4,7,9), true, (47517/500000)⟩, ⟨areaIndex (4,7,8), true, (97423/500000)⟩, ⟨areaIndex (4,5,7), true, (93483/1000000)⟩, ⟨areaIndex (3,4,7), true, (94923/500000)⟩, ⟨areaIndex (6,8,9), true, (699/5000)⟩, ⟨areaIndex (3,5,6), true, (158311/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [305, 34, 345, 24, 309, 330], ⟨areaIndex (3,4,6), false, (181291/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [306, 35, 346, 25, 309, 12, 328], ⟨areaIndex (3,5,6), false, (71583/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [307, 36, 347, 26, 308, 12, 324], ⟨areaIndex (3,6,9), false, (67899/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [308, 6, 22, 352, 308], ⟨areaIndex (0,7,8), false, (465143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [309, 7, 23, 353, 309], ⟨areaIndex (4,7,8), false, (10913/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 34, 350, 41, 366, 60, 345], ⟨areaIndex (2,3,6), true, (69711/500000)⟩⟩, ⟨.polynomial 43, [7, 51, 13], ⟨areaIndex (0,3,5), true, (16353/31250)⟩⟩, ⟨.polynomial 44, [8, 51, 333], ⟨areaIndex (0,3,1), true, (217959/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,1), true, (217959/500000)⟩, ⟨areaIndex (0,3,5), true, (16353/31250)⟩, ⟨areaIndex (2,3,6), true, (69711/500000)⟩, ⟨areaIndex (4,7,8), false, (10913/31250)⟩, ⟨areaIndex (0,7,8), false, (465143/1000000)⟩, ⟨areaIndex (3,6,9), false, (67899/200000)⟩, ⟨areaIndex (3,5,6), false, (71583/200000)⟩, ⟨areaIndex (3,4,6), false, (181291/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [9, 44, 333], ⟨areaIndex (0,3,7), true, (340191/1000000)⟩⟩, ⟨.polynomial 57, [10, 9, 332], ⟨areaIndex (0,3,9), true, (413589/1000000)⟩⟩, ⟨.polynomial 62, [4, 348, 47], ⟨areaIndex (2,3,4), true, (431433/1000000)⟩⟩, ⟨.polynomial 46, [5, 346, 336], ⟨areaIndex (2,3,7), true, (162711/500000)⟩⟩, ⟨.polynomial 70, [16, 328, 324], ⟨areaIndex (4,5,6), true, (279483/1000000)⟩⟩, ⟨.polynomial 71, [329, 15, 323], ⟨areaIndex (4,6,9), true, (140517/500000)⟩⟩, ⟨.polynomial 3, [375, 362, 40, 55, 323], ⟨areaIndex (0,2,8), true, (24983/200000)⟩⟩, ⟨.polynomial 7, [8, 341, 16, 343, 322], ⟨areaIndex (3,5,6), true, (158541/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,5,6), true, (158541/1000000)⟩, ⟨areaIndex (0,2,8), true, (24983/200000)⟩, ⟨areaIndex (4,6,9), true, (140517/500000)⟩, ⟨areaIndex (4,5,6), true, (279483/1000000)⟩, ⟨areaIndex (2,3,7), true, (162711/500000)⟩, ⟨areaIndex (2,3,4), true, (431433/1000000)⟩, ⟨areaIndex (0,3,9), true, (413589/1000000)⟩, ⟨areaIndex (0,3,7), true, (340191/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 8, [54, 340, 346, 342, 15], ⟨areaIndex (3,1,8), true, (5509/40000)⟩⟩, ⟨.polynomial 72, [368, 333, 366, 4, 40], ⟨areaIndex (4,5,7), true, (23393/250000)⟩⟩, ⟨.polynomial 73, [367, 4, 50, 334, 41], ⟨areaIndex (4,7,9), true, (95199/1000000)⟩⟩, ⟨.polynomial 11, [11, 332, 365, 347, 316], ⟨areaIndex (0,5,1), true, (57979/500000)⟩⟩, ⟨.polynomial 63, [40, 333, 366, 32, 324], ⟨areaIndex (1,8,9), true, (19571/200000)⟩⟩, ⟨.polynomial 64, [45, 52, 366, 8, 43], ⟨areaIndex (0,5,6), true, (235797/1000000)⟩⟩, ⟨.polynomial 58, [46, 52, 367, 36, 44], ⟨areaIndex (0,1,6), true, (213323/1000000)⟩⟩, ⟨.polynomial 49, [47, 29, 368, 9, 45], ⟨areaIndex (0,6,9), true, (95157/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,6,9), true, (95157/500000)⟩, ⟨areaIndex (0,1,6), true, (213323/1000000)⟩, ⟨areaIndex (0,5,6), true, (235797/1000000)⟩, ⟨areaIndex (1,8,9), true, (19571/200000)⟩, ⟨areaIndex (0,5,1), true, (57979/500000)⟩, ⟨areaIndex (4,7,9), true, (95199/1000000)⟩, ⟨areaIndex (4,5,7), true, (23393/250000)⟩, ⟨areaIndex (3,1,8), true, (5509/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 14, [373, 40, 43, 361, 19], ⟨areaIndex (0,2,7), true, (82161/500000)⟩⟩, ⟨.polynomial 15, [10, 355, 373, 365, 324], ⟨areaIndex (0,3,8), true, (57697/500000)⟩⟩, ⟨.polynomial 66, [65, 375, 338, 52, 361, 377, 49], ⟨areaIndex (2,5,7), true, (70699/500000)⟩⟩, ⟨.polynomial 67, [339, 12, 362, 48, 0, 372, 23], ⟨areaIndex (2,5,6), true, (3933/25000)⟩⟩, ⟨.polynomial 59, [39, 48, 349, 2, 356, 376, 331], ⟨areaIndex (3,4,1), true, (445601/1000000)⟩⟩, ⟨.polynomial 51, [345, 3, 354, 377, 34, 374, 25], ⟨areaIndex (3,4,6), true, (99893/500000)⟩⟩, ⟨.polynomial 19, [31, 367, 355, 56, 21, 368, 331], ⟨areaIndex (0,6,7), true, (115753/1000000)⟩⟩, ⟨.polynomial 22, [53, 338, 376, 2, 379, 357, 55], ⟨areaIndex (3,1,8), false, (216941/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,1,8), false, (216941/500000)⟩, ⟨areaIndex (0,6,7), true, (115753/1000000)⟩, ⟨areaIndex (3,4,6), true, (99893/500000)⟩, ⟨areaIndex (3,4,1), true, (445601/1000000)⟩, ⟨areaIndex (2,5,6), true, (3933/25000)⟩, ⟨areaIndex (2,5,7), true, (70699/500000)⟩, ⟨areaIndex (0,3,8), true, (57697/500000)⟩, ⟨areaIndex (0,2,7), true, (82161/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [56, 15, 377, 3, 380, 358, 339], ⟨areaIndex (4,6,8), true, (11173/50000)⟩⟩, ⟨.polynomial 23, [361, 382, 13, 38, 25, 15, 341], ⟨areaIndex (4,1,7), true, (58343/500000)⟩⟩, ⟨.polynomial 60, [391, 347, 44, 14, 24, 355, 42], ⟨areaIndex (0,4,9), true, (83833/500000)⟩⟩, ⟨.polynomial 24, [365, 13, 383, 19, 9, 22, 344], ⟨areaIndex (5,6,8), true, (4891/25000)⟩⟩, ⟨.polynomial 25, [366, 13, 384, 362, 10, 50, 345], ⟨areaIndex (1,6,8), true, (73989/500000)⟩⟩, ⟨.polynomial 26, [367, 6, 385, 362, 11, 353, 346], ⟨areaIndex (6,7,8), true, (25627/250000)⟩⟩, ⟨.polynomial 27, [366, 373, 374, 363, 47, 350, 338], ⟨areaIndex (1,6,7), true, (68351/500000)⟩⟩, ⟨.polynomial 68, [400, 6, 28, 384, 65, 363, 348], ⟨areaIndex (2,6,8), true, (55639/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,6,8), true, (55639/500000)⟩, ⟨areaIndex (1,6,7), true, (68351/500000)⟩, ⟨areaIndex (6,7,8), true, (25627/250000)⟩, ⟨areaIndex (1,6,8), true, (73989/500000)⟩, ⟨areaIndex (5,6,8), true, (4891/25000)⟩, ⟨areaIndex (0,4,9), true, (83833/500000)⟩, ⟨areaIndex (4,1,7), true, (58343/500000)⟩, ⟨areaIndex (4,6,8), true, (11173/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 29, [15, 389, 377], ⟨areaIndex (0,2,4), true, (175161/500000)⟩⟩, ⟨.polynomial 30, [42, 19, 25], ⟨areaIndex (0,3,5), true, (526211/1000000)⟩⟩, ⟨.polynomial 32, [391, 11, 358], ⟨areaIndex (0,4,6), true, (301753/1000000)⟩⟩, ⟨.polynomial 33, [348, 388, 10], ⟨areaIndex (0,4,6), false, (436529/1000000)⟩⟩, ⟨.polynomial 33, [1, 349, 389], ⟨areaIndex (4,6,8), false, (89559/250000)⟩⟩, ⟨.polynomial 34, [23, 390, 9], ⟨areaIndex (0,5,8), true, (524437/1000000)⟩⟩, ⟨.polynomial 35, [23, 391, 9], ⟨areaIndex (0,1,8), true, (454301/1000000)⟩⟩, ⟨.polynomial 36, [16, 392, 9], ⟨areaIndex (0,7,8), true, (311261/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,7,8), true, (311261/1000000)⟩, ⟨areaIndex (0,1,8), true, (454301/1000000)⟩, ⟨areaIndex (0,5,8), true, (524437/1000000)⟩, ⟨areaIndex (4,6,8), false, (89559/250000)⟩, ⟨areaIndex (0,4,6), false, (436529/1000000)⟩, ⟨areaIndex (0,4,6), true, (301753/1000000)⟩, ⟨areaIndex (0,3,5), true, (526211/1000000)⟩, ⟨areaIndex (0,2,4), true, (175161/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [393, 24, 54], ⟨areaIndex (0,8,9), true, (211557/500000)⟩⟩, ⟨.polynomial 38, [43, 387, 19], ⟨areaIndex (2,3,4), true, (27013/62500)⟩⟩, ⟨.polynomial 69, [385, 10, 12], ⟨areaIndex (2,7,8), true, (153393/500000)⟩⟩, ⟨.polynomial 74, [33, 367, 363], ⟨areaIndex (4,5,6), true, (69893/250000)⟩⟩, ⟨.polynomial 39, [18, 368, 13], ⟨areaIndex (4,1,6), true, (86597/250000)⟩⟩, ⟨.polynomial 75, [369, 34, 363], ⟨areaIndex (4,6,9), true, (281199/1000000)⟩⟩, ⟨.polynomial 61, [382, 22], ⟨areaIndex (5,1,8), true, (24441/100000)⟩⟩, ⟨.polynomial 40, [3, 53], ⟨areaIndex (3,4,5), true, (90879/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,4,5), true, (90879/500000)⟩, ⟨areaIndex (5,1,8), true, (24441/100000)⟩, ⟨areaIndex (4,6,9), true, (281199/1000000)⟩, ⟨areaIndex (4,1,6), true, (86597/250000)⟩, ⟨areaIndex (4,5,6), true, (69893/250000)⟩, ⟨areaIndex (2,7,8), true, (153393/500000)⟩, ⟨areaIndex (2,3,4), true, (27013/62500)⟩, ⟨areaIndex (0,8,9), true, (211557/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 55, [2, 53], ⟨areaIndex (3,4,9), true, (187879/1000000)⟩⟩, ⟨.polynomial 41, [7], ⟨areaIndex (2,3,1), true, (27013/62500)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,5,1), false, (409121/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [366, 385, 36, 60, 17, 387], ⟨areaIndex (3,5,6), true, (19869/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [367, 386, 37, 61, 11, 382, 39], ⟨areaIndex (6,8,9), true, (70243/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [17, 377, 30, 410, 418, 31], ⟨areaIndex (3,4,7), true, (38083/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,5, false⟩, [18, 378, 31, 411, 413, 10], ⟨areaIndex (4,5,7), true, (93791/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [19, 379, 32, 412, 411, 30], ⟨areaIndex (4,7,8), true, (195459/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,7,8), true, (195459/1000000)⟩, ⟨areaIndex (4,5,7), true, (93791/1000000)⟩, ⟨areaIndex (3,4,7), true, (38083/200000)⟩, ⟨areaIndex (6,8,9), true, (70243/500000)⟩, ⟨areaIndex (3,5,6), true, (19869/125000)⟩, ⟨areaIndex (3,5,1), false, (409121/500000)⟩, ⟨areaIndex (2,3,1), true, (27013/62500)⟩, ⟨areaIndex (3,4,9), true, (187879/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 4,9, false⟩, [20, 380, 33, 413, 29, 10], ⟨areaIndex (4,7,9), true, (23907/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [370, 32, 410, 22, 422, 39], ⟨areaIndex (0,3,6), true, (131957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [371, 33, 411, 23, 375, 396], ⟨areaIndex (3,4,6), false, (90511/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [372, 34, 412, 24, 375, 11, 394], ⟨areaIndex (3,5,6), false, (89319/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [373, 35, 413, 25, 374, 11, 390], ⟨areaIndex (3,6,9), false, (338839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [374, 5, 21, 418, 374], ⟨areaIndex (0,7,8), false, (46453/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [375, 6, 22, 419, 375], ⟨areaIndex (4,7,8), false, (43591/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 33, 416, 40, 432, 59, 411], ⟨areaIndex (2,3,6), true, (139531/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,6), true, (139531/1000000)⟩, ⟨areaIndex (4,7,8), false, (43591/125000)⟩, ⟨areaIndex (0,7,8), false, (46453/100000)⟩, ⟨areaIndex (3,6,9), false, (338839/1000000)⟩, ⟨areaIndex (3,5,6), false, (89319/250000)⟩, ⟨areaIndex (3,4,6), false, (90511/250000)⟩, ⟨areaIndex (0,3,6), true, (131957/1000000)⟩, ⟨areaIndex (4,7,9), true, (23907/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [6, 50, 12], ⟨areaIndex (0,3,5), true, (263353/500000)⟩⟩, ⟨.polynomial 44, [7, 50, 399], ⟨areaIndex (0,3,1), true, (10957/25000)⟩⟩, ⟨.polynomial 45, [8, 43, 399], ⟨areaIndex (0,3,7), true, (34071/100000)⟩⟩, ⟨.polynomial 57, [9, 51, 398], ⟨areaIndex (0,3,9), true, (415271/1000000)⟩⟩, ⟨.polynomial 62, [4, 414, 46], ⟨areaIndex (2,3,4), true, (432317/1000000)⟩⟩, ⟨.polynomial 46, [5, 412, 402], ⟨areaIndex (2,3,7), true, (325531/1000000)⟩⟩, ⟨.polynomial 70, [15, 394, 390], ⟨areaIndex (4,5,6), true, (279791/1000000)⟩⟩, ⟨.polynomial 71, [395, 14, 389], ⟨areaIndex (4,6,9), true, (70407/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (4,6,9), true, (70407/250000)⟩, ⟨areaIndex (4,5,6), true, (279791/1000000)⟩, ⟨areaIndex (2,3,7), true, (325531/1000000)⟩, ⟨areaIndex (2,3,4), true, (432317/1000000)⟩, ⟨areaIndex (0,3,9), true, (415271/1000000)⟩, ⟨areaIndex (0,3,7), true, (34071/100000)⟩, ⟨areaIndex (0,3,1), true, (10957/25000)⟩, ⟨areaIndex (0,3,5), true, (263353/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [441, 428, 39, 54, 389], ⟨areaIndex (0,2,8), true, (6253/50000)⟩⟩, ⟨.polynomial 7, [8, 407, 15, 409, 388], ⟨areaIndex (3,5,6), true, (39769/250000)⟩⟩, ⟨.polynomial 8, [53, 406, 412, 408, 15], ⟨areaIndex (3,1,8), true, (138353/1000000)⟩⟩, ⟨.polynomial 72, [434, 399, 432, 4, 39], ⟨areaIndex (4,5,7), true, (93837/1000000)⟩⟩, ⟨.polynomial 73, [433, 4, 49, 400, 40], ⟨areaIndex (4,7,9), true, (95719/1000000)⟩⟩, ⟨.polynomial 11, [11, 398, 431, 413, 382], ⟨areaIndex (0,5,1), true, (29069/250000)⟩⟩, ⟨.polynomial 63, [39, 399, 432, 31, 390], ⟨areaIndex (1,8,9), true, (12307/125000)⟩⟩, ⟨.polynomial 64, [44, 51, 432, 8, 42], ⟨areaIndex (0,5,6), true, (59357/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,5,6), true, (59357/250000)⟩, ⟨areaIndex (1,8,9), true, (12307/125000)⟩, ⟨areaIndex (0,5,1), true, (29069/250000)⟩, ⟨areaIndex (4,7,9), true, (95719/1000000)⟩, ⟨areaIndex (4,5,7), true, (93837/1000000)⟩, ⟨areaIndex (3,1,8), true, (138353/1000000)⟩, ⟨areaIndex (3,5,6), true, (39769/250000)⟩, ⟨areaIndex (0,2,8), true, (6253/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 58, [45, 51, 433, 35, 43], ⟨areaIndex (0,1,6), true, (21457/100000)⟩⟩, ⟨.polynomial 49, [46, 28, 434, 9, 44], ⟨areaIndex (0,6,9), true, (191447/1000000)⟩⟩, ⟨.polynomial 14, [439, 39, 42, 427, 19], ⟨areaIndex (0,2,7), true, (82411/500000)⟩⟩, ⟨.polynomial 15, [10, 421, 439, 431, 390], ⟨areaIndex (0,3,8), true, (57707/500000)⟩⟩, ⟨.polynomial 66, [64, 441, 404, 51, 427, 443, 48], ⟨areaIndex (2,5,7), true, (7119/50000)⟩⟩, ⟨.polynomial 67, [405, 12, 428, 47, 0, 438, 23], ⟨areaIndex (2,5,6), true, (31707/200000)⟩⟩, ⟨.polynomial 59, [38, 47, 415, 2, 422, 442, 397], ⟨areaIndex (3,4,1), true, (446521/1000000)⟩⟩, ⟨.polynomial 51, [411, 3, 420, 443, 33, 440, 25], ⟨areaIndex (3,4,6), true, (25021/125000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,6), true, (25021/125000)⟩, ⟨areaIndex (3,4,1), true, (446521/1000000)⟩, ⟨areaIndex (2,5,6), true, (31707/200000)⟩, ⟨areaIndex (2,5,7), true, (7119/50000)⟩, ⟨areaIndex (0,3,8), true, (57707/500000)⟩, ⟨areaIndex (0,2,7), true, (82411/500000)⟩, ⟨areaIndex (0,6,9), true, (191447/1000000)⟩, ⟨areaIndex (0,1,6), true, (21457/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 19, [30, 433, 421, 55, 21, 434, 397], ⟨areaIndex (0,6,7), true, (1812/15625)⟩⟩, ⟨.polynomial 22, [52, 404, 442, 2, 445, 423, 54], ⟨areaIndex (3,1,8), false, (432021/1000000)⟩⟩, ⟨.polynomial 22, [55, 15, 443, 3, 446, 424, 405], ⟨areaIndex (4,6,8), true, (6999/31250)⟩⟩, ⟨.polynomial 23, [427, 448, 13, 37, 25, 15, 407], ⟨areaIndex (4,1,7), true, (23443/200000)⟩⟩, ⟨.polynomial 60, [457, 413, 43, 14, 24, 421, 41], ⟨areaIndex (0,4,9), true, (84129/500000)⟩⟩, ⟨.polynomial 24, [431, 13, 449, 19, 9, 22, 410], ⟨areaIndex (5,6,8), true, (196313/1000000)⟩⟩, ⟨.polynomial 25, [432, 13, 450, 428, 10, 49, 411], ⟨areaIndex (1,6,8), true, (74151/500000)⟩⟩, ⟨.polynomial 26, [433, 6, 451, 428, 11, 419, 412], ⟨areaIndex (6,7,8), true, (51267/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (6,7,8), true, (51267/500000)⟩, ⟨areaIndex (1,6,8), true, (74151/500000)⟩, ⟨areaIndex (5,6,8), true, (196313/1000000)⟩, ⟨areaIndex (0,4,9), true, (84129/500000)⟩, ⟨areaIndex (4,1,7), true, (23443/200000)⟩, ⟨areaIndex (4,6,8), true, (6999/31250)⟩, ⟨areaIndex (3,1,8), false, (432021/1000000)⟩, ⟨areaIndex (0,6,7), true, (1812/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [432, 439, 440, 429, 46, 416, 404], ⟨areaIndex (1,6,7), true, (136827/1000000)⟩⟩, ⟨.polynomial 68, [466, 6, 28, 450, 64, 429, 414], ⟨areaIndex (2,6,8), true, (55767/500000)⟩⟩, ⟨.polynomial 29, [15, 455, 443], ⟨areaIndex (0,2,4), true, (175411/500000)⟩⟩, ⟨.polynomial 30, [41, 19, 25], ⟨areaIndex (0,3,5), true, (528461/1000000)⟩⟩, ⟨.polynomial 32, [457, 11, 424], ⟨areaIndex (0,4,6), true, (18873/62500)⟩⟩, ⟨.polynomial 33, [414, 454, 10], ⟨areaIndex (0,4,6), false, (436021/1000000)⟩⟩, ⟨.polynomial 33, [1, 415, 455], ⟨areaIndex (4,6,8), false, (358021/1000000)⟩⟩, ⟨.polynomial 34, [23, 456, 9], ⟨areaIndex (0,5,8), true, (526741/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,5,8), true, (526741/1000000)⟩, ⟨areaIndex (4,6,8), false, (358021/1000000)⟩, ⟨areaIndex (0,4,6), false, (436021/1000000)⟩, ⟨areaIndex (0,4,6), true, (18873/62500)⟩, ⟨areaIndex (0,3,5), true, (528461/1000000)⟩, ⟨areaIndex (0,2,4), true, (175411/500000)⟩, ⟨areaIndex (2,6,8), true, (55767/500000)⟩, ⟨areaIndex (1,6,7), true, (136827/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 35, [23, 457, 9], ⟨areaIndex (0,1,8), true, (7123/15625)⟩⟩, ⟨.polynomial 36, [16, 458, 9], ⟨areaIndex (0,7,8), true, (155751/500000)⟩⟩, ⟨.polynomial 37, [459, 24, 53], ⟨areaIndex (0,8,9), true, (424933/1000000)⟩⟩, ⟨.polynomial 38, [43, 453, 19], ⟨areaIndex (2,3,4), true, (432699/1000000)⟩⟩, ⟨.polynomial 69, [451, 10, 12], ⟨areaIndex (2,7,8), true, (76767/250000)⟩⟩, ⟨.polynomial 74, [33, 433, 429], ⟨areaIndex (4,5,6), true, (279837/1000000)⟩⟩, ⟨.polynomial 39, [18, 434, 13], ⟨areaIndex (4,1,6), true, (173521/500000)⟩⟩, ⟨.polynomial 75, [435, 34, 429], ⟨areaIndex (4,6,9), true, (281719/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,6,9), true, (281719/1000000)⟩, ⟨areaIndex (4,1,6), true, (173521/500000)⟩, ⟨areaIndex (4,5,6), true, (279837/1000000)⟩, ⟨areaIndex (2,7,8), true, (76767/250000)⟩, ⟨areaIndex (2,3,4), true, (432699/1000000)⟩, ⟨areaIndex (0,8,9), true, (424933/1000000)⟩, ⟨areaIndex (0,7,8), true, (155751/500000)⟩, ⟨areaIndex (0,1,8), true, (7123/15625)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [448, 22], ⟨areaIndex (5,1,8), true, (245183/1000000)⟩⟩, ⟨.polynomial 40, [3, 53], ⟨areaIndex (3,4,5), true, (36421/200000)⟩⟩, ⟨.polynomial 55, [2, 53], ⟨areaIndex (3,4,9), true, (188407/1000000)⟩⟩, ⟨.polynomial 41, [7], ⟨areaIndex (2,3,1), true, (432699/1000000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,5,1), false, (163579/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [432, 451, 36, 59, 17, 453], ⟨areaIndex (3,5,6), true, (159323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [433, 452, 37, 60, 11, 448, 39], ⟨areaIndex (6,8,9), true, (140863/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [17, 443, 30, 476, 484, 31], ⟨areaIndex (3,4,7), true, (190719/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,4,7), true, (190719/1000000)⟩, ⟨areaIndex (6,8,9), true, (140863/1000000)⟩, ⟨areaIndex (3,5,6), true, (159323/1000000)⟩, ⟨areaIndex (3,5,1), false, (163579/200000)⟩, ⟨areaIndex (2,3,1), true, (432699/1000000)⟩, ⟨areaIndex (3,4,9), true, (188407/1000000)⟩, ⟨areaIndex (3,4,5), true, (36421/200000)⟩, ⟨areaIndex (5,1,8), true, (245183/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 4,5, false⟩, [18, 444, 31, 477, 479, 10], ⟨areaIndex (4,5,7), true, (23489/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [19, 445, 32, 478, 477, 30], ⟨areaIndex (4,7,8), true, (39159/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,9, false⟩, [20, 446, 33, 479, 29, 10], ⟨areaIndex (4,7,9), true, (11997/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [436, 32, 476, 22, 488, 39], ⟨areaIndex (0,3,6), true, (65999/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [437, 33, 477, 23, 441, 462], ⟨areaIndex (3,4,6), false, (180889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [438, 34, 478, 24, 441, 11, 460], ⟨areaIndex (3,5,6), false, (356957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [439, 35, 479, 25, 440, 11, 456], ⟨areaIndex (3,6,9), false, (84627/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [440, 5, 21, 484, 440], ⟨areaIndex (0,7,8), false, (232097/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,7,8), false, (232097/500000)⟩, ⟨areaIndex (3,6,9), false, (84627/250000)⟩, ⟨areaIndex (3,5,6), false, (356957/1000000)⟩, ⟨areaIndex (3,4,6), false, (180889/500000)⟩, ⟨areaIndex (0,3,6), true, (65999/500000)⟩, ⟨areaIndex (4,7,9), true, (11997/125000)⟩, ⟨areaIndex (4,7,8), true, (39159/200000)⟩, ⟨areaIndex (4,5,7), true, (23489/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [441, 6, 22, 485, 441], ⟨areaIndex (4,7,8), false, (348487/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 33, 482, 40, 498, 59, 477], ⟨areaIndex (2,3,6), true, (69793/500000)⟩⟩, ⟨.polynomial 43, [6, 50, 12], ⟨areaIndex (0,3,5), true, (528749/1000000)⟩⟩, ⟨.polynomial 44, [7, 50, 465], ⟨areaIndex (0,3,1), true, (27473/62500)⟩⟩, ⟨.polynomial 45, [8, 43, 465], ⟨areaIndex (0,3,7), true, (170483/500000)⟩⟩, ⟨.polynomial 57, [9, 51, 464], ⟨areaIndex (0,3,9), true, (83289/200000)⟩⟩, ⟨.polynomial 62, [4, 480, 46], ⟨areaIndex (2,3,4), true, (216377/500000)⟩⟩, ⟨.polynomial 46, [5, 478, 468], ⟨areaIndex (2,3,7), true, (162793/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,7), true, (162793/500000)⟩, ⟨areaIndex (2,3,4), true, (216377/500000)⟩, ⟨areaIndex (0,3,9), true, (83289/200000)⟩, ⟨areaIndex (0,3,7), true, (170483/500000)⟩, ⟨areaIndex (0,3,1), true, (27473/62500)⟩, ⟨areaIndex (0,3,5), true, (528749/1000000)⟩, ⟨areaIndex (2,3,6), true, (69793/500000)⟩, ⟨areaIndex (4,7,8), false, (348487/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 70, [15, 460, 456], ⟨areaIndex (4,5,6), true, (69989/250000)⟩⟩, ⟨.polynomial 71, [461, 14, 455], ⟨areaIndex (4,6,9), true, (35247/125000)⟩⟩, ⟨.polynomial 3, [507, 494, 39, 54, 455], ⟨areaIndex (0,2,8), true, (125137/1000000)⟩⟩, ⟨.polynomial 7, [8, 473, 15, 475, 454], ⟨areaIndex (3,5,6), true, (15939/100000)⟩⟩, ⟨.polynomial 8, [53, 472, 478, 474, 15], ⟨areaIndex (3,1,8), true, (138691/1000000)⟩⟩, ⟨.polynomial 72, [500, 465, 498, 4, 39], ⟨areaIndex (4,5,7), true, (46991/500000)⟩⟩, ⟨.polynomial 73, [499, 4, 49, 466, 40], ⟨areaIndex (4,7,9), true, (96031/1000000)⟩⟩, ⟨.polynomial 11, [11, 464, 497, 479, 448], ⟨areaIndex (0,5,1), true, (2329/20000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,5,1), true, (2329/20000)⟩, ⟨areaIndex (4,7,9), true, (96031/1000000)⟩, ⟨areaIndex (4,5,7), true, (46991/500000)⟩, ⟨areaIndex (3,1,8), true, (138691/1000000)⟩, ⟨areaIndex (3,5,6), true, (15939/100000)⟩, ⟨areaIndex (0,2,8), true, (125137/1000000)⟩, ⟨areaIndex (4,6,9), true, (35247/125000)⟩, ⟨areaIndex (4,5,6), true, (69989/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 63, [39, 465, 498, 31, 456], ⟨areaIndex (1,8,9), true, (49393/500000)⟩⟩, ⟨.polynomial 64, [44, 51, 498, 8, 42], ⟨areaIndex (0,5,6), true, (238299/1000000)⟩⟩, ⟨.polynomial 58, [45, 51, 499, 35, 43], ⟨areaIndex (0,1,6), true, (215231/1000000)⟩⟩, ⟨.polynomial 49, [46, 28, 500, 9, 44], ⟨areaIndex (0,6,9), true, (38411/200000)⟩⟩, ⟨.polynomial 14, [505, 39, 42, 493, 19], ⟨areaIndex (0,2,7), true, (41269/250000)⟩⟩, ⟨.polynomial 15, [10, 487, 505, 497, 456], ⟨areaIndex (0,3,8), true, (4617/40000)⟩⟩, ⟨.polynomial 66, [64, 507, 470, 51, 493, 509, 48], ⟨areaIndex (2,5,7), true, (142911/1000000)⟩⟩, ⟨.polynomial 67, [471, 12, 494, 47, 0, 504, 23], ⟨areaIndex (2,5,6), true, (159233/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,5,6), true, (159233/1000000)⟩, ⟨areaIndex (2,5,7), true, (142911/1000000)⟩, ⟨areaIndex (0,3,8), true, (4617/40000)⟩, ⟨areaIndex (0,2,7), true, (41269/250000)⟩, ⟨areaIndex (0,6,9), true, (38411/200000)⟩, ⟨areaIndex (0,1,6), true, (215231/1000000)⟩, ⟨areaIndex (0,5,6), true, (238299/1000000)⟩, ⟨areaIndex (1,8,9), true, (49393/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 59, [38, 47, 481, 2, 488, 508, 463], ⟨areaIndex (3,4,1), true, (447029/1000000)⟩⟩, ⟨.polynomial 51, [477, 3, 486, 509, 33, 506, 25], ⟨areaIndex (3,4,6), true, (25047/125000)⟩⟩, ⟨.polynomial 19, [30, 499, 487, 55, 21, 500, 463], ⟨areaIndex (0,6,7), true, (1451/12500)⟩⟩, ⟨.polynomial 22, [52, 470, 508, 2, 511, 489, 54], ⟨areaIndex (3,1,8), false, (431087/1000000)⟩⟩, ⟨.polynomial 22, [55, 15, 509, 3, 512, 490, 471], ⟨areaIndex (4,6,8), true, (224239/1000000)⟩⟩, ⟨.polynomial 23, [493, 514, 13, 37, 25, 15, 473], ⟨areaIndex (4,1,7), true, (1836/15625)⟩⟩, ⟨.polynomial 60, [523, 479, 43, 14, 24, 487, 41], ⟨areaIndex (0,4,9), true, (84311/500000)⟩⟩, ⟨.polynomial 24, [497, 13, 515, 19, 9, 22, 476], ⟨areaIndex (5,6,8), true, (39339/200000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (5,6,8), true, (39339/200000)⟩, ⟨areaIndex (0,4,9), true, (84311/500000)⟩, ⟨areaIndex (4,1,7), true, (1836/15625)⟩, ⟨areaIndex (4,6,8), true, (224239/1000000)⟩, ⟨areaIndex (3,1,8), false, (431087/1000000)⟩, ⟨areaIndex (0,6,7), true, (1451/12500)⟩, ⟨areaIndex (3,4,6), true, (25047/125000)⟩, ⟨areaIndex (3,4,1), true, (447029/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 25, [498, 13, 516, 494, 10, 49, 477], ⟨areaIndex (1,6,8), true, (14847/100000)⟩⟩, ⟨.polynomial 26, [499, 6, 517, 494, 11, 485, 478], ⟨areaIndex (6,7,8), true, (25637/250000)⟩⟩, ⟨.polynomial 27, [498, 505, 506, 495, 46, 482, 470], ⟨areaIndex (1,6,7), true, (17111/125000)⟩⟩, ⟨.polynomial 68, [532, 6, 28, 516, 64, 495, 480], ⟨areaIndex (2,6,8), true, (27917/250000)⟩⟩, ⟨.polynomial 29, [15, 521, 509], ⟨areaIndex (0,2,4), true, (87769/250000)⟩⟩, ⟨.polynomial 30, [41, 19, 25], ⟨areaIndex (0,3,5), true, (529687/1000000)⟩⟩, ⟨.polynomial 32, [523, 11, 490], ⟨areaIndex (0,4,6), true, (944/3125)⟩⟩, ⟨.polynomial 33, [480, 520, 10], ⟨areaIndex (0,4,6), false, (1743/4000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,4,6), false, (1743/4000)⟩, ⟨areaIndex (0,4,6), true, (944/3125)⟩, ⟨areaIndex (0,3,5), true, (529687/1000000)⟩, ⟨areaIndex (0,2,4), true, (87769/250000)⟩, ⟨areaIndex (2,6,8), true, (27917/250000)⟩, ⟨areaIndex (1,6,7), true, (17111/125000)⟩, ⟨areaIndex (6,7,8), true, (25637/250000)⟩, ⟨areaIndex (1,6,8), true, (14847/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 33, [1, 481, 521], ⟨areaIndex (4,6,8), false, (357909/1000000)⟩⟩, ⟨.polynomial 34, [23, 522, 9], ⟨areaIndex (0,5,8), true, (263997/500000)⟩⟩, ⟨.polynomial 35, [23, 523, 9], ⟨areaIndex (0,1,8), true, (456701/1000000)⟩⟩, ⟨.polynomial 36, [16, 524, 9], ⟨areaIndex (0,7,8), true, (77907/250000)⟩⟩, ⟨.polynomial 37, [525, 24, 53], ⟨areaIndex (0,8,9), true, (212959/500000)⟩⟩, ⟨.polynomial 38, [43, 519, 19], ⟨areaIndex (2,3,4), true, (216481/500000)⟩⟩, ⟨.polynomial 69, [517, 10, 12], ⟨areaIndex (2,7,8), true, (19201/62500)⟩⟩, ⟨.polynomial 74, [33, 499, 495], ⟨areaIndex (4,5,6), true, (139991/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,5,6), true, (139991/500000)⟩, ⟨areaIndex (2,7,8), true, (19201/62500)⟩, ⟨areaIndex (2,3,4), true, (216481/500000)⟩, ⟨areaIndex (0,8,9), true, (212959/500000)⟩, ⟨areaIndex (0,7,8), true, (77907/250000)⟩, ⟨areaIndex (0,1,8), true, (456701/1000000)⟩, ⟨areaIndex (0,5,8), true, (263997/500000)⟩, ⟨areaIndex (4,6,8), false, (357909/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 39, [18, 500, 13], ⟨areaIndex (4,1,6), true, (5428/15625)⟩⟩, ⟨.polynomial 75, [501, 34, 495], ⟨areaIndex (4,6,9), true, (282031/1000000)⟩⟩, ⟨.polynomial 76, [2, 10], ⟨areaIndex (0,4,5), true, (80361/500000)⟩⟩, ⟨.polynomial 61, [515, 23], ⟨areaIndex (5,1,8), true, (24557/100000)⟩⟩, ⟨.polynomial 40, [4, 54], ⟨areaIndex (3,4,5), true, (182287/1000000)⟩⟩, ⟨.polynomial 55, [3, 54], ⟨areaIndex (3,4,9), true, (188707/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨areaIndex (2,3,1), true, (216481/500000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (3,5,1), false, (817713/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,5,1), false, (817713/1000000)⟩, ⟨areaIndex (2,3,1), true, (216481/500000)⟩, ⟨areaIndex (3,4,9), true, (188707/1000000)⟩, ⟨areaIndex (3,4,5), true, (182287/1000000)⟩, ⟨areaIndex (5,1,8), true, (24557/100000)⟩, ⟨areaIndex (0,4,5), true, (80361/500000)⟩, ⟨areaIndex (4,6,9), true, (282031/1000000)⟩, ⟨areaIndex (4,1,6), true, (5428/15625)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [499, 518, 37, 60, 18, 520], ⟨areaIndex (3,5,6), true, (79761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [500, 519, 38, 61, 12, 515, 40], ⟨areaIndex (6,8,9), true, (141069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [18, 510, 31, 543, 551, 32], ⟨areaIndex (3,4,7), true, (95441/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,5, false⟩, [19, 511, 32, 544, 8, 11], ⟨areaIndex (4,5,7), true, (94057/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [20, 512, 33, 545, 544, 31], ⟨areaIndex (4,7,8), true, (7839/40000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,9, false⟩, [21, 513, 34, 546, 30, 11], ⟨areaIndex (4,7,9), true, (4809/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [503, 33, 543, 23, 555, 40], ⟨areaIndex (0,3,6), true, (6601/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [504, 34, 544, 24, 508, 529], ⟨areaIndex (3,4,6), false, (361639/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,4,6), false, (361639/1000000)⟩, ⟨areaIndex (0,3,6), true, (6601/50000)⟩, ⟨areaIndex (4,7,9), true, (4809/50000)⟩, ⟨areaIndex (4,7,8), true, (7839/40000)⟩, ⟨areaIndex (4,5,7), true, (94057/1000000)⟩, ⟨areaIndex (3,4,7), true, (95441/500000)⟩, ⟨areaIndex (6,8,9), true, (141069/1000000)⟩, ⟨areaIndex (3,5,6), true, (79761/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [505, 35, 545, 25, 508, 11, 527], ⟨areaIndex (3,5,6), false, (35679/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [506, 4, 21, 550, 506], ⟨areaIndex (0,7,8), false, (232007/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [507, 5, 22, 551, 507], ⟨areaIndex (4,7,8), false, (348361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 33, 548, 40, 564, 59, 543], ⟨areaIndex (2,3,6), true, (4363/31250)⟩⟩, ⟨.polynomial 43, [5, 50, 11], ⟨areaIndex (0,3,5), true, (529841/1000000)⟩⟩, ⟨.polynomial 44, [6, 50, 531], ⟨areaIndex (0,3,1), true, (440251/1000000)⟩⟩, ⟨.polynomial 45, [7, 43, 531], ⟨areaIndex (0,3,7), true, (3411/10000)⟩⟩, ⟨.polynomial 57, [8, 51, 530], ⟨areaIndex (0,3,9), true, (16683/40000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,3,9), true, (16683/40000)⟩, ⟨areaIndex (0,3,7), true, (3411/10000)⟩, ⟨areaIndex (0,3,1), true, (440251/1000000)⟩, ⟨areaIndex (0,3,5), true, (529841/1000000)⟩, ⟨areaIndex (2,3,6), true, (4363/31250)⟩, ⟨areaIndex (4,7,8), false, (348361/1000000)⟩, ⟨areaIndex (0,7,8), false, (232007/500000)⟩, ⟨areaIndex (3,5,6), false, (35679/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 46, [4, 543, 533], ⟨areaIndex (2,3,7), true, (20351/62500)⟩⟩, ⟨.polynomial 70, [13, 525, 521], ⟨areaIndex (4,5,6), true, (280057/1000000)⟩⟩, ⟨.polynomial 71, [526, 12, 520], ⟨areaIndex (4,6,9), true, (14109/50000)⟩⟩, ⟨.polynomial 3, [572, 559, 38, 53, 520], ⟨areaIndex (0,2,8), true, (125177/1000000)⟩⟩, ⟨.polynomial 7, [7, 538, 13, 540, 519], ⟨areaIndex (3,5,6), true, (79779/500000)⟩⟩, ⟨.polynomial 8, [52, 537, 543, 539, 13], ⟨areaIndex (3,1,8), true, (1111/8000)⟩⟩, ⟨.polynomial 72, [27, 530, 563, 4, 38], ⟨areaIndex (4,5,7), true, (94073/1000000)⟩⟩, ⟨.polynomial 73, [564, 4, 48, 531, 39], ⟨areaIndex (4,7,9), true, (24053/250000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,7,9), true, (24053/250000)⟩, ⟨areaIndex (4,5,7), true, (94073/1000000)⟩, ⟨areaIndex (3,1,8), true, (1111/8000)⟩, ⟨areaIndex (3,5,6), true, (79779/500000)⟩, ⟨areaIndex (0,2,8), true, (125177/1000000)⟩, ⟨areaIndex (4,6,9), true, (14109/50000)⟩, ⟨areaIndex (4,5,6), true, (280057/1000000)⟩, ⟨areaIndex (2,3,7), true, (20351/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 11, [10, 529, 562, 544, 513], ⟨areaIndex (0,5,1), true, (58271/500000)⟩⟩, ⟨.polynomial 63, [38, 530, 563, 29, 521], ⟨areaIndex (1,8,9), true, (98957/1000000)⟩⟩, ⟨.polynomial 64, [43, 50, 563, 8, 41], ⟨areaIndex (0,5,6), true, (238783/1000000)⟩⟩, ⟨.polynomial 58, [44, 50, 564, 34, 42], ⟨areaIndex (0,1,6), true, (215577/1000000)⟩⟩, ⟨.polynomial 49, [45, 26, 565, 9, 43], ⟨areaIndex (0,6,9), true, (96193/500000)⟩⟩, ⟨.polynomial 14, [570, 38, 41, 558, 18], ⟨areaIndex (0,2,7), true, (165209/1000000)⟩⟩, ⟨.polynomial 15, [10, 552, 570, 562, 521], ⟨areaIndex (0,3,8), true, (115431/1000000)⟩⟩, ⟨.polynomial 66, [63, 572, 535, 50, 558, 36, 47], ⟨areaIndex (2,5,7), true, (71607/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,5,7), true, (71607/500000)⟩, ⟨areaIndex (0,3,8), true, (115431/1000000)⟩, ⟨areaIndex (0,2,7), true, (165209/1000000)⟩, ⟨areaIndex (0,6,9), true, (96193/500000)⟩, ⟨areaIndex (0,1,6), true, (215577/1000000)⟩, ⟨areaIndex (0,5,6), true, (238783/1000000)⟩, ⟨areaIndex (1,8,9), true, (98957/1000000)⟩, ⟨areaIndex (0,5,1), true, (58271/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [536, 12, 559, 46, 0, 569, 22], ⟨areaIndex (2,5,6), true, (31923/200000)⟩⟩, ⟨.polynomial 59, [36, 46, 546, 2, 553, 573, 528], ⟨areaIndex (3,4,1), true, (447297/1000000)⟩⟩, ⟨.polynomial 51, [542, 3, 551, 574, 31, 571, 24], ⟨areaIndex (3,4,6), true, (200487/1000000)⟩⟩, ⟨.polynomial 19, [28, 564, 552, 54, 20, 565, 528], ⟨areaIndex (0,6,7), true, (58069/500000)⟩⟩, ⟨.polynomial 22, [53, 14, 573, 2, 576, 554, 535], ⟨areaIndex (4,6,8), true, (44877/200000)⟩⟩, ⟨.polynomial 23, [557, 578, 12, 34, 23, 14, 537], ⟨areaIndex (4,1,7), true, (3677/31250)⟩⟩, ⟨.polynomial 60, [587, 543, 40, 13, 22, 551, 38], ⟨areaIndex (0,4,9), true, (168819/1000000)⟩⟩, ⟨.polynomial 24, [561, 12, 579, 18, 8, 21, 540], ⟨areaIndex (5,6,8), true, (196903/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (5,6,8), true, (196903/1000000)⟩, ⟨areaIndex (0,4,9), true, (168819/1000000)⟩, ⟨areaIndex (4,1,7), true, (3677/31250)⟩, ⟨areaIndex (4,6,8), true, (44877/200000)⟩, ⟨areaIndex (0,6,7), true, (58069/500000)⟩, ⟨areaIndex (3,4,6), true, (200487/1000000)⟩, ⟨areaIndex (3,4,1), true, (447297/1000000)⟩, ⟨areaIndex (2,5,6), true, (31923/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 25, [562, 12, 580, 558, 9, 47, 541], ⟨areaIndex (1,6,8), true, (148559/1000000)⟩⟩, ⟨.polynomial 26, [563, 5, 581, 558, 10, 549, 542], ⟨areaIndex (6,7,8), true, (20511/200000)⟩⟩, ⟨.polynomial 27, [562, 569, 570, 559, 43, 546, 534], ⟨areaIndex (1,6,7), true, (3423/25000)⟩⟩, ⟨.polynomial 29, [13, 584, 572], ⟨areaIndex (0,2,4), true, (351209/1000000)⟩⟩, ⟨.polynomial 32, [585, 8, 552], ⟨areaIndex (0,4,6), true, (151069/500000)⟩⟩, ⟨.polynomial 33, [542, 582, 8], ⟨areaIndex (0,4,6), false, (108901/250000)⟩⟩, ⟨.polynomial 33, [1, 543, 583], ⟨areaIndex (4,6,8), false, (357851/1000000)⟩⟩, ⟨.polynomial 34, [20, 584, 7], ⟨areaIndex (0,5,8), true, (264343/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,5,8), true, (264343/500000)⟩, ⟨areaIndex (4,6,8), false, (357851/1000000)⟩, ⟨areaIndex (0,4,6), false, (108901/250000)⟩, ⟨areaIndex (0,4,6), true, (151069/500000)⟩, ⟨areaIndex (0,2,4), true, (351209/1000000)⟩, ⟨areaIndex (1,6,7), true, (3423/25000)⟩, ⟨areaIndex (6,7,8), true, (20511/200000)⟩, ⟨areaIndex (1,6,8), true, (148559/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 35, [20, 585, 7], ⟨areaIndex (0,1,8), true, (28571/62500)⟩⟩, ⟨.polynomial 36, [13, 586, 7], ⟨areaIndex (0,7,8), true, (311693/1000000)⟩⟩, ⟨.polynomial 37, [587, 21, 48], ⟨areaIndex (0,8,9), true, (85291/200000)⟩⟩, ⟨.polynomial 74, [28, 559, 555], ⟨areaIndex (4,5,6), true, (280073/1000000)⟩⟩, ⟨.polynomial 39, [14, 560, 9], ⟨areaIndex (4,1,6), true, (5431/15625)⟩⟩, ⟨.polynomial 75, [561, 29, 555], ⟨areaIndex (4,6,9), true, (70553/250000)⟩⟩, ⟨.polynomial 76, [2, 8], ⟨areaIndex (0,4,5), true, (32163/200000)⟩⟩, ⟨.polynomial 40, [3, 46], ⟨areaIndex (3,4,5), true, (22799/125000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (3,4,5), true, (22799/125000)⟩, ⟨areaIndex (0,4,5), true, (32163/200000)⟩, ⟨areaIndex (4,6,9), true, (70553/250000)⟩, ⟨areaIndex (4,1,6), true, (5431/15625)⟩, ⟨areaIndex (4,5,6), true, (280073/1000000)⟩, ⟨areaIndex (0,8,9), true, (85291/200000)⟩, ⟨areaIndex (0,7,8), true, (311693/1000000)⟩, ⟨areaIndex (0,1,8), true, (28571/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [555, 574, 28, 49, 5, 570, 30], ⟨areaIndex (6,8,9), true, (141179/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,4, false⟩, [11, 565, 21, 598, 606, 22], ⟨areaIndex (3,4,7), true, (190969/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,5, false⟩, [12, 566, 22, 599, 3, 6], ⟨areaIndex (4,5,7), true, (5883/62500)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [13, 567, 23, 600, 599, 22], ⟨areaIndex (4,7,8), true, (24509/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,9, false⟩, [14, 568, 24, 601, 21, 6], ⟨areaIndex (4,7,9), true, (96293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [558, 24, 598, 16, 610, 30], ⟨areaIndex (0,3,6), true, (132031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [559, 25, 599, 17, 563, 584], ⟨areaIndex (3,4,6), false, (361567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [560, 3, 13, 604, 560], ⟨areaIndex (0,7,8), false, (463917/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,7,8), false, (463917/1000000)⟩, ⟨areaIndex (3,4,6), false, (361567/1000000)⟩, ⟨areaIndex (0,3,6), true, (132031/1000000)⟩, ⟨areaIndex (4,7,9), true, (96293/1000000)⟩, ⟨areaIndex (4,7,8), true, (24509/125000)⟩, ⟨areaIndex (4,5,7), true, (5883/62500)⟩, ⟨areaIndex (3,4,7), true, (190969/1000000)⟩, ⟨areaIndex (6,8,9), true, (141179/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 22, 601, 28, 617, 47, 596], ⟨areaIndex (2,3,6), true, (139631/1000000)⟩⟩, ⟨.polynomial 44, [3, 37, 583], ⟨areaIndex (0,3,1), true, (13769/31250)⟩⟩, ⟨.polynomial 45, [4, 30, 583], ⟨areaIndex (0,3,7), true, (341169/1000000)⟩⟩, ⟨.polynomial 46, [2, 594, 584], ⟨areaIndex (2,3,7), true, (325631/1000000)⟩⟩, ⟨.polynomial 70, [9, 576, 572], ⟨areaIndex (4,5,6), true, (4377/15625)⟩⟩, ⟨.polynomial 71, [577, 8, 571], ⟨areaIndex (4,6,9), true, (282293/1000000)⟩⟩, ⟨.polynomial 3, [623, 610, 26, 39, 571], ⟨areaIndex (0,2,8), true, (62599/500000)⟩⟩, ⟨.polynomial 8, [37, 587, 593, 589, 8], ⟨areaIndex (3,1,8), true, (138971/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,1,8), true, (138971/1000000)⟩, ⟨areaIndex (0,2,8), true, (62599/500000)⟩, ⟨areaIndex (4,6,9), true, (282293/1000000)⟩, ⟨areaIndex (4,5,6), true, (4377/15625)⟩, ⟨areaIndex (2,3,7), true, (325631/1000000)⟩, ⟨areaIndex (0,3,7), true, (341169/1000000)⟩, ⟨areaIndex (0,3,1), true, (13769/31250)⟩, ⟨areaIndex (2,3,6), true, (139631/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 72, [17, 580, 613, 3, 26], ⟨areaIndex (4,5,7), true, (94139/1000000)⟩⟩, ⟨.polynomial 11, [7, 578, 611, 593, 562], ⟨areaIndex (0,5,1), true, (11659/100000)⟩⟩, ⟨.polynomial 58, [29, 33, 611, 21, 27], ⟨areaIndex (0,1,6), true, (215761/1000000)⟩⟩, ⟨.polynomial 49, [30, 18, 612, 5, 28], ⟨areaIndex (0,6,9), true, (96281/500000)⟩⟩, ⟨.polynomial 15, [5, 598, 616, 608, 567], ⟨areaIndex (0,3,8), true, (57717/500000)⟩⟩, ⟨.polynomial 66, [44, 618, 581, 33, 604, 22, 31], ⟨areaIndex (2,5,7), true, (4481/31250)⟩⟩, ⟨.polynomial 67, [582, 7, 605, 30, 0, 615, 14], ⟨areaIndex (2,5,6), true, (159827/1000000)⟩⟩, ⟨.polynomial 59, [23, 30, 592, 2, 599, 619, 574], ⟨areaIndex (3,4,1), true, (223721/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,4,1), true, (223721/500000)⟩, ⟨areaIndex (2,5,6), true, (159827/1000000)⟩, ⟨areaIndex (2,5,7), true, (4481/31250)⟩, ⟨areaIndex (0,3,8), true, (57717/500000)⟩, ⟨areaIndex (0,6,9), true, (96281/500000)⟩, ⟨areaIndex (0,1,6), true, (215761/1000000)⟩, ⟨areaIndex (0,5,1), true, (11659/100000)⟩, ⟨areaIndex (4,5,7), true, (94139/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 19, [18, 609, 597, 36, 13, 610, 573], ⟨areaIndex (0,6,7), true, (14521/125000)⟩⟩, ⟨.polynomial 22, [36, 9, 618, 1, 621, 599, 580], ⟨areaIndex (4,6,8), true, (224461/1000000)⟩⟩, ⟨.polynomial 23, [602, 623, 8, 24, 16, 9, 582], ⟨areaIndex (4,1,7), true, (58879/500000)⟩⟩, ⟨.polynomial 26, [605, 2, 623, 600, 6, 591, 584], ⟨areaIndex (6,7,8), true, (102559/1000000)⟩⟩, ⟨.polynomial 77, [22, 9, 602], ⟨areaIndex (0,3,1), true, (55099/125000)⟩⟩, ⟨.polynomial 32, [626, 4, 593], ⟨areaIndex (0,4,6), true, (37771/125000)⟩⟩, ⟨.polynomial 33, [583, 623, 4], ⟨areaIndex (0,4,6), false, (54441/125000)⟩⟩, ⟨.polynomial 33, [1, 584, 624], ⟨areaIndex (4,6,8), false, (357821/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (4,6,8), false, (357821/1000000)⟩, ⟨areaIndex (0,4,6), false, (54441/125000)⟩, ⟨areaIndex (0,4,6), true, (37771/125000)⟩, ⟨areaIndex (0,3,1), true, (55099/125000)⟩, ⟨areaIndex (6,7,8), true, (102559/1000000)⟩, ⟨areaIndex (4,1,7), true, (58879/500000)⟩, ⟨areaIndex (4,6,8), true, (224461/1000000)⟩, ⟨areaIndex (0,6,7), true, (14521/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 36, [7, 625, 4], ⟨areaIndex (0,7,8), true, (311727/1000000)⟩⟩, ⟨.polynomial 37, [626, 13, 32], ⟨areaIndex (0,8,9), true, (426741/1000000)⟩⟩, ⟨.polynomial 78, [619, 12, 17], ⟨areaIndex (2,4,5), true, (330531/1000000)⟩⟩, ⟨.polynomial 74, [18, 599, 595], ⟨areaIndex (4,5,6), true, (280139/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,8, true⟩, [5, 600, 11, 633, 632, 10], ⟨areaIndex (4,7,8), true, (98061/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [590, 11, 630, 7, 642, 16], ⟨areaIndex (0,3,6), true, (132037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [591, 1, 5, 635, 591], ⟨areaIndex (0,7,8), false, (463867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [592, 2, 6, 636, 592], ⟨areaIndex (4,7,8), false, (174131/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,7,8), false, (174131/500000)⟩, ⟨areaIndex (0,7,8), false, (463867/1000000)⟩, ⟨areaIndex (0,3,6), true, (132037/1000000)⟩, ⟨areaIndex (4,7,8), true, (98061/500000)⟩, ⟨areaIndex (4,5,6), true, (280139/1000000)⟩, ⟨areaIndex (2,4,5), true, (330531/1000000)⟩, ⟨areaIndex (0,8,9), true, (426741/1000000)⟩, ⟨areaIndex (0,7,8), true, (311727/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 12, 633, 15, 649, 28, 628], ⟨areaIndex (2,3,6), true, (139639/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,3,6), true, (139639/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-55099/125000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-426741/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [((669469/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-139639/1000000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-224461/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10]), ((357821/1000000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((719861/1000000),[]), (1,[3, 6])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-159827/1000000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-325631/1000000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-98061/500000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((174131/500000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-4481/31250),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-58879/500000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-132037/1000000),[])]
def factor21 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-37771/125000),[])]
def factor22 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-311727/1000000),[])]
def factor26 : Polynomial := [(1,[5]),(-1,[3])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor33 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (55099/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((55099/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,8,9), true, (426741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((426741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (330531/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((330531/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (139639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((139639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (224461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((224461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), false, (357821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,6,8)) ≤ (((357821/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (280139/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((280139/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (159827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((159827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (325631/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((325631/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (98061/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((98061/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), false, (174131/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((174131/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (4481/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((4481/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (58879/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((58879/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (132037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((132037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (37771/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((37771/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (311727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((311727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(373591/1000000)), ((63803/500000),(300793/1000000)), ((164581/250000),(436927/500000)), ((163501/200000),(852307/1000000)), ((158277/250000),(75319/100000)), ((163501/200000),(852307/1000000)), ((89223/200000),(57961/100000)), ((43301/200000),(7/20)), ((479169/1000000),(369771/500000)), ((115879/250000),(652509/1000000)), ((55169/62500),1), ((31/251),(36499/200000)), ((63803/500000),(243587/1000000)), ((200559/250000),1)]

def box0 : Box := [((31/251),(373591/1000000)), ((31/251),(31657/55000)), ((58539/100000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((626409/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((55169/62500),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((275123/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,0,false,(373591/1000000)⟩, ⟨1,2,true,(58539/100000)⟩, ⟨1,5,true,(626409/1000000)⟩, ⟨2,3,true,(163501/200000)⟩, ⟨2,10,true,(55169/62500)⟩, ⟨2,11,false,(36499/200000)⟩, ⟨3,13,true,(275123/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(373591/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(791347/1000000)), ((626409/1000000),(430373/500000)), ((31/251),(220/251)), ((92723/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((55169/62500),1), ((31/251),(36499/200000)), ((31/251),(135603/250000)), ((200559/250000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(91723/250000)⟩, ⟨4,2,true,(158277/250000)⟩, ⟨5,4,false,(791347/1000000)⟩, ⟨6,13,true,(74301/100000)⟩, ⟨7,5,false,(430373/500000)⟩, ⟨7,12,false,(135603/250000)⟩, ⟨7,13,true,(200559/250000)⟩, ⟨8,7,true,(92723/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(373591/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(75319/100000)), ((626409/1000000),(430373/500000)), ((67827/200000),(57961/100000)), ((92723/500000),(440627/1000000)), ((31/251),(220/251)), ((432451/1000000),(220/251)), ((55169/62500),1), ((31/251),(36499/200000)), ((31/251),(135603/250000)), ((200559/250000),1)]
def cutGroup2 : List Cut := [⟨9,6,false,(701907/1000000)⟩, ⟨10,6,true,(3997/12500)⟩, ⟨11,4,false,(75319/100000)⟩, ⟨11,7,false,(273239/500000)⟩, ⟨12,6,false,(57961/100000)⟩, ⟨12,7,false,(440627/1000000)⟩, ⟨13,6,true,(67827/200000)⟩, ⟨14,9,true,(432451/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(373591/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(75319/100000)), ((626409/1000000),(430373/500000)), ((67827/200000),(57961/100000)), ((7699/40000),(362911/1000000)), ((479169/1000000),(369771/500000)), ((432451/1000000),(652509/1000000)), ((55169/62500),1), ((31/251),(36499/200000)), ((31/251),(135603/250000)), ((200559/250000),1)]
def cutGroup3 : List Cut := [⟨15,8,false,(369771/500000)⟩, ⟨16,8,true,(380439/1000000)⟩, ⟨17,8,true,(397027/1000000)⟩, ⟨18,8,true,(479169/1000000)⟩, ⟨19,9,false,(150927/200000)⟩, ⟨20,7,true,(7699/40000)⟩, ⟨21,7,false,(362911/1000000)⟩, ⟨22,9,false,(652509/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(373591/1000000)), ((31/251),(300793/1000000)), ((158277/250000),(436927/500000)), ((163501/200000),(430373/500000)), ((23343/55000),(75319/100000)), ((163501/200000),(430373/500000)), ((89223/200000),(57961/100000)), ((43301/200000),(7/20)), ((479169/1000000),(369771/500000)), ((13601/31250),(652509/1000000)), ((55169/62500),1), ((31/251),(36499/200000)), ((31/251),(135603/250000)), ((200559/250000),1)]
def cutGroup4 : List Cut := [⟨23,7,true,(43301/200000)⟩, ⟨24,1,false,(300793/1000000)⟩, ⟨24,6,true,(89223/200000)⟩, ⟨24,7,false,(7/20)⟩, ⟨25,9,true,(13601/31250)⟩, ⟨26,3,false,(430373/500000)⟩, ⟨26,5,true,(163501/200000)⟩, ⟨27,2,false,(436927/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨28,3,false,(852307/1000000)⟩, ⟨28,4,true,(158277/250000)⟩, ⟨28,12,false,(243587/1000000)⟩, ⟨29,5,false,(852307/1000000)⟩, ⟨30,12,true,(63803/500000)⟩, ⟨31,1,true,(63803/500000)⟩, ⟨32,2,true,(164581/250000)⟩, ⟨33,9,true,(115879/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAEP hAEQ hAPR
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
  exact coordinate_false p hs hstate73

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmmm
