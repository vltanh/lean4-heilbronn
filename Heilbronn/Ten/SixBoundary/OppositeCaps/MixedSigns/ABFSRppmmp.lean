module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,4,2) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf3 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb4 := (Bracket.fact (6,9,4) false) :: tb3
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
  have hf6 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,2,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,5) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,8,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,1) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb11 := (Bracket.fact (5,6,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb12 := (Bracket.fact (6,4,2) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,7,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,4,2) false
    exact h
  let tb13 := (Bracket.fact (7,4,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb14 := (Bracket.fact (6,9,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb15 := (Bracket.fact (6,9,3) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb16 := (Bracket.fact (6,9,8) false) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,5,7) true) :: tb17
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
  have hf19 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb20 := (Bracket.fact (4,0,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht20
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb20 = some (Bracket.fact (0,7,8) false))
  let tb21 := (Bracket.fact (0,7,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((48400/63001))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((514555822101/759275000000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (2,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (0,1,9,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (8,4,5,9,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,2) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 8 4 5 9 0 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 75, 66], ⟨areaIndex (2,4,6), false, (63/125)⟩⟩, ⟨.polynomial 1, [79, 48, 76, 49, 20], ⟨areaIndex (2,4,6), true, (75469/500000)⟩⟩, ⟨.polynomial 2, [55, 49, 54, 50, 1], ⟨areaIndex (2,3,1), true, (3819/40000)⟩⟩, ⟨.polynomial 3, [74, 29, 61, 42, 13], ⟨areaIndex (3,1,9), true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [1, 67, 51, 76, 56, 68, 24], ⟨areaIndex (3,1,6), true, (26919/250000)⟩⟩, ⟨.polynomial 5, [54, 65, 41, 79, 53, 67, 9], ⟨areaIndex (0,4,7), true, (105883/1000000)⟩⟩, ⟨.polynomial 6, [79, 53, 72, 3, 76, 54, 25], ⟨areaIndex (3,4,6), true, (6857/40000)⟩⟩, ⟨.polynomial 7, [47, 83, 72, 4, 75, 55, 23], ⟨areaIndex (2,1,8), true, (109677/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,1,8), true, (109677/1000000)⟩, ⟨areaIndex (3,4,6), true, (6857/40000)⟩, ⟨areaIndex (0,4,7), true, (105883/1000000)⟩, ⟨areaIndex (3,1,6), true, (26919/250000)⟩, ⟨areaIndex (3,1,9), true, (99119/1000000)⟩, ⟨areaIndex (2,3,1), true, (3819/40000)⟩, ⟨areaIndex (2,4,6), true, (75469/500000)⟩, ⟨areaIndex (2,4,6), false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 54, 65, 5, 77, 55, 27], ⟨areaIndex (3,6,7), true, (10031/100000)⟩⟩, ⟨.polynomial 9, [75, 1, 65, 57, 74, 56, 28], ⟨areaIndex (4,6,8), true, (174473/1000000)⟩⟩, ⟨.polynomial 10, [67, 2, 64, 57, 66, 56, 29], ⟨areaIndex (6,7,8), true, (103357/1000000)⟩⟩, ⟨.polynomial 11, [83, 58, 50, 86, 75, 63, 25], ⟨areaIndex (2,5,6), true, (39731/250000)⟩⟩, ⟨.polynomial 12, [89, 43, 74, 60, 86, 48, 24], ⟨areaIndex (2,5,7), true, (132639/1000000)⟩⟩, ⟨.polynomial 13, [85, 44, 75, 54, 82, 49, 25], ⟨areaIndex (3,5,7), true, (150599/1000000)⟩⟩, ⟨.polynomial 14, [89, 80, 12], ⟨areaIndex (0,2,4), true, (168469/500000)⟩⟩, ⟨.polynomial 15, [90, 78, 3], ⟨areaIndex (0,2,5), true, (86231/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,2,5), true, (86231/250000)⟩, ⟨areaIndex (0,2,4), true, (168469/500000)⟩, ⟨areaIndex (3,5,7), true, (150599/1000000)⟩, ⟨areaIndex (2,5,7), true, (132639/1000000)⟩, ⟨areaIndex (2,5,6), true, (39731/250000)⟩, ⟨areaIndex (6,7,8), true, (103357/1000000)⟩, ⟨areaIndex (4,6,8), true, (174473/1000000)⟩, ⟨areaIndex (3,6,7), true, (10031/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 82, 9], ⟨areaIndex (0,3,4), true, (14297/40000)⟩⟩, ⟨.polynomial 17, [87, 78, 12], ⟨areaIndex (0,3,1), true, (73419/250000)⟩⟩, ⟨.polynomial 18, [88, 75, 9], ⟨areaIndex (0,3,7), true, (28631/100000)⟩⟩, ⟨.polynomial 19, [85, 75, 9], ⟨areaIndex (0,4,8), true, (360473/1000000)⟩⟩, ⟨.polynomial 20, [77, 76, 9], ⟨areaIndex (0,7,8), true, (289357/1000000)⟩⟩, ⟨.polynomial 21, [8, 64, 45], ⟨areaIndex (2,5,9), true, (318639/1000000)⟩⟩, ⟨.polynomial 22, [81, 41], ⟨areaIndex (2,1,8), true, (80399/500000)⟩⟩, ⟨.polynomial 23, [97, 42], ⟨areaIndex (2,1,7), true, (80399/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,1,7), true, (80399/500000)⟩, ⟨areaIndex (2,1,8), true, (80399/500000)⟩, ⟨areaIndex (2,5,9), true, (318639/1000000)⟩, ⟨areaIndex (0,7,8), true, (289357/1000000)⟩, ⟨areaIndex (0,4,8), true, (360473/1000000)⟩, ⟨areaIndex (0,3,7), true, (28631/100000)⟩, ⟨areaIndex (0,3,1), true, (73419/250000)⟩, ⟨areaIndex (0,3,4), true, (14297/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 42], ⟨areaIndex (0,1,7), true, (47087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [44, 72, 86, 100, 10, 73], ⟨areaIndex (2,4,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [45, 73, 87, 101, 9, 79, 67], ⟨areaIndex (3,4,6), true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [46, 74, 88, 102, 8, 78, 64], ⟨areaIndex (3,6,7), true, (1681/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [47, 75, 89, 103, 95, 77, 64], ⟨areaIndex (4,5,6), true, (27891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [48, 76, 90, 104, 88, 6], ⟨areaIndex (1,6,8), true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,9, true⟩, [47, 74, 85, 105, 39, 33], ⟨areaIndex (5,6,9), false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [47, 4, 97, 101, 93, 17, 66], ⟨areaIndex (5,6,7), true, (49691/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (5,6,7), true, (49691/500000)⟩, ⟨areaIndex (5,6,9), false, (308149/500000)⟩, ⟨areaIndex (1,6,8), true, (94371/1000000)⟩, ⟨areaIndex (4,5,6), true, (27891/200000)⟩, ⟨areaIndex (3,6,7), true, (1681/12500)⟩, ⟨areaIndex (3,4,6), true, (44171/200000)⟩, ⟨areaIndex (2,4,6), true, (163371/1000000)⟩, ⟨areaIndex (0,1,7), true, (47087/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [45, 4, 89, 102, 90, 28, 55], ⟨areaIndex (1,6,9), true, (4687/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [44, 23, 89, 99, 48, 75, 71], ⟨areaIndex (3,5,6), false, (316623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [45, 24, 90, 100, 46, 34], ⟨areaIndex (4,1,6), false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 62, 10, 97, 20, 84, 83], ⟨areaIndex (2,4,7), true, (222673/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 63, 11, 98, 19, 78, 77], ⟨areaIndex (3,4,7), true, (198869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 64, 12, 99, 103, 8, 69], ⟨areaIndex (4,6,7), true, (62919/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 8, 94, 99, 117, 35, 88], ⟨areaIndex (2,3,6), true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [45, 70, 15, 3, 118, 55, 53], ⟨areaIndex (0,3,7), false, (173711/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,7), false, (173711/250000)⟩, ⟨areaIndex (2,3,6), true, (18661/200000)⟩, ⟨areaIndex (4,6,7), true, (62919/500000)⟩, ⟨areaIndex (3,4,7), true, (198869/1000000)⟩, ⟨areaIndex (2,4,7), true, (222673/1000000)⟩, ⟨areaIndex (4,1,6), false, (659989/1000000)⟩, ⟨areaIndex (3,5,6), false, (316623/500000)⟩, ⟨areaIndex (1,6,9), true, (4687/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 71, 16, 4, 18, 73, 66], ⟨areaIndex (5,7,9), true, (116941/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [44, 0, 84, 28, 117, 105, 99], ⟨areaIndex (0,1,7), true, (72429/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [45, 1, 85, 29, 89, 70, 9], ⟨areaIndex (1,6,7), true, (58051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [45, 74, 80, 6, 4, 17, 90], ⟨areaIndex (2,6,7), true, (100499/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [9, 1, 6, 75, 97, 41, 5], ⟨areaIndex (2,3,7), true, (46757/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 2, 7, 76, 78, 71, 70], ⟨areaIndex (5,7,9), true, (119209/1000000)⟩⟩, ⟨.polynomial 0, [121, 112, 20], ⟨areaIndex (0,2,4), true, (349371/1000000)⟩⟩, ⟨.polynomial 25, [122, 104, 3], ⟨areaIndex (0,2,7), true, (286499/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,7), true, (286499/1000000)⟩, ⟨areaIndex (0,2,4), true, (349371/1000000)⟩, ⟨areaIndex (5,7,9), true, (119209/1000000)⟩, ⟨areaIndex (2,3,7), true, (46757/500000)⟩, ⟨areaIndex (2,6,7), true, (100499/1000000)⟩, ⟨areaIndex (1,6,7), true, (58051/500000)⟩, ⟨areaIndex (0,1,7), true, (72429/500000)⟩, ⟨areaIndex (5,7,9), true, (116941/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [118, 114, 21], ⟨areaIndex (0,3,4), true, (81371/200000)⟩⟩, ⟨.polynomial 27, [119, 106, 21], ⟨areaIndex (0,3,7), true, (2003/6250)⟩⟩, ⟨.polynomial 28, [44, 8, 81], ⟨areaIndex (0,4,1), true, (343741/1000000)⟩⟩, ⟨.polynomial 29, [113, 9, 78], ⟨areaIndex (0,5,1), true, (165429/500000)⟩⟩, ⟨.polynomial 30, [16, 28, 83], ⟨areaIndex (2,4,1), true, (476471/1000000)⟩⟩, ⟨.polynomial 31, [84, 15, 10], ⟨areaIndex (4,1,6), true, (16747/50000)⟩⟩, ⟨.polynomial 32, [81, 22, 11], ⟨areaIndex (5,1,6), true, (77121/250000)⟩⟩, ⟨.polynomial 33, [23, 9, 77], ⟨areaIndex (5,6,9), true, (311591/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,9), true, (311591/1000000)⟩, ⟨areaIndex (5,1,6), true, (77121/250000)⟩, ⟨areaIndex (4,1,6), true, (16747/50000)⟩, ⟨areaIndex (2,4,1), true, (476471/1000000)⟩, ⟨areaIndex (0,5,1), true, (165429/500000)⟩, ⟨areaIndex (0,4,1), true, (343741/1000000)⟩, ⟨areaIndex (0,3,7), true, (2003/6250)⟩, ⟨areaIndex (0,3,4), true, (81371/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [9, 103, 131, 3, 75], ⟨areaIndex (2,4,6), true, (22151/125000)⟩⟩, ⟨.polynomial 2, [110, 104, 18, 4, 56], ⟨areaIndex (2,3,1), true, (105369/1000000)⟩⟩, ⟨.polynomial 3, [40, 84, 116, 97, 68], ⟨areaIndex (3,1,9), true, (101187/1000000)⟩⟩, ⟨.polynomial 34, [106, 39, 104, 8, 36, 125, 80], ⟨areaIndex (1,6,8), true, (29147/250000)⟩⟩, ⟨.polynomial 5, [109, 18, 96, 12, 7, 122, 64], ⟨areaIndex (0,4,7), true, (122681/1000000)⟩⟩, ⟨.polynomial 9, [127, 38, 117, 8, 41, 108, 80], ⟨areaIndex (4,6,8), true, (107047/500000)⟩⟩, ⟨.polynomial 10, [119, 39, 41, 109, 118, 38, 81], ⟨areaIndex (6,7,8), true, (131097/1000000)⟩⟩, ⟨.polynomial 11, [135, 110, 102, 138, 11, 24, 77], ⟨areaIndex (2,5,6), true, (33277/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,5,6), true, (33277/200000)⟩, ⟨areaIndex (6,7,8), true, (131097/1000000)⟩, ⟨areaIndex (4,6,8), true, (107047/500000)⟩, ⟨areaIndex (0,4,7), true, (122681/1000000)⟩, ⟨areaIndex (1,6,8), true, (29147/250000)⟩, ⟨areaIndex (3,1,9), true, (101187/1000000)⟩, ⟨areaIndex (2,3,1), true, (105369/1000000)⟩, ⟨areaIndex (2,4,6), true, (22151/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [48, 95, 126, 11, 16, 100, 76], ⟨areaIndex (2,5,7), true, (3711/25000)⟩⟩, ⟨.polynomial 35, [49, 88, 13, 108, 141, 19, 69], ⟨areaIndex (0,7,9), true, (14313/125000)⟩⟩, ⟨.polynomial 14, [141, 132, 9], ⟨areaIndex (0,2,4), true, (45401/125000)⟩⟩, ⟨.polynomial 15, [142, 130, 3], ⟨areaIndex (0,2,5), true, (70477/200000)⟩⟩, ⟨.polynomial 19, [134, 124, 6], ⟨areaIndex (0,4,8), true, (200047/500000)⟩⟩, ⟨.polynomial 36, [131, 3, 23], ⟨areaIndex (0,5,9), true, (326713/1000000)⟩⟩, ⟨.polynomial 37, [131, 126, 10], ⟨areaIndex (0,1,8), true, (75647/250000)⟩⟩, ⟨.polynomial 20, [128, 127, 8], ⟨areaIndex (0,7,8), true, (317097/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,7,8), true, (317097/1000000)⟩, ⟨areaIndex (0,1,8), true, (75647/250000)⟩, ⟨areaIndex (0,5,9), true, (326713/1000000)⟩, ⟨areaIndex (0,4,8), true, (200047/500000)⟩, ⟨areaIndex (0,2,5), true, (70477/200000)⟩, ⟨areaIndex (0,2,4), true, (45401/125000)⟩, ⟨areaIndex (0,7,9), true, (14313/125000)⟩, ⟨areaIndex (2,5,7), true, (3711/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 38, [3, 93], ⟨areaIndex (2,4,8), true, (26047/200000)⟩⟩, ⟨.polynomial 22, [2, 92], ⟨areaIndex (2,1,8), true, (21799/125000)⟩⟩, ⟨.polynomial 23, [26, 93], ⟨areaIndex (2,1,7), true, (516/3125)⟩⟩, ⟨.polynomial 39, [23], ⟨areaIndex (0,3,1), true, (165429/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [97, 19, 142, 151, 138, 11, 111], ⟨areaIndex (5,6,7), true, (12559/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [96, 124, 138, 152, 10, 24], ⟨areaIndex (2,4,6), true, (180177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [97, 125, 139, 153, 29, 131, 119], ⟨areaIndex (3,4,6), true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [98, 126, 140, 154, 29, 34, 116], ⟨areaIndex (3,6,7), true, (70961/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,7), true, (70961/500000)⟩, ⟨areaIndex (3,4,6), true, (115731/500000)⟩, ⟨areaIndex (2,4,6), true, (180177/1000000)⟩, ⟨areaIndex (5,6,7), true, (12559/125000)⟩, ⟨areaIndex (0,3,1), true, (165429/500000)⟩, ⟨areaIndex (2,1,7), true, (516/3125)⟩, ⟨areaIndex (2,1,8), true, (21799/125000)⟩, ⟨areaIndex (2,4,8), true, (26047/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [99, 127, 141, 155, 14, 123, 103], ⟨areaIndex (6,7,9), true, (48807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [41, 1, 138, 151, 139, 22, 104], ⟨areaIndex (1,6,9), true, (18819/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [94, 113, 40, 21, 12, 115, 108], ⟨areaIndex (5,7,9), true, (24373/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [94, 21, 139, 149, 104, 10], ⟨areaIndex (2,4,6), false, (251737/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [94, 111, 42, 146, 17, 133, 31], ⟨areaIndex (2,4,7), true, (23371/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [95, 112, 43, 147, 36, 127, 126], ⟨areaIndex (3,4,7), true, (41167/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [96, 113, 44, 148, 152, 57, 32], ⟨areaIndex (4,6,7), true, (17161/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [95, 27, 143, 148, 166, 29, 137], ⟨areaIndex (2,3,6), true, (94527/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,6), true, (94527/1000000)⟩, ⟨areaIndex (4,6,7), true, (17161/125000)⟩, ⟨areaIndex (3,4,7), true, (41167/200000)⟩, ⟨areaIndex (2,4,7), true, (23371/100000)⟩, ⟨areaIndex (2,4,6), false, (251737/500000)⟩, ⟨areaIndex (5,7,9), true, (24373/200000)⟩, ⟨areaIndex (1,6,9), true, (18819/200000)⟩, ⟨areaIndex (6,7,9), true, (48807/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [94, 119, 13, 3, 167, 104, 102], ⟨areaIndex (0,3,7), false, (346293/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [92, 6, 132, 24, 165, 37, 147], ⟨areaIndex (0,1,7), true, (152479/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [93, 7, 133, 25, 137, 35, 8], ⟨areaIndex (1,6,7), true, (119829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [93, 122, 128, 5, 3, 13, 138], ⟨areaIndex (2,6,7), true, (102411/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [57, 1, 5, 123, 145, 34, 4], ⟨areaIndex (2,3,7), true, (23947/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [58, 2, 6, 124, 126, 119, 37], ⟨areaIndex (5,7,9), true, (123801/1000000)⟩⟩, ⟨.polynomial 0, [169, 160, 16], ⟨areaIndex (0,2,4), true, (366177/1000000)⟩⟩, ⟨.polynomial 25, [170, 152, 3], ⟨areaIndex (0,2,7), true, (288411/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,7), true, (288411/1000000)⟩, ⟨areaIndex (0,2,4), true, (366177/1000000)⟩, ⟨areaIndex (5,7,9), true, (123801/1000000)⟩, ⟨areaIndex (2,3,7), true, (23947/250000)⟩, ⟨areaIndex (2,6,7), true, (102411/1000000)⟩, ⟨areaIndex (1,6,7), true, (119829/1000000)⟩, ⟨areaIndex (0,1,7), true, (152479/1000000)⟩, ⟨areaIndex (0,3,7), false, (346293/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [166, 162, 17], ⟨areaIndex (0,3,4), true, (208731/500000)⟩⟩, ⟨.polynomial 27, [167, 154, 17], ⟨areaIndex (0,3,7), true, (163961/500000)⟩⟩, ⟨.polynomial 28, [37, 8, 129], ⟨areaIndex (0,4,1), true, (2301/6250)⟩⟩, ⟨.polynomial 29, [161, 9, 126], ⟨areaIndex (0,5,1), true, (338479/1000000)⟩⟩, ⟨.polynomial 30, [15, 25, 131], ⟨areaIndex (2,4,1), true, (49183/100000)⟩⟩, ⟨.polynomial 31, [132, 14, 10], ⟨areaIndex (4,1,6), true, (350117/1000000)⟩⟩, ⟨.polynomial 33, [25, 8, 21], ⟨areaIndex (5,6,9), true, (321887/1000000)⟩⟩, ⟨.polynomial 1, [8, 150, 178, 2, 122], ⟨areaIndex (2,4,6), true, (18411/100000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,4,6), true, (18411/100000)⟩, ⟨areaIndex (5,6,9), true, (321887/1000000)⟩, ⟨areaIndex (4,1,6), true, (350117/1000000)⟩, ⟨areaIndex (2,4,1), true, (49183/100000)⟩, ⟨areaIndex (0,5,1), true, (338479/1000000)⟩, ⟨areaIndex (0,4,1), true, (2301/6250)⟩, ⟨areaIndex (0,3,7), true, (163961/500000)⟩, ⟨areaIndex (0,3,4), true, (208731/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [157, 151, 16, 3, 20], ⟨areaIndex (2,3,1), true, (109519/1000000)⟩⟩, ⟨.polynomial 3, [29, 131, 163, 144, 115], ⟨areaIndex (3,1,9), true, (53213/500000)⟩⟩, ⟨.polynomial 34, [153, 37, 151, 7, 32, 172, 127], ⟨areaIndex (1,6,8), true, (31763/250000)⟩⟩, ⟨.polynomial 5, [156, 17, 143, 11, 6, 169, 111], ⟨areaIndex (0,4,7), true, (126123/1000000)⟩⟩, ⟨.polynomial 9, [174, 34, 164, 7, 39, 155, 127], ⟨areaIndex (4,6,8), true, (228809/1000000)⟩⟩, ⟨.polynomial 10, [166, 35, 37, 156, 165, 34, 128], ⟨areaIndex (6,7,8), true, (70447/500000)⟩⟩, ⟨.polynomial 11, [182, 157, 149, 185, 10, 22, 124], ⟨areaIndex (2,5,6), true, (168089/1000000)⟩⟩, ⟨.polynomial 12, [43, 142, 173, 10, 15, 147, 123], ⟨areaIndex (2,5,7), true, (37893/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,5,7), true, (37893/250000)⟩, ⟨areaIndex (2,5,6), true, (168089/1000000)⟩, ⟨areaIndex (6,7,8), true, (70447/500000)⟩, ⟨areaIndex (4,6,8), true, (228809/1000000)⟩, ⟨areaIndex (0,4,7), true, (126123/1000000)⟩, ⟨areaIndex (1,6,8), true, (31763/250000)⟩, ⟨areaIndex (3,1,9), true, (53213/500000)⟩, ⟨areaIndex (2,3,1), true, (109519/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [44, 135, 12, 155, 188, 18, 116], ⟨areaIndex (0,7,9), true, (58851/500000)⟩⟩, ⟨.polynomial 14, [188, 179, 9], ⟨areaIndex (0,2,4), true, (37011/100000)⟩⟩, ⟨.polynomial 15, [189, 177, 3], ⟨areaIndex (0,2,5), true, (354089/1000000)⟩⟩, ⟨.polynomial 19, [181, 171, 6], ⟨areaIndex (0,4,8), true, (414809/1000000)⟩⟩, ⟨.polynomial 37, [177, 172, 9], ⟨areaIndex (0,1,8), true, (78263/250000)⟩⟩, ⟨.polynomial 20, [174, 173, 7], ⟨areaIndex (0,7,8), true, (163447/500000)⟩⟩, ⟨.polynomial 38, [2, 139], ⟨areaIndex (2,4,8), true, (5401/40000)⟩⟩, ⟨.polynomial 22, [2, 138], ⟨areaIndex (2,1,8), true, (180423/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,1,8), true, (180423/1000000)⟩, ⟨areaIndex (2,4,8), true, (5401/40000)⟩, ⟨areaIndex (0,7,8), true, (163447/500000)⟩, ⟨areaIndex (0,1,8), true, (78263/250000)⟩, ⟨areaIndex (0,4,8), true, (414809/1000000)⟩, ⟨areaIndex (0,2,5), true, (354089/1000000)⟩, ⟨areaIndex (0,2,4), true, (37011/100000)⟩, ⟨areaIndex (0,7,9), true, (58851/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [24, 139], ⟨areaIndex (2,1,7), true, (83111/500000)⟩⟩, ⟨.polynomial 39, [21], ⟨areaIndex (0,3,1), true, (338479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [143, 18, 188, 197, 184, 10, 157], ⟨areaIndex (5,6,7), true, (50447/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [142, 170, 184, 198, 9, 22], ⟨areaIndex (2,4,6), true, (92477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [143, 171, 185, 199, 27, 177, 165], ⟨areaIndex (3,4,6), true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [144, 172, 186, 200, 27, 32, 162], ⟨areaIndex (3,6,7), true, (144007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [145, 173, 187, 201, 13, 169, 149], ⟨areaIndex (6,7,9), true, (983/10000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [38, 1, 184, 197, 185, 21, 150], ⟨areaIndex (1,6,9), true, (47401/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,6,9), true, (47401/500000)⟩, ⟨areaIndex (6,7,9), true, (983/10000)⟩, ⟨areaIndex (3,6,7), true, (144007/1000000)⟩, ⟨areaIndex (3,4,6), true, (116869/500000)⟩, ⟨areaIndex (2,4,6), true, (92477/500000)⟩, ⟨areaIndex (5,6,7), true, (50447/500000)⟩, ⟨areaIndex (0,3,1), true, (338479/1000000)⟩, ⟨areaIndex (2,1,7), true, (83111/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [139, 19, 184, 194, 149, 9], ⟨areaIndex (2,4,6), false, (502883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [139, 156, 39, 191, 15, 178, 28], ⟨areaIndex (2,4,7), true, (118423/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [140, 157, 40, 192, 33, 172, 171], ⟨areaIndex (3,4,7), true, (207329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [141, 158, 41, 193, 197, 102, 29], ⟨areaIndex (4,6,7), true, (139963/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [140, 25, 188, 193, 211, 27, 182], ⟨areaIndex (2,3,6), true, (297/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [139, 164, 12, 3, 212, 149, 147], ⟨areaIndex (0,3,7), false, (86493/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [139, 163, 177, 4, 181, 32, 6], ⟨areaIndex (1,6,7), true, (1887/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [138, 41, 178, 23, 211, 35, 193], ⟨areaIndex (0,1,7), true, (153899/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,7), true, (153899/1000000)⟩, ⟨areaIndex (1,6,7), true, (1887/15625)⟩, ⟨areaIndex (0,3,7), false, (86493/125000)⟩, ⟨areaIndex (2,3,6), true, (297/3125)⟩, ⟨areaIndex (4,6,7), true, (139963/1000000)⟩, ⟨areaIndex (3,4,7), true, (207329/1000000)⟩, ⟨areaIndex (2,4,7), true, (118423/500000)⟩, ⟨areaIndex (2,4,6), false, (502883/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [138, 167, 173, 5, 3, 12, 183], ⟨areaIndex (2,6,7), true, (102973/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [102, 2, 5, 168, 190, 32, 4], ⟨areaIndex (2,3,7), true, (9679/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [103, 3, 6, 169, 171, 164, 35], ⟨areaIndex (5,7,9), true, (31313/250000)⟩⟩, ⟨.polynomial 0, [214, 205, 15], ⟨areaIndex (0,2,4), true, (185477/500000)⟩⟩, ⟨.polynomial 25, [215, 197, 3], ⟨areaIndex (0,2,7), true, (288973/1000000)⟩⟩, ⟨.polynomial 26, [211, 207, 16], ⟨areaIndex (0,3,4), true, (209869/500000)⟩⟩, ⟨.polynomial 27, [212, 199, 16], ⟨areaIndex (0,3,7), true, (330007/1000000)⟩⟩, ⟨.polynomial 28, [35, 7, 174], ⟨areaIndex (0,4,1), true, (186511/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,1), true, (186511/500000)⟩, ⟨areaIndex (0,3,7), true, (330007/1000000)⟩, ⟨areaIndex (0,3,4), true, (209869/500000)⟩, ⟨areaIndex (0,2,7), true, (288973/1000000)⟩, ⟨areaIndex (0,2,4), true, (185477/500000)⟩, ⟨areaIndex (5,7,9), true, (31313/250000)⟩, ⟨areaIndex (2,3,7), true, (9679/100000)⟩, ⟨areaIndex (2,6,7), true, (102973/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [206, 8, 171], ⟨areaIndex (0,5,1), true, (339899/1000000)⟩⟩, ⟨.polynomial 30, [15, 24, 176], ⟨areaIndex (2,4,1), true, (124017/250000)⟩⟩, ⟨.polynomial 40, [16, 189, 175], ⟨areaIndex (2,4,9), true, (211423/500000)⟩⟩, ⟨.polynomial 31, [178, 15, 12], ⟨areaIndex (4,1,6), true, (353731/1000000)⟩⟩, ⟨.polynomial 33, [25, 9, 21], ⟨areaIndex (5,6,9), true, (162223/500000)⟩⟩, ⟨.polynomial 1, [9, 196, 224, 3, 168], ⟨areaIndex (2,4,6), true, (46511/250000)⟩⟩, ⟨.polynomial 2, [203, 197, 17, 4, 21], ⟨areaIndex (2,3,1), true, (2219/20000)⟩⟩, ⟨.polynomial 3, [29, 177, 209, 190, 161], ⟨areaIndex (3,1,9), true, (43/400)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,1,9), true, (43/400)⟩, ⟨areaIndex (2,3,1), true, (2219/20000)⟩, ⟨areaIndex (2,4,6), true, (46511/250000)⟩, ⟨areaIndex (5,6,9), true, (162223/500000)⟩, ⟨areaIndex (4,1,6), true, (353731/1000000)⟩, ⟨areaIndex (2,4,9), true, (211423/500000)⟩, ⟨areaIndex (2,4,1), true, (124017/250000)⟩, ⟨areaIndex (0,5,1), true, (339899/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 34, [199, 36, 197, 8, 32, 218, 173], ⟨areaIndex (1,6,8), true, (130503/1000000)⟩⟩, ⟨.polynomial 5, [202, 17, 189, 12, 7, 215, 157], ⟨areaIndex (0,4,7), true, (31737/250000)⟩⟩, ⟨.polynomial 9, [220, 34, 210, 8, 38, 201, 173], ⟨areaIndex (4,6,8), true, (23417/100000)⟩⟩, ⟨.polynomial 10, [212, 35, 37, 202, 211, 34, 174], ⟨areaIndex (6,7,8), true, (144527/1000000)⟩⟩, ⟨.polynomial 11, [228, 203, 195, 231, 11, 23, 170], ⟨areaIndex (2,5,6), true, (42139/250000)⟩⟩, ⟨.polynomial 12, [42, 188, 219, 11, 16, 193, 169], ⟨areaIndex (2,5,7), true, (76199/500000)⟩⟩, ⟨.polynomial 35, [43, 181, 13, 201, 234, 19, 162], ⟨areaIndex (0,7,9), true, (11853/100000)⟩⟩, ⟨.polynomial 14, [234, 225, 9], ⟨areaIndex (0,2,4), true, (93011/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,2,4), true, (93011/250000)⟩, ⟨areaIndex (0,7,9), true, (11853/100000)⟩, ⟨areaIndex (2,5,7), true, (76199/500000)⟩, ⟨areaIndex (2,5,6), true, (42139/250000)⟩, ⟨areaIndex (6,7,8), true, (144527/1000000)⟩, ⟨areaIndex (4,6,8), true, (23417/100000)⟩, ⟨areaIndex (0,4,7), true, (31737/250000)⟩, ⟨areaIndex (1,6,8), true, (130503/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 15, [235, 223, 3], ⟨areaIndex (0,2,5), true, (88639/250000)⟩⟩, ⟨.polynomial 19, [227, 217, 6], ⟨areaIndex (0,4,8), true, (42017/100000)⟩⟩, ⟨.polynomial 37, [223, 218, 9], ⟨areaIndex (0,1,8), true, (316503/1000000)⟩⟩, ⟨.polynomial 20, [220, 219, 7], ⟨areaIndex (0,7,8), true, (330527/1000000)⟩⟩, ⟨.polynomial 38, [2, 185], ⟨areaIndex (2,4,8), true, (13677/100000)⟩⟩, ⟨.polynomial 22, [2, 184], ⟨areaIndex (2,1,8), true, (45603/250000)⟩⟩, ⟨.polynomial 23, [25, 185], ⟨areaIndex (2,1,7), true, (83273/500000)⟩⟩, ⟨.polynomial 39, [22], ⟨areaIndex (0,3,1), true, (339899/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,1), true, (339899/1000000)⟩, ⟨areaIndex (2,1,7), true, (83273/500000)⟩, ⟨areaIndex (2,1,8), true, (45603/250000)⟩, ⟨areaIndex (2,4,8), true, (13677/100000)⟩, ⟨areaIndex (0,7,8), true, (330527/1000000)⟩, ⟨areaIndex (0,1,8), true, (316503/1000000)⟩, ⟨areaIndex (0,4,8), true, (42017/100000)⟩, ⟨areaIndex (0,2,5), true, (88639/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [189, 18, 234, 243, 230, 10, 203], ⟨areaIndex (5,6,7), true, (20201/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [188, 216, 230, 244, 9, 23], ⟨areaIndex (2,4,6), true, (93139/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [189, 217, 231, 245, 28, 223, 211], ⟨areaIndex (3,4,6), true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [190, 218, 232, 246, 28, 33, 208], ⟨areaIndex (3,6,7), true, (14467/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [191, 219, 233, 247, 13, 215, 195], ⟨areaIndex (6,7,9), true, (49239/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [39, 1, 230, 243, 231, 21, 196], ⟨areaIndex (1,6,9), true, (23737/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [185, 19, 230, 240, 195, 9], ⟨areaIndex (2,4,6), false, (502667/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [185, 202, 39, 237, 33, 217, 216], ⟨areaIndex (3,4,7), true, (4153/20000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,7), true, (4153/20000)⟩, ⟨areaIndex (2,4,6), false, (502667/1000000)⟩, ⟨areaIndex (1,6,9), true, (23737/250000)⟩, ⟨areaIndex (6,7,9), true, (49239/500000)⟩, ⟨areaIndex (3,6,7), true, (14467/100000)⟩, ⟨areaIndex (3,4,6), true, (117113/500000)⟩, ⟨areaIndex (2,4,6), true, (93139/500000)⟩, ⟨areaIndex (5,6,7), true, (20201/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [186, 203, 40, 238, 242, 147, 28], ⟨areaIndex (4,6,7), true, (35143/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [186, 38, 18, 239, 17, 226, 30], ⟨areaIndex (2,4,7), true, (7429/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [186, 25, 234, 239, 257, 27, 228], ⟨areaIndex (2,3,6), true, (5951/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [185, 210, 12, 1, 258, 195, 193], ⟨areaIndex (0,3,7), false, (172941/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [185, 209, 223, 2, 227, 32, 6], ⟨areaIndex (1,6,7), true, (121193/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [184, 42, 224, 23, 257, 36, 239], ⟨areaIndex (0,1,7), true, (154433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [184, 213, 219, 6, 3, 12, 229], ⟨areaIndex (2,6,7), true, (25783/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [148, 2, 6, 214, 236, 32, 4], ⟨areaIndex (2,3,7), true, (19427/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,7), true, (19427/200000)⟩, ⟨areaIndex (2,6,7), true, (25783/250000)⟩, ⟨areaIndex (0,1,7), true, (154433/1000000)⟩, ⟨areaIndex (1,6,7), true, (121193/1000000)⟩, ⟨areaIndex (0,3,7), false, (172941/250000)⟩, ⟨areaIndex (2,3,6), true, (5951/62500)⟩, ⟨areaIndex (2,4,7), true, (7429/31250)⟩, ⟨areaIndex (4,6,7), true, (35143/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [149, 3, 7, 215, 217, 210, 35], ⟨areaIndex (5,7,9), true, (125613/1000000)⟩⟩, ⟨.polynomial 0, [260, 251, 15], ⟨areaIndex (0,2,4), true, (186139/500000)⟩⟩, ⟨.polynomial 25, [261, 243, 3], ⟨areaIndex (0,2,7), true, (72283/250000)⟩⟩, ⟨.polynomial 26, [257, 253, 16], ⟨areaIndex (0,3,4), true, (210113/500000)⟩⟩, ⟨.polynomial 27, [258, 245, 16], ⟨areaIndex (0,3,7), true, (33067/100000)⟩⟩, ⟨.polynomial 28, [35, 7, 220], ⟨areaIndex (0,4,1), true, (374381/1000000)⟩⟩, ⟨.polynomial 29, [252, 8, 217], ⟨areaIndex (0,5,1), true, (340433/1000000)⟩⟩, ⟨.polynomial 30, [13, 24, 222], ⟨areaIndex (2,4,1), true, (248637/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,1), true, (248637/500000)⟩, ⟨areaIndex (0,5,1), true, (340433/1000000)⟩, ⟨areaIndex (0,4,1), true, (374381/1000000)⟩, ⟨areaIndex (0,3,7), true, (33067/100000)⟩, ⟨areaIndex (0,3,4), true, (210113/500000)⟩, ⟨areaIndex (0,2,7), true, (72283/250000)⟩, ⟨areaIndex (0,2,4), true, (186139/500000)⟩, ⟨areaIndex (5,7,9), true, (125613/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [14, 235, 221], ⟨areaIndex (2,4,9), true, (26483/62500)⟩⟩, ⟨.polynomial 31, [224, 16, 12], ⟨areaIndex (4,1,6), true, (70953/200000)⟩⟩, ⟨.polynomial 33, [25, 9, 21], ⟨areaIndex (5,6,9), true, (40637/125000)⟩⟩, ⟨.polynomial 1, [9, 242, 270, 3, 214], ⟨areaIndex (2,4,6), true, (186587/1000000)⟩⟩, ⟨.polynomial 2, [249, 243, 17, 4, 21], ⟨areaIndex (2,3,1), true, (557/5000)⟩⟩, ⟨.polynomial 3, [29, 223, 255, 236, 207], ⟨areaIndex (3,1,9), true, (1077/10000)⟩⟩, ⟨.polynomial 34, [245, 36, 243, 8, 32, 264, 219], ⟨areaIndex (1,6,8), true, (131677/1000000)⟩⟩, ⟨.polynomial 5, [248, 17, 235, 12, 7, 261, 203], ⟨areaIndex (0,4,7), true, (127207/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,7), true, (127207/1000000)⟩, ⟨areaIndex (1,6,8), true, (131677/1000000)⟩, ⟨areaIndex (3,1,9), true, (1077/10000)⟩, ⟨areaIndex (2,3,1), true, (557/5000)⟩, ⟨areaIndex (2,4,6), true, (186587/1000000)⟩, ⟨areaIndex (5,6,9), true, (40637/125000)⟩, ⟨areaIndex (4,1,6), true, (70953/200000)⟩, ⟨areaIndex (2,4,9), true, (26483/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [266, 34, 256, 8, 38, 247, 219], ⟨areaIndex (4,6,8), true, (118003/500000)⟩⟩, ⟨.polynomial 10, [258, 35, 37, 248, 257, 34, 220], ⟨areaIndex (6,7,8), true, (145803/1000000)⟩⟩, ⟨.polynomial 11, [274, 249, 241, 277, 11, 23, 216], ⟨areaIndex (2,5,6), true, (42181/250000)⟩⟩, ⟨.polynomial 12, [42, 234, 265, 11, 16, 239, 215], ⟨areaIndex (2,5,7), true, (152631/1000000)⟩⟩, ⟨.polynomial 35, [43, 227, 13, 247, 280, 19, 208], ⟨areaIndex (0,7,9), true, (118761/1000000)⟩⟩, ⟨.polynomial 14, [280, 271, 9], ⟨areaIndex (0,2,4), true, (372587/1000000)⟩⟩, ⟨.polynomial 15, [281, 269, 3], ⟨areaIndex (0,2,5), true, (88681/250000)⟩⟩, ⟨.polynomial 19, [273, 263, 6], ⟨areaIndex (0,4,8), true, (211003/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,8), true, (211003/500000)⟩, ⟨areaIndex (0,2,5), true, (88681/250000)⟩, ⟨areaIndex (0,2,4), true, (372587/1000000)⟩, ⟨areaIndex (0,7,9), true, (118761/1000000)⟩, ⟨areaIndex (2,5,7), true, (152631/1000000)⟩, ⟨areaIndex (2,5,6), true, (42181/250000)⟩, ⟨areaIndex (6,7,8), true, (145803/1000000)⟩, ⟨areaIndex (4,6,8), true, (118003/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [269, 264, 9], ⟨areaIndex (0,1,8), true, (317677/1000000)⟩⟩, ⟨.polynomial 20, [266, 265, 7], ⟨areaIndex (0,7,8), true, (331803/1000000)⟩⟩, ⟨.polynomial 38, [2, 231], ⟨areaIndex (2,4,8), true, (17171/125000)⟩⟩, ⟨.polynomial 22, [2, 230], ⟨areaIndex (2,1,8), true, (183089/1000000)⟩⟩, ⟨.polynomial 23, [25, 231], ⟨areaIndex (2,1,7), true, (166637/1000000)⟩⟩, ⟨.polynomial 39, [22], ⟨areaIndex (0,3,1), true, (340433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [235, 18, 280, 289, 276, 10, 249], ⟨areaIndex (5,6,7), true, (101037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [234, 262, 276, 290, 9, 23], ⟨areaIndex (2,4,6), true, (93327/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,4,6), true, (93327/500000)⟩, ⟨areaIndex (5,6,7), true, (101037/1000000)⟩, ⟨areaIndex (0,3,1), true, (340433/1000000)⟩, ⟨areaIndex (2,1,7), true, (166637/1000000)⟩, ⟨areaIndex (2,1,8), true, (183089/1000000)⟩, ⟨areaIndex (2,4,8), true, (17171/125000)⟩, ⟨areaIndex (0,7,8), true, (331803/1000000)⟩, ⟨areaIndex (0,1,8), true, (317677/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [235, 263, 277, 291, 28, 269, 257], ⟨areaIndex (3,4,6), true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [236, 264, 278, 292, 28, 33, 254], ⟨areaIndex (3,6,7), true, (72443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [237, 265, 279, 293, 13, 261, 241], ⟨areaIndex (6,7,9), true, (98527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [39, 1, 276, 289, 277, 21, 242], ⟨areaIndex (1,6,9), true, (1484/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [231, 19, 276, 286, 241, 9], ⟨areaIndex (2,4,6), false, (251297/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [231, 248, 39, 283, 33, 263, 262], ⟨areaIndex (3,4,7), true, (207719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [232, 249, 40, 284, 288, 193, 28], ⟨areaIndex (4,6,7), true, (28151/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [232, 38, 18, 285, 17, 272, 30], ⟨areaIndex (2,4,7), true, (238071/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,7), true, (238071/1000000)⟩, ⟨areaIndex (4,6,7), true, (28151/200000)⟩, ⟨areaIndex (3,4,7), true, (207719/1000000)⟩, ⟨areaIndex (2,4,6), false, (251297/500000)⟩, ⟨areaIndex (1,6,9), true, (1484/15625)⟩, ⟨areaIndex (6,7,9), true, (98527/1000000)⟩, ⟨areaIndex (3,6,7), true, (72443/500000)⟩, ⟨areaIndex (3,4,6), true, (234331/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [232, 25, 280, 285, 303, 27, 274], ⟨areaIndex (2,3,6), true, (11909/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [231, 256, 12, 1, 304, 241, 239], ⟨areaIndex (0,3,7), false, (345847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [231, 255, 269, 2, 273, 32, 6], ⟨areaIndex (1,6,7), true, (121311/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [230, 42, 270, 23, 303, 36, 285], ⟨areaIndex (0,1,7), true, (38647/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [230, 259, 265, 6, 3, 12, 275], ⟨areaIndex (2,6,7), true, (51589/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [194, 2, 6, 260, 282, 32, 4], ⟨areaIndex (2,3,7), true, (24311/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [195, 3, 7, 261, 263, 256, 35], ⟨areaIndex (5,7,9), true, (15713/125000)⟩⟩, ⟨.polynomial 0, [306, 297, 15], ⟨areaIndex (0,2,4), true, (186327/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,2,4), true, (186327/500000)⟩, ⟨areaIndex (5,7,9), true, (15713/125000)⟩, ⟨areaIndex (2,3,7), true, (24311/250000)⟩, ⟨areaIndex (2,6,7), true, (51589/500000)⟩, ⟨areaIndex (0,1,7), true, (38647/250000)⟩, ⟨areaIndex (1,6,7), true, (121311/1000000)⟩, ⟨areaIndex (0,3,7), false, (345847/500000)⟩, ⟨areaIndex (2,3,6), true, (11909/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [307, 289, 3], ⟨areaIndex (0,2,7), true, (144589/500000)⟩⟩, ⟨.polynomial 26, [303, 299, 16], ⟨areaIndex (0,3,4), true, (420331/1000000)⟩⟩, ⟨.polynomial 27, [304, 291, 16], ⟨areaIndex (0,3,7), true, (165443/500000)⟩⟩, ⟨.polynomial 28, [35, 7, 266], ⟨areaIndex (0,4,1), true, (74959/200000)⟩⟩, ⟨.polynomial 29, [298, 8, 263], ⟨areaIndex (0,5,1), true, (85147/250000)⟩⟩, ⟨.polynomial 30, [13, 24, 268], ⟨areaIndex (2,4,1), true, (124427/250000)⟩⟩, ⟨.polynomial 40, [14, 281, 267], ⟨areaIndex (2,4,9), true, (424071/1000000)⟩⟩, ⟨.polynomial 31, [270, 16, 12], ⟨areaIndex (4,1,6), true, (177533/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,1,6), true, (177533/500000)⟩, ⟨areaIndex (2,4,9), true, (424071/1000000)⟩, ⟨areaIndex (2,4,1), true, (124427/250000)⟩, ⟨areaIndex (0,5,1), true, (85147/250000)⟩, ⟨areaIndex (0,4,1), true, (74959/200000)⟩, ⟨areaIndex (0,3,7), true, (165443/500000)⟩, ⟨areaIndex (0,3,4), true, (420331/1000000)⟩, ⟨areaIndex (0,2,7), true, (144589/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 33, [25, 9, 21], ⟨areaIndex (5,6,9), true, (81317/250000)⟩⟩, ⟨.polynomial 1, [9, 288, 316, 3, 260], ⟨areaIndex (2,4,6), true, (186761/1000000)⟩⟩, ⟨.polynomial 2, [295, 289, 17, 4, 21], ⟨areaIndex (2,3,1), true, (55777/500000)⟩⟩, ⟨.polynomial 3, [29, 269, 301, 282, 253], ⟨areaIndex (3,1,9), true, (1684/15625)⟩⟩, ⟨.polynomial 34, [291, 36, 289, 8, 32, 310, 265], ⟨areaIndex (1,6,8), true, (16509/125000)⟩⟩, ⟨.polynomial 5, [294, 17, 281, 12, 7, 307, 249], ⟨areaIndex (0,4,7), true, (127291/1000000)⟩⟩, ⟨.polynomial 9, [312, 34, 302, 8, 38, 293, 265], ⟨areaIndex (4,6,8), true, (118319/500000)⟩⟩, ⟨.polynomial 10, [304, 35, 37, 294, 303, 34, 266], ⟨areaIndex (6,7,8), true, (73121/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (6,7,8), true, (73121/500000)⟩, ⟨areaIndex (4,6,8), true, (118319/500000)⟩, ⟨areaIndex (0,4,7), true, (127291/1000000)⟩, ⟨areaIndex (1,6,8), true, (16509/125000)⟩, ⟨areaIndex (3,1,9), true, (1684/15625)⟩, ⟨areaIndex (2,3,1), true, (55777/500000)⟩, ⟨areaIndex (2,4,6), true, (186761/1000000)⟩, ⟨areaIndex (5,6,9), true, (81317/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [320, 295, 287, 323, 11, 23, 262], ⟨areaIndex (2,5,6), true, (6751/40000)⟩⟩, ⟨.polynomial 12, [42, 280, 311, 11, 16, 285, 261], ⟨areaIndex (2,5,7), true, (152713/1000000)⟩⟩, ⟨.polynomial 35, [43, 273, 13, 293, 326, 19, 254], ⟨areaIndex (0,7,9), true, (118827/1000000)⟩⟩, ⟨.polynomial 14, [326, 317, 9], ⟨areaIndex (0,2,4), true, (372761/1000000)⟩⟩, ⟨.polynomial 15, [327, 315, 3], ⟨areaIndex (0,2,5), true, (14191/40000)⟩⟩, ⟨.polynomial 19, [319, 309, 6], ⟨areaIndex (0,4,8), true, (211319/500000)⟩⟩, ⟨.polynomial 37, [315, 310, 9], ⟨areaIndex (0,1,8), true, (39759/125000)⟩⟩, ⟨.polynomial 20, [312, 311, 7], ⟨areaIndex (0,7,8), true, (166121/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,7,8), true, (166121/500000)⟩, ⟨areaIndex (0,1,8), true, (39759/125000)⟩, ⟨areaIndex (0,4,8), true, (211319/500000)⟩, ⟨areaIndex (0,2,5), true, (14191/40000)⟩, ⟨areaIndex (0,2,4), true, (372761/1000000)⟩, ⟨areaIndex (0,7,9), true, (118827/1000000)⟩, ⟨areaIndex (2,5,7), true, (152713/1000000)⟩, ⟨areaIndex (2,5,6), true, (6751/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 38, [2, 277], ⟨areaIndex (2,4,8), true, (68787/500000)⟩⟩, ⟨.polynomial 22, [2, 276], ⟨areaIndex (2,1,8), true, (45829/250000)⟩⟩, ⟨.polynomial 23, [25, 277], ⟨areaIndex (2,1,7), true, (20833/125000)⟩⟩, ⟨.polynomial 39, [22], ⟨areaIndex (0,3,1), true, (85147/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [281, 18, 326, 335, 322, 10, 295], ⟨areaIndex (5,6,7), true, (12631/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [280, 308, 322, 336, 9, 23], ⟨areaIndex (2,4,6), true, (5837/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [281, 309, 323, 337, 28, 315, 303], ⟨areaIndex (3,4,6), true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [282, 310, 324, 338, 28, 33, 300], ⟨areaIndex (3,6,7), true, (36239/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,6,7), true, (36239/250000)⟩, ⟨areaIndex (3,4,6), true, (234353/1000000)⟩, ⟨areaIndex (2,4,6), true, (5837/31250)⟩, ⟨areaIndex (5,6,7), true, (12631/125000)⟩, ⟨areaIndex (0,3,1), true, (85147/250000)⟩, ⟨areaIndex (2,1,7), true, (20833/125000)⟩, ⟨areaIndex (2,1,8), true, (45829/250000)⟩, ⟨areaIndex (2,4,8), true, (68787/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [283, 311, 325, 339, 13, 307, 287], ⟨areaIndex (6,7,9), true, (98541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [39, 1, 322, 335, 323, 21, 288], ⟨areaIndex (1,6,9), true, (47493/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [277, 19, 322, 332, 287, 9], ⟨areaIndex (2,4,6), false, (62821/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [277, 294, 39, 329, 33, 309, 308], ⟨areaIndex (3,4,7), true, (207733/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [278, 295, 40, 330, 334, 239, 28], ⟨areaIndex (4,6,7), true, (140809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [278, 38, 18, 331, 17, 318, 30], ⟨areaIndex (2,4,7), true, (119091/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [278, 25, 326, 331, 349, 27, 320], ⟨areaIndex (2,3,6), true, (95291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [277, 302, 12, 1, 350, 287, 285], ⟨areaIndex (0,3,7), false, (691671/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,3,7), false, (691671/1000000)⟩, ⟨areaIndex (2,3,6), true, (95291/1000000)⟩, ⟨areaIndex (2,4,7), true, (119091/500000)⟩, ⟨areaIndex (4,6,7), true, (140809/1000000)⟩, ⟨areaIndex (3,4,7), true, (207733/1000000)⟩, ⟨areaIndex (2,4,6), false, (62821/125000)⟩, ⟨areaIndex (1,6,9), true, (47493/500000)⟩, ⟨areaIndex (6,7,9), true, (98541/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [277, 301, 315, 2, 319, 32, 6], ⟨areaIndex (1,6,7), true, (60673/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [276, 42, 316, 23, 349, 36, 331], ⟨areaIndex (0,1,7), true, (154629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [276, 305, 311, 6, 3, 12, 321], ⟨areaIndex (2,6,7), true, (103193/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [240, 2, 6, 306, 328, 32, 4], ⟨areaIndex (2,3,7), true, (97281/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [241, 3, 7, 307, 309, 302, 35], ⟨areaIndex (5,7,9), true, (125729/1000000)⟩⟩, ⟨.polynomial 0, [352, 343, 15], ⟨areaIndex (0,2,4), true, (23299/62500)⟩⟩, ⟨.polynomial 25, [353, 335, 3], ⟨areaIndex (0,2,7), true, (289193/1000000)⟩⟩, ⟨.polynomial 26, [349, 345, 16], ⟨areaIndex (0,3,4), true, (420353/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,4), true, (420353/1000000)⟩, ⟨areaIndex (0,2,7), true, (289193/1000000)⟩, ⟨areaIndex (0,2,4), true, (23299/62500)⟩, ⟨areaIndex (5,7,9), true, (125729/1000000)⟩, ⟨areaIndex (2,3,7), true, (97281/1000000)⟩, ⟨areaIndex (2,6,7), true, (103193/1000000)⟩, ⟨areaIndex (0,1,7), true, (154629/1000000)⟩, ⟨areaIndex (1,6,7), true, (60673/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [350, 337, 16], ⟨areaIndex (0,3,7), true, (82739/250000)⟩⟩, ⟨.polynomial 28, [35, 7, 312], ⟨areaIndex (0,4,1), true, (9373/25000)⟩⟩, ⟨.polynomial 29, [344, 8, 309], ⟨areaIndex (0,5,1), true, (340629/1000000)⟩⟩, ⟨.polynomial 30, [13, 24, 314], ⟨areaIndex (2,4,1), true, (248923/500000)⟩⟩, ⟨.polynomial 40, [14, 327, 313], ⟨areaIndex (2,4,9), true, (212091/500000)⟩⟩, ⟨.polynomial 31, [316, 16, 12], ⟨areaIndex (4,1,6), true, (71031/200000)⟩⟩, ⟨.polynomial 33, [25, 9, 21], ⟨areaIndex (5,6,9), true, (162659/500000)⟩⟩, ⟨.polynomial 1, [9, 334, 362, 3, 306], ⟨areaIndex (2,4,6), true, (186819/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,4,6), true, (186819/1000000)⟩, ⟨areaIndex (5,6,9), true, (162659/500000)⟩, ⟨areaIndex (4,1,6), true, (71031/200000)⟩, ⟨areaIndex (2,4,9), true, (212091/500000)⟩, ⟨areaIndex (2,4,1), true, (248923/500000)⟩, ⟨areaIndex (0,5,1), true, (340629/1000000)⟩, ⟨areaIndex (0,4,1), true, (9373/25000)⟩, ⟨areaIndex (0,3,7), true, (82739/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 2, [341, 335, 17, 4, 21], ⟨areaIndex (2,3,1), true, (22321/200000)⟩⟩, ⟨.polynomial 3, [29, 315, 347, 328, 299], ⟨areaIndex (3,1,9), true, (53899/500000)⟩⟩, ⟨.polynomial 34, [337, 36, 335, 8, 32, 356, 311], ⟨areaIndex (1,6,8), true, (33051/250000)⟩⟩, ⟨.polynomial 5, [340, 17, 327, 12, 7, 353, 295], ⟨areaIndex (0,4,7), true, (127317/1000000)⟩⟩, ⟨.polynomial 9, [358, 34, 348, 8, 38, 339, 311], ⟨areaIndex (4,6,8), true, (59213/250000)⟩⟩, ⟨.polynomial 10, [350, 35, 37, 340, 349, 34, 312], ⟨areaIndex (6,7,8), true, (14639/100000)⟩⟩, ⟨.polynomial 11, [366, 341, 333, 369, 11, 23, 308], ⟨areaIndex (2,5,6), true, (168791/1000000)⟩⟩, ⟨.polynomial 12, [42, 326, 357, 11, 16, 331, 307], ⟨areaIndex (2,5,7), true, (152739/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,5,7), true, (152739/1000000)⟩, ⟨areaIndex (2,5,6), true, (168791/1000000)⟩, ⟨areaIndex (6,7,8), true, (14639/100000)⟩, ⟨areaIndex (4,6,8), true, (59213/250000)⟩, ⟨areaIndex (0,4,7), true, (127317/1000000)⟩, ⟨areaIndex (1,6,8), true, (33051/250000)⟩, ⟨areaIndex (3,1,9), true, (53899/500000)⟩, ⟨areaIndex (2,3,1), true, (22321/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [43, 319, 13, 339, 372, 19, 300], ⟨areaIndex (0,7,9), true, (59423/500000)⟩⟩, ⟨.polynomial 14, [372, 363, 9], ⟨areaIndex (0,2,4), true, (372819/1000000)⟩⟩, ⟨.polynomial 15, [373, 361, 3], ⟨areaIndex (0,2,5), true, (354791/1000000)⟩⟩, ⟨.polynomial 19, [365, 355, 6], ⟨areaIndex (0,4,8), true, (105713/250000)⟩⟩, ⟨.polynomial 37, [361, 356, 9], ⟨areaIndex (0,1,8), true, (79551/250000)⟩⟩, ⟨.polynomial 20, [358, 357, 7], ⟨areaIndex (0,7,8), true, (33239/100000)⟩⟩, ⟨.polynomial 38, [2, 323], ⟨areaIndex (2,4,8), true, (137643/1000000)⟩⟩, ⟨.polynomial 22, [2, 322], ⟨areaIndex (2,1,8), true, (183393/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,1,8), true, (183393/1000000)⟩, ⟨areaIndex (2,4,8), true, (137643/1000000)⟩, ⟨areaIndex (0,7,8), true, (33239/100000)⟩, ⟨areaIndex (0,1,8), true, (79551/250000)⟩, ⟨areaIndex (0,4,8), true, (105713/250000)⟩, ⟨areaIndex (0,2,5), true, (354791/1000000)⟩, ⟨areaIndex (0,2,4), true, (372819/1000000)⟩, ⟨areaIndex (0,7,9), true, (59423/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 23, [25, 323], ⟨areaIndex (2,1,7), true, (10417/62500)⟩⟩, ⟨.polynomial 39, [22], ⟨areaIndex (0,3,1), true, (340629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [327, 18, 372, 381, 368, 10, 341], ⟨areaIndex (5,6,7), true, (101051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [326, 354, 368, 382, 9, 23], ⟨areaIndex (2,4,6), true, (93413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [327, 355, 369, 383, 28, 361, 349], ⟨areaIndex (3,4,6), true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [328, 356, 370, 384, 28, 33, 346], ⟨areaIndex (3,6,7), true, (144979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [329, 357, 371, 385, 13, 353, 333], ⟨areaIndex (6,7,9), true, (49273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [39, 1, 368, 381, 369, 21, 334], ⟨areaIndex (1,6,9), true, (94989/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,6,9), true, (94989/1000000)⟩, ⟨areaIndex (6,7,9), true, (49273/500000)⟩, ⟨areaIndex (3,6,7), true, (144979/1000000)⟩, ⟨areaIndex (3,4,6), true, (117179/500000)⟩, ⟨areaIndex (2,4,6), true, (93413/500000)⟩, ⟨areaIndex (5,6,7), true, (101051/1000000)⟩, ⟨areaIndex (0,3,1), true, (340629/1000000)⟩, ⟨areaIndex (2,1,7), true, (10417/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [323, 19, 368, 378, 333, 9], ⟨areaIndex (2,4,6), false, (3141/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [323, 340, 39, 375, 33, 355, 354], ⟨areaIndex (3,4,7), true, (207737/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [324, 341, 40, 376, 380, 285, 28], ⟨areaIndex (4,6,7), true, (17603/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [324, 38, 18, 377, 17, 364, 30], ⟨areaIndex (2,4,7), true, (29777/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [324, 25, 372, 377, 395, 27, 366], ⟨areaIndex (2,3,6), true, (95297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [323, 348, 12, 1, 396, 333, 331], ⟨areaIndex (0,3,7), false, (43229/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [323, 347, 361, 2, 365, 32, 6], ⟨areaIndex (1,6,7), true, (30339/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [322, 42, 362, 23, 395, 36, 377], ⟨areaIndex (0,1,7), true, (154641/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,1,7), true, (154641/1000000)⟩, ⟨areaIndex (1,6,7), true, (30339/250000)⟩, ⟨areaIndex (0,3,7), false, (43229/62500)⟩, ⟨areaIndex (2,3,6), true, (95297/1000000)⟩, ⟨areaIndex (2,4,7), true, (29777/125000)⟩, ⟨areaIndex (4,6,7), true, (17603/125000)⟩, ⟨areaIndex (3,4,7), true, (207737/1000000)⟩, ⟨areaIndex (2,4,6), false, (3141/6250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [322, 351, 357, 6, 3, 12, 367], ⟨areaIndex (2,6,7), true, (103199/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [286, 2, 6, 352, 374, 32, 4], ⟨areaIndex (2,3,7), true, (97293/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [287, 3, 7, 353, 355, 348, 35], ⟨areaIndex (5,7,9), true, (15717/125000)⟩⟩, ⟨.polynomial 0, [398, 389, 15], ⟨areaIndex (0,2,4), true, (186413/500000)⟩⟩, ⟨.polynomial 25, [399, 381, 3], ⟨areaIndex (0,2,7), true, (289199/1000000)⟩⟩, ⟨.polynomial 26, [395, 391, 16], ⟨areaIndex (0,3,4), true, (210179/500000)⟩⟩, ⟨.polynomial 27, [396, 383, 16], ⟨areaIndex (0,3,7), true, (330979/1000000)⟩⟩, ⟨.polynomial 28, [35, 7, 358], ⟨areaIndex (0,4,1), true, (187479/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,4,1), true, (187479/500000)⟩, ⟨areaIndex (0,3,7), true, (330979/1000000)⟩, ⟨areaIndex (0,3,4), true, (210179/500000)⟩, ⟨areaIndex (0,2,7), true, (289199/1000000)⟩, ⟨areaIndex (0,2,4), true, (186413/500000)⟩, ⟨areaIndex (5,7,9), true, (15717/125000)⟩, ⟨areaIndex (2,3,7), true, (97293/1000000)⟩, ⟨areaIndex (2,6,7), true, (103199/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [390, 8, 355], ⟨areaIndex (0,5,1), true, (340641/1000000)⟩⟩, ⟨.polynomial 30, [13, 24, 360], ⟨areaIndex (2,4,1), true, (15559/31250)⟩⟩, ⟨.polynomial 40, [14, 373, 359], ⟨areaIndex (2,4,9), true, (53027/125000)⟩⟩, ⟨.polynomial 31, [362, 16, 12], ⟨areaIndex (4,1,6), true, (17759/50000)⟩⟩, ⟨.polynomial 33, [25, 9, 21], ⟨areaIndex (5,6,9), true, (325333/1000000)⟩⟩, ⟨.polynomial 1, [9, 380, 408, 3, 352], ⟨areaIndex (2,4,6), true, (186837/1000000)⟩⟩, ⟨.polynomial 2, [387, 381, 17, 4, 21], ⟨areaIndex (2,3,1), true, (5581/50000)⟩⟩, ⟨.polynomial 3, [29, 361, 393, 374, 345], ⟨areaIndex (3,1,9), true, (107803/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,1,9), true, (107803/1000000)⟩, ⟨areaIndex (2,3,1), true, (5581/50000)⟩, ⟨areaIndex (2,4,6), true, (186837/1000000)⟩, ⟨areaIndex (5,6,9), true, (325333/1000000)⟩, ⟨areaIndex (4,1,6), true, (17759/50000)⟩, ⟨areaIndex (2,4,9), true, (53027/125000)⟩, ⟨areaIndex (2,4,1), true, (15559/31250)⟩, ⟨areaIndex (0,5,1), true, (340641/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [383, 36, 381, 8, 32, 402, 357], ⟨areaIndex (1,6,8), true, (132249/1000000)⟩⟩, ⟨.polynomial 5, [386, 17, 373, 12, 7, 399, 341], ⟨areaIndex (0,4,7), true, (31831/250000)⟩⟩, ⟨.polynomial 9, [404, 34, 394, 8, 38, 385, 357], ⟨areaIndex (4,6,8), true, (59231/250000)⟩⟩, ⟨.polynomial 10, [396, 35, 37, 386, 395, 34, 358], ⟨areaIndex (6,7,8), true, (3661/25000)⟩⟩, ⟨.polynomial 11, [412, 387, 379, 415, 11, 23, 354], ⟨areaIndex (2,5,6), true, (42199/250000)⟩⟩, ⟨.polynomial 12, [42, 372, 403, 11, 16, 377, 353], ⟨areaIndex (2,5,7), true, (152747/1000000)⟩⟩, ⟨.polynomial 35, [43, 365, 13, 385, 418, 19, 346], ⟨areaIndex (0,7,9), true, (118851/1000000)⟩⟩, ⟨.polynomial 14, [418, 409, 9], ⟨areaIndex (0,2,4), true, (372837/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,2,4), true, (372837/1000000)⟩, ⟨areaIndex (0,7,9), true, (118851/1000000)⟩, ⟨areaIndex (2,5,7), true, (152747/1000000)⟩, ⟨areaIndex (2,5,6), true, (42199/250000)⟩, ⟨areaIndex (6,7,8), true, (3661/25000)⟩, ⟨areaIndex (4,6,8), true, (59231/250000)⟩, ⟨areaIndex (0,4,7), true, (31831/250000)⟩, ⟨areaIndex (1,6,8), true, (132249/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 15, [419, 407, 3], ⟨areaIndex (0,2,5), true, (88699/250000)⟩⟩, ⟨.polynomial 19, [411, 401, 6], ⟨areaIndex (0,4,8), true, (105731/250000)⟩⟩, ⟨.polynomial 37, [407, 402, 9], ⟨areaIndex (0,1,8), true, (318249/1000000)⟩⟩, ⟨.polynomial 20, [404, 403, 7], ⟨areaIndex (0,7,8), true, (8311/25000)⟩⟩, ⟨.polynomial 38, [2, 369], ⟨areaIndex (2,4,8), true, (137667/1000000)⟩⟩, ⟨.polynomial 22, [2, 368], ⟨areaIndex (2,1,8), true, (91709/500000)⟩⟩, ⟨.polynomial 23, [25, 369], ⟨areaIndex (2,1,7), true, (41669/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [370, 398, 412, 426, 7, 21], ⟨areaIndex (2,4,6), true, (186839/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,4,6), true, (186839/1000000)⟩, ⟨areaIndex (2,1,7), true, (41669/250000)⟩, ⟨areaIndex (2,1,8), true, (91709/500000)⟩, ⟨areaIndex (2,4,8), true, (137667/1000000)⟩, ⟨areaIndex (0,7,8), true, (8311/25000)⟩, ⟨areaIndex (0,1,8), true, (318249/1000000)⟩, ⟨areaIndex (0,4,8), true, (105731/250000)⟩, ⟨areaIndex (0,2,5), true, (88699/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [371, 399, 413, 427, 26, 405, 393], ⟨areaIndex (3,4,6), true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [372, 400, 414, 428, 26, 31, 390], ⟨areaIndex (3,6,7), true, (72493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [373, 401, 415, 429, 11, 397, 377], ⟨areaIndex (6,7,9), true, (98547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [37, 1, 412, 425, 413, 19, 378], ⟨areaIndex (1,6,9), true, (9499/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [367, 17, 412, 422, 377, 7], ⟨areaIndex (2,4,6), false, (502557/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [367, 384, 37, 419, 423, 328, 25], ⟨areaIndex (4,6,7), true, (35207/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [367, 35, 15, 420, 14, 407, 27], ⟨areaIndex (2,4,7), true, (238227/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [367, 22, 415, 420, 438, 24, 409], ⟨areaIndex (2,3,6), true, (95299/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,3,6), true, (95299/1000000)⟩, ⟨areaIndex (2,4,7), true, (238227/1000000)⟩, ⟨areaIndex (4,6,7), true, (35207/250000)⟩, ⟨areaIndex (2,4,6), false, (502557/1000000)⟩, ⟨areaIndex (1,6,9), true, (9499/100000)⟩, ⟨areaIndex (6,7,9), true, (98547/1000000)⟩, ⟨areaIndex (3,6,7), true, (72493/500000)⟩, ⟨areaIndex (3,4,6), true, (234359/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [365, 389, 403, 1, 407, 28, 4], ⟨areaIndex (1,6,7), true, (121359/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [364, 38, 404, 19, 437, 32, 419], ⟨areaIndex (0,1,7), true, (38661/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [364, 393, 399, 48, 2, 10, 409], ⟨areaIndex (2,6,7), true, (129/1250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [328, 2, 5, 394, 416, 28, 3], ⟨areaIndex (2,3,7), true, (97297/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [329, 3, 6, 395, 397, 390, 31], ⟨areaIndex (5,7,9), true, (62869/500000)⟩⟩, ⟨.polynomial 0, [440, 431, 13], ⟨areaIndex (0,2,4), true, (372839/1000000)⟩⟩, ⟨.polynomial 25, [441, 423, 3], ⟨areaIndex (0,2,7), true, (723/2500)⟩⟩, ⟨.polynomial 26, [437, 433, 14], ⟨areaIndex (0,3,4), true, (420359/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,4), true, (420359/1000000)⟩, ⟨areaIndex (0,2,7), true, (723/2500)⟩, ⟨areaIndex (0,2,4), true, (372839/1000000)⟩, ⟨areaIndex (5,7,9), true, (62869/500000)⟩, ⟨areaIndex (2,3,7), true, (97297/1000000)⟩, ⟨areaIndex (2,6,7), true, (129/1250)⟩, ⟨areaIndex (0,1,7), true, (38661/250000)⟩, ⟨areaIndex (1,6,7), true, (121359/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 27, [438, 425, 14], ⟨areaIndex (0,3,7), true, (165493/500000)⟩⟩, ⟨.polynomial 28, [31, 7, 400], ⟨areaIndex (0,4,1), true, (46871/125000)⟩⟩, ⟨.polynomial 29, [432, 8, 397], ⟨areaIndex (0,5,1), true, (85161/250000)⟩⟩, ⟨.polynomial 30, [12, 20, 402], ⟨areaIndex (2,4,1), true, (497903/1000000)⟩⟩, ⟨.polynomial 40, [13, 415, 401], ⟨areaIndex (2,4,9), true, (424227/1000000)⟩⟩, ⟨.polynomial 31, [404, 15, 12], ⟨areaIndex (4,1,6), true, (355187/1000000)⟩⟩, ⟨.polynomial 1, [8, 421, 449, 2, 393], ⟨areaIndex (2,4,6), true, (186843/1000000)⟩⟩, ⟨.polynomial 2, [428, 422, 15, 3, 18], ⟨areaIndex (2,3,1), true, (55813/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,1), true, (55813/500000)⟩, ⟨areaIndex (2,4,6), true, (186843/1000000)⟩, ⟨areaIndex (4,1,6), true, (355187/1000000)⟩, ⟨areaIndex (2,4,9), true, (424227/1000000)⟩, ⟨areaIndex (2,4,1), true, (497903/1000000)⟩, ⟨areaIndex (0,5,1), true, (85161/250000)⟩, ⟨areaIndex (0,4,1), true, (46871/125000)⟩, ⟨areaIndex (0,3,7), true, (165493/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 34, [423, 30, 421, 6, 26, 442, 397], ⟨areaIndex (1,6,8), true, (132263/1000000)⟩⟩, ⟨.polynomial 5, [426, 15, 413, 10, 5, 439, 381], ⟨areaIndex (0,4,7), true, (127327/1000000)⟩⟩, ⟨.polynomial 9, [444, 28, 434, 6, 32, 425, 397], ⟨areaIndex (4,6,8), true, (59237/250000)⟩⟩, ⟨.polynomial 10, [436, 29, 31, 426, 435, 28, 398], ⟨areaIndex (6,7,8), true, (146457/1000000)⟩⟩, ⟨.polynomial 11, [452, 427, 419, 455, 9, 20, 394], ⟨areaIndex (2,5,6), true, (168797/1000000)⟩⟩, ⟨.polynomial 12, [36, 412, 443, 9, 14, 417, 393], ⟨areaIndex (2,5,7), true, (611/4000)⟩⟩, ⟨.polynomial 35, [37, 405, 11, 425, 458, 17, 386], ⟨areaIndex (0,7,9), true, (29713/250000)⟩⟩, ⟨.polynomial 14, [458, 449, 8], ⟨areaIndex (0,2,4), true, (372843/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,2,4), true, (372843/1000000)⟩, ⟨areaIndex (0,7,9), true, (29713/250000)⟩, ⟨areaIndex (2,5,7), true, (611/4000)⟩, ⟨areaIndex (2,5,6), true, (168797/1000000)⟩, ⟨areaIndex (6,7,8), true, (146457/1000000)⟩, ⟨areaIndex (4,6,8), true, (59237/250000)⟩, ⟨areaIndex (0,4,7), true, (127327/1000000)⟩, ⟨areaIndex (1,6,8), true, (132263/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 15, [459, 447, 3], ⟨areaIndex (0,2,5), true, (354797/1000000)⟩⟩, ⟨.polynomial 19, [451, 441, 6], ⟨areaIndex (0,4,8), true, (105737/250000)⟩⟩, ⟨.polynomial 37, [447, 442, 9], ⟨areaIndex (0,1,8), true, (318263/1000000)⟩⟩, ⟨.polynomial 20, [444, 443, 7], ⟨areaIndex (0,7,8), true, (332457/1000000)⟩⟩, ⟨.polynomial 38, [2, 409], ⟨areaIndex (2,4,8), true, (5507/40000)⟩⟩, ⟨.polynomial 22, [2, 408], ⟨areaIndex (2,1,8), true, (183427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [411, 15, 456, 465, 452, 8, 425], ⟨areaIndex (5,6,7), true, (101053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [410, 438, 452, 466, 7, 19], ⟨areaIndex (2,4,6), true, (46711/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,4,6), true, (46711/250000)⟩, ⟨areaIndex (5,6,7), true, (101053/1000000)⟩, ⟨areaIndex (2,1,8), true, (183427/1000000)⟩, ⟨areaIndex (2,4,8), true, (5507/40000)⟩, ⟨areaIndex (0,7,8), true, (332457/1000000)⟩, ⟨areaIndex (0,1,8), true, (318263/1000000)⟩, ⟨areaIndex (0,4,8), true, (105737/250000)⟩, ⟨areaIndex (0,2,5), true, (354797/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [411, 439, 453, 467, 23, 28, 429], ⟨areaIndex (3,6,7), true, (36247/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [404, 14, 449, 459, 414, 4], ⟨areaIndex (2,4,6), false, (125639/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [404, 421, 32, 456, 460, 365, 20], ⟨areaIndex (4,6,7), true, (14083/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [404, 30, 12, 457, 11, 444, 22], ⟨areaIndex (2,4,7), true, (23823/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [404, 19, 452, 457, 475, 20, 446], ⟨areaIndex (2,3,6), true, (953/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [402, 426, 440, 1, 444, 23, 41], ⟨areaIndex (1,6,7), true, (1517/12500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [401, 33, 441, 16, 474, 27, 456], ⟨areaIndex (0,1,7), true, (30929/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [401, 430, 436, 85, 2, 7, 446], ⟨areaIndex (2,6,7), true, (103201/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,6,7), true, (103201/1000000)⟩, ⟨areaIndex (0,1,7), true, (30929/200000)⟩, ⟨areaIndex (1,6,7), true, (1517/12500)⟩, ⟨areaIndex (2,3,6), true, (953/10000)⟩, ⟨areaIndex (2,4,7), true, (23823/100000)⟩, ⟨areaIndex (4,6,7), true, (14083/100000)⟩, ⟨areaIndex (2,4,6), false, (125639/250000)⟩, ⟨areaIndex (3,6,7), true, (36247/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 41, [14, 407], ⟨areaIndex (4,8,9), true, (27137/200000)⟩⟩, ⟨.polynomial 25, [476, 458, 1], ⟨areaIndex (0,2,7), true, (289201/1000000)⟩⟩, ⟨.polynomial 27, [472, 459, 9], ⟨areaIndex (0,3,7), true, (82747/250000)⟩⟩, ⟨.polynomial 28, [25, 4, 434], ⟨areaIndex (0,4,1), true, (93743/250000)⟩⟩, ⟨.polynomial 29, [466, 5, 431], ⟨areaIndex (0,5,1), true, (68129/200000)⟩⟩, ⟨.polynomial 30, [9, 54, 436], ⟨areaIndex (2,4,1), true, (248953/500000)⟩⟩, ⟨.polynomial 31, [437, 11, 8], ⟨areaIndex (4,1,6), true, (35519/100000)⟩⟩, ⟨.polynomial 33, [16, 42, 52], ⟨areaIndex (5,6,9), true, (162669/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,6,9), true, (162669/500000)⟩, ⟨areaIndex (4,1,6), true, (35519/100000)⟩, ⟨areaIndex (2,4,1), true, (248953/500000)⟩, ⟨areaIndex (0,5,1), true, (68129/200000)⟩, ⟨areaIndex (0,4,1), true, (93743/250000)⟩, ⟨areaIndex (0,3,7), true, (82747/250000)⟩, ⟨areaIndex (0,2,7), true, (289201/1000000)⟩, ⟨areaIndex (4,8,9), true, (27137/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 2, [461, 455, 11, 2, 14], ⟨areaIndex (2,3,1), true, (27907/250000)⟩⟩, ⟨.polynomial 42, [0, 475, 456, 41, 12, 5, 430], ⟨areaIndex (3,1,6), true, (30873/250000)⟩⟩, ⟨.polynomial 9, [476, 20, 466, 4, 24, 457, 429], ⟨areaIndex (4,6,8), true, (47391/200000)⟩⟩, ⟨.polynomial 10, [468, 21, 23, 458, 467, 60, 430], ⟨areaIndex (6,7,8), true, (146463/1000000)⟩⟩, ⟨.polynomial 35, [27, 435, 7, 455, 488, 47, 416], ⟨areaIndex (0,7,9), true, (118853/1000000)⟩⟩, ⟨.polynomial 19, [479, 469, 2], ⟨areaIndex (0,4,8), true, (84591/200000)⟩⟩, ⟨.polynomial 36, [476, 1, 49], ⟨areaIndex (0,5,9), true, (337591/1000000)⟩⟩, ⟨.polynomial 20, [472, 471, 3], ⟨areaIndex (0,7,8), true, (332463/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,7,8), true, (332463/1000000)⟩, ⟨areaIndex (0,5,9), true, (337591/1000000)⟩, ⟨areaIndex (0,4,8), true, (84591/200000)⟩, ⟨areaIndex (0,7,9), true, (118853/1000000)⟩, ⟨areaIndex (6,7,8), true, (146463/1000000)⟩, ⟨areaIndex (4,6,8), true, (47391/200000)⟩, ⟨areaIndex (3,1,6), true, (30873/250000)⟩, ⟨areaIndex (2,3,1), true, (27907/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [2, 437], ⟨areaIndex (2,4,8), true, (137677/1000000)⟩⟩, ⟨.polynomial 39, [12], ⟨areaIndex (0,3,1), true, (68129/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [427, 53, 5, 480, 4, 452, 17], ⟨areaIndex (4,7,8), true, (40469/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [384, 21, 24, 450, 452, 445, 11], ⟨areaIndex (5,7,9), true, (125739/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, true⟩, [389, 65, 0, 29, 386, 421], ⟨areaIndex (3,5,7), false, (304077/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,5,7), false, (304077/500000)⟩, ⟨areaIndex (5,7,9), true, (125739/1000000)⟩, ⟨areaIndex (4,7,8), true, (40469/250000)⟩, ⟨areaIndex (0,3,1), true, (68129/200000)⟩, ⟨areaIndex (2,4,8), true, (137677/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-68129/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-84591/200000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-337591/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-137677/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-953/10000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-47391/200000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-162669/500000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-30873/250000),[])]
def factor13 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-289201/1000000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-40469/250000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-125739/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-30929/200000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-611/4000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-146463/1000000),[])]
def factor19 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-35519/100000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-82747/250000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-332463/1000000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]
def factor37 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation39
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (210681/160000)
end CoordinateRelation39
def factor39 : Polynomial := [((-2834409/4000000),[2]), ((2834409/4000000),[1]), ((210681/160000),[2, 9]), ((-210681/160000),[1, 9])]
def factor40 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-98547/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (68129/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((68129/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (84591/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((84591/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (337591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((337591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨areaIndex (2,4,8), true, (137677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((137677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (953/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((953/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (47391/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((47391/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (162669/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((162669/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (30873/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((30873/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (289201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((289201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (40469/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((40469/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (125739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((125739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (30929/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((30929/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (611/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((611/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,8), true, (146463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((146463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (35519/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((35519/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (82747/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((82747/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (332463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((332463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (5377/10000) (3049/10000) (210681/160000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (5377/10000) (289201/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (289201/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (304077/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((304077/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (98547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((98547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((53143/250000),(14861/40000)), ((209461/500000),(141373/250000)), ((669241/1000000),(42807/50000)), ((640189/1000000),(42807/50000)), ((125639/200000),(42807/50000)), ((87197/125000),(870203/1000000)), ((34949/250000),(33159/125000)), ((299289/1000000),(419917/1000000)), ((277149/1000000),(498157/1000000)), ((71259/125000),(154897/200000)), ((13169/15625),1), ((53143/250000),(436077/1000000)), ((17677/125000),(401149/1000000)), ((854997/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((45239/100000),(220/251)), ((27323/50000),(220/251)), ((254333/500000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(22677/50000)), ((31/251),(245667/500000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,1,true,(370523/1000000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨1,2,true,(45239/100000)⟩, ⟨2,3,true,(27323/50000)⟩, ⟨2,11,false,(22677/50000)⟩, ⟨3,4,true,(254333/500000)⟩, ⟨3,12,false,(245667/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((71947/125000),(865741/1000000)), ((27323/50000),(220/251)), ((254333/500000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((770683/1000000),1), ((45951/250000),(22677/50000)), ((31/251),(245667/500000)), ((38477/50000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(158043/250000)⟩, ⟨4,2,true,(71947/125000)⟩, ⟨4,11,true,(45951/250000)⟩, ⟨5,10,true,(659603/1000000)⟩, ⟨6,2,false,(865741/1000000)⟩, ⟨6,10,true,(770683/1000000)⟩, ⟨7,13,true,(670881/1000000)⟩, ⟨8,13,true,(38477/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((71947/125000),(865741/1000000)), ((27323/50000),(220/251)), ((254333/500000),(220/251)), ((76029/125000),(220/251)), ((31/251),(534769/1000000)), ((4811/25000),(283969/500000)), ((31/251),(766309/1000000)), ((122769/500000),(416507/500000)), ((770683/1000000),1), ((45951/250000),(22677/50000)), ((31/251),(473629/1000000)), ((38477/50000),1)]
def cutGroup2 : List Cut := [⟨9,7,true,(4811/25000)⟩, ⟨10,6,false,(657921/1000000)⟩, ⟨11,7,false,(283969/500000)⟩, ⟨11,12,false,(473629/1000000)⟩, ⟨12,6,false,(534769/1000000)⟩, ⟨13,9,true,(122769/500000)⟩, ⟨14,8,false,(766309/1000000)⟩, ⟨15,9,false,(416507/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((71947/125000),(865741/1000000)), ((27323/50000),(220/251)), ((254333/500000),(220/251)), ((76029/125000),(220/251)), ((31/251),(322411/1000000)), ((223953/1000000),(131711/250000)), ((1643/8000),(84187/125000)), ((322393/1000000),(156699/200000)), ((770683/1000000),1), ((45951/250000),(22677/50000)), ((31/251),(473629/1000000)), ((38477/50000),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(1643/8000)⟩, ⟨17,8,false,(84187/125000)⟩, ⟨18,9,true,(322393/1000000)⟩, ⟨19,9,false,(156699/200000)⟩, ⟨20,7,false,(111597/200000)⟩, ⟨21,7,true,(223953/1000000)⟩, ⟨22,6,false,(322411/1000000)⟩, ⟨22,7,false,(131711/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((46949/250000),(48971/125000)), ((370523/1000000),(31657/55000)), ((71947/125000),(865741/1000000)), ((27323/50000),(220/251)), ((254333/500000),(865741/1000000)), ((76029/125000),(220/251)), ((31/251),(322411/1000000)), ((223953/1000000),(104261/200000)), ((236159/1000000),(110777/200000)), ((7347/15625),(156699/200000)), ((770683/1000000),1), ((45951/250000),(22677/50000)), ((31/251),(473629/1000000)), ((38477/50000),1)]
def cutGroup4 : List Cut := [⟨23,7,false,(104261/200000)⟩, ⟨24,9,true,(409743/1000000)⟩, ⟨25,8,false,(110777/200000)⟩, ⟨25,9,true,(86997/200000)⟩, ⟨26,8,true,(236159/1000000)⟩, ⟨27,9,true,(7347/15625)⟩, ⟨28,4,false,(865741/1000000)⟩, ⟨29,0,true,(46949/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((46949/250000),(48971/125000)), ((370523/1000000),(31657/55000)), ((151977/250000),(864963/1000000)), ((27323/50000),(864963/1000000)), ((254333/500000),(864963/1000000)), ((76029/125000),(218643/250000)), ((31/251),(322411/1000000)), ((223953/1000000),(104261/200000)), ((236159/1000000),(110777/200000)), ((7347/15625),(156699/200000)), ((770683/1000000),1), ((46949/250000),(22677/50000)), ((27083/200000),(473629/1000000)), ((38477/50000),1)]
def cutGroup5 : List Cut := [⟨29,2,true,(151977/250000)⟩, ⟨30,11,true,(46949/250000)⟩, ⟨31,2,false,(864963/1000000)⟩, ⟨32,4,false,(864963/1000000)⟩, ⟨33,3,false,(218643/250000)⟩, ⟨34,5,false,(218643/250000)⟩, ⟨35,12,true,(27083/200000)⟩, ⟨36,3,false,(864963/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((188091/1000000),(192517/500000)), ((20321/50000),(142481/250000)), ((151977/250000),(864963/1000000)), ((295483/500000),(864963/1000000)), ((17929/31250),(864963/1000000)), ((76029/125000),(218643/250000)), ((31/251),(322411/1000000)), ((223953/1000000),(104261/200000)), ((236159/1000000),(110777/200000)), ((269071/500000),(156699/200000)), ((770683/1000000),1), ((46949/250000),(22677/50000)), ((27083/200000),(473629/1000000)), ((38477/50000),1)]
def cutGroup6 : List Cut := [⟨36,4,true,(27323/50000)⟩, ⟨37,1,false,(142481/250000)⟩, ⟨37,3,true,(295483/500000)⟩, ⟨38,4,true,(17929/31250)⟩, ⟨39,9,true,(269071/500000)⟩, ⟨40,0,true,(188091/1000000)⟩, ⟨0,0,false,(192517/500000)⟩, ⟨0,1,true,(20321/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((188091/1000000),(192517/500000)), ((20321/50000),(142481/250000)), ((616823/1000000),(214887/250000)), ((610751/1000000),(864963/1000000)), ((17929/31250),(864963/1000000)), ((677629/1000000),(218643/250000)), ((31/251),(322411/1000000)), ((223953/1000000),(104261/200000)), ((236159/1000000),(110777/200000)), ((269071/500000),(156699/200000)), ((770683/1000000),1), ((3169/15625),(55251/125000)), ((135473/1000000),(112291/250000)), ((38477/50000),1)]
def cutGroup7 : List Cut := [⟨0,5,true,(677629/1000000)⟩, ⟨2,3,true,(610751/1000000)⟩, ⟨2,11,false,(55251/125000)⟩, ⟨3,12,false,(112291/250000)⟩, ⟨41,12,true,(135473/1000000)⟩, ⟨4,2,true,(616823/1000000)⟩, ⟨4,11,true,(3169/15625)⟩, ⟨6,2,false,(214887/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((188091/1000000),(192517/500000)), ((20321/50000),(142481/250000)), ((616823/1000000),(214887/250000)), ((610751/1000000),(864963/1000000)), ((17929/31250),(864963/1000000)), ((677629/1000000),(436257/500000)), ((3397/25000),(322411/1000000)), ((48973/200000),(104261/200000)), ((66523/250000),(110777/200000)), ((269071/500000),(155501/200000)), ((814189/1000000),1), ((3169/15625),(55251/125000)), ((135473/1000000),(434129/1000000)), ((417819/500000),1)]
def cutGroup8 : List Cut := [⟨6,10,true,(814189/1000000)⟩, ⟨8,5,false,(436257/500000)⟩, ⟨8,13,true,(417819/500000)⟩, ⟨42,7,true,(48973/200000)⟩, ⟨11,12,false,(434129/1000000)⟩, ⟨43,6,true,(3397/25000)⟩, ⟨44,8,true,(66523/250000)⟩, ⟨19,9,false,(155501/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((5131/25000),(192517/500000)), ((20321/50000),(142481/250000)), ((616823/1000000),(214887/250000)), ((610751/1000000),(864963/1000000)), ((17929/31250),(214887/250000)), ((677629/1000000),(436257/500000)), ((3397/25000),(139211/500000)), ((283091/1000000),(446769/1000000)), ((66523/250000),(102677/200000)), ((27269/50000),(155501/200000)), ((814189/1000000),1), ((3169/15625),(55251/125000)), ((135473/1000000),(216013/500000)), ((417819/500000),1)]
def cutGroup9 : List Cut := [⟨20,7,false,(446769/1000000)⟩, ⟨21,7,true,(283091/1000000)⟩, ⟨22,6,false,(139211/500000)⟩, ⟨25,8,false,(102677/200000)⟩, ⟨25,9,true,(27269/50000)⟩, ⟨26,12,false,(216013/500000)⟩, ⟨28,4,false,(214887/250000)⟩, ⟨29,0,true,(5131/25000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((5131/25000),(192517/500000)), ((20321/50000),(142481/250000)), ((647957/1000000),(107379/125000)), ((610751/1000000),(107379/125000)), ((610751/1000000),(107379/125000)), ((677629/1000000),(871469/1000000)), ((3397/25000),(139211/500000)), ((283091/1000000),(446769/1000000)), ((66523/250000),(102677/200000)), ((27269/50000),(155501/200000)), ((814189/1000000),1), ((5131/25000),(55251/125000)), ((139591/1000000),(216013/500000)), ((417819/500000),1)]
def cutGroup10 : List Cut := [⟨29,2,true,(647957/1000000)⟩, ⟨30,11,true,(5131/25000)⟩, ⟨31,2,false,(107379/125000)⟩, ⟨32,4,false,(107379/125000)⟩, ⟨34,5,false,(871469/1000000)⟩, ⟨35,12,true,(139591/1000000)⟩, ⟨36,3,false,(107379/125000)⟩, ⟨36,4,true,(610751/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((102737/500000),(379367/1000000)), ((209461/500000),(113391/200000)), ((647957/1000000),(107379/125000)), ((125639/200000),(107379/125000)), ((610751/1000000),(107379/125000)), ((87197/125000),(871469/1000000)), ((3397/25000),(139211/500000)), ((283091/1000000),(446769/1000000)), ((66523/250000),(102677/200000)), ((27269/50000),(155501/200000)), ((814189/1000000),1), ((5131/25000),(436077/1000000)), ((139591/1000000),(216013/500000)), ((417819/500000),1)]
def cutGroup11 : List Cut := [⟨37,1,false,(113391/200000)⟩, ⟨37,3,true,(125341/200000)⟩, ⟨40,0,true,(102737/500000)⟩, ⟨0,0,false,(379367/1000000)⟩, ⟨0,1,true,(209461/500000)⟩, ⟨0,5,true,(87197/125000)⟩, ⟨2,3,true,(125639/200000)⟩, ⟨2,11,false,(436077/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((102737/500000),(379367/1000000)), ((209461/500000),(113391/200000)), ((647957/1000000),(42821/50000)), ((125639/200000),(107379/125000)), ((610751/1000000),(107379/125000)), ((87197/125000),(34829/40000)), ((34949/250000),(139211/500000)), ((283091/1000000),(446769/1000000)), ((66523/250000),(102677/200000)), ((27269/50000),(155501/200000)), ((13169/15625),1), ((21131/100000),(436077/1000000)), ((3491/25000),(202613/500000)), ((854997/1000000),1)]
def cutGroup12 : List Cut := [⟨41,12,true,(3491/25000)⟩, ⟨4,11,true,(21131/100000)⟩, ⟨6,2,false,(42821/50000)⟩, ⟨6,10,true,(13169/15625)⟩, ⟨8,5,false,(34829/40000)⟩, ⟨8,13,true,(854997/1000000)⟩, ⟨11,12,false,(202613/500000)⟩, ⟨43,6,true,(34949/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((102737/500000),(14861/40000)), ((209461/500000),(113391/200000)), ((647957/1000000),(42821/50000)), ((125639/200000),(107379/125000)), ((610751/1000000),(107379/125000)), ((87197/125000),(34829/40000)), ((34949/250000),(33159/125000)), ((299289/1000000),(419917/1000000)), ((277149/1000000),(498157/1000000)), ((71259/125000),(154897/200000)), ((13169/15625),1), ((21131/100000),(436077/1000000)), ((3491/25000),(202613/500000)), ((854997/1000000),1)]
def cutGroup13 : List Cut := [⟨44,8,true,(277149/1000000)⟩, ⟨19,9,false,(154897/200000)⟩, ⟨20,7,false,(419917/1000000)⟩, ⟨21,0,false,(14861/40000)⟩, ⟨21,7,true,(299289/1000000)⟩, ⟨22,6,false,(33159/125000)⟩, ⟨25,8,false,(498157/1000000)⟩, ⟨25,9,true,(71259/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((53143/250000),(14861/40000)), ((209461/500000),(113391/200000)), ((669241/1000000),(42807/50000)), ((125639/200000),(107379/125000)), ((610751/1000000),(42807/50000)), ((87197/125000),(870203/1000000)), ((34949/250000),(33159/125000)), ((299289/1000000),(419917/1000000)), ((277149/1000000),(498157/1000000)), ((71259/125000),(154897/200000)), ((13169/15625),1), ((53143/250000),(436077/1000000)), ((3491/25000),(401149/1000000)), ((854997/1000000),1)]
def cutGroup14 : List Cut := [⟨26,12,false,(401149/1000000)⟩, ⟨28,4,false,(42821/50000)⟩, ⟨29,0,true,(53143/250000)⟩, ⟨29,2,true,(669241/1000000)⟩, ⟨30,11,true,(53143/250000)⟩, ⟨31,2,false,(42807/50000)⟩, ⟨32,4,false,(42807/50000)⟩, ⟨34,5,false,(870203/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨35,12,true,(17677/125000)⟩, ⟨36,3,false,(42807/50000)⟩, ⟨36,4,true,(125639/200000)⟩, ⟨37,1,false,(141373/250000)⟩, ⟨37,3,true,(640189/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hACP hAEP hAPR hBHP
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
  exact coordinate_bounds p hs hstate52

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-58960893763/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((8573470911/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((16859265903/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-16897694711/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-17017205837/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-65855011179/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-14290842359/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-36704597119/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) false) := by
    apply Bracket.fact_intro (2,6,9) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 true
            [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((-57971883/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-43102045737/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-193366543409/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-15468699071/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-32804479467/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-260249366601/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((187612643/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1619338909/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-121731673889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-3292420833/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-563992303/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,5,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb21 := (Bracket.fact (2,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 0) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (1,0,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (0,8,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 8 1 0 true
            [(-1,[0, 10]), (1,[5, 10])] ((657631/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 8) (W 1) (W 0) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,8,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (1,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (5,1,6), false, (32700863859/62500000000)⟩, ⟨areaIndex (4,8,9), false, (4493513109/7812500000)⟩, ⟨areaIndex (4,6,9), false, (150550536761/250000000000)⟩, ⟨areaIndex (4,1,8), false, (1261286091/1953125000)⟩, ⟨areaIndex (4,1,6), false, (142237012213/250000000000)⟩, ⟨areaIndex (2,5,1), false, (102301845193/125000000000)⟩, ⟨areaIndex (2,4,9), false, (20466549671/25000000000)⟩, ⟨areaIndex (2,4,8), false, (11686350197/31250000000)⟩, ⟨areaIndex (2,4,1), false, (432155849957/500000000000)⟩, ⟨areaIndex (2,3,6), false, (91797635453/500000000000)⟩, ⟨areaIndex (2,3,4), false, (9357995463/25000000000)⟩, ⟨areaIndex (0,7,8), false, (561913/1000000)⟩, ⟨areaIndex (0,6,9), false, (24577428643/125000000000)⟩, ⟨areaIndex (0,1,8), false, (657631/1000000)⟩, ⟨areaIndex (0,1,7), false, (327603486067/1000000000000)⟩, ⟨areaIndex (0,1,6), false, (21806386329/125000000000)⟩, ⟨areaIndex (0,5,8), false, (196857/250000)⟩, ⟨areaIndex (0,5,1), false, (28151210217/50000000000)⟩, ⟨areaIndex (0,4,8), false, (40223/62500)⟩, ⟨areaIndex (0,4,1), false, (657631/1000000)⟩, ⟨areaIndex (0,3,8), false, (2667440933/6250000000)⟩, ⟨areaIndex (0,3,7), false, (73371303203/125000000000)⟩, ⟨areaIndex (0,3,1), false, (28151210217/50000000000)⟩, ⟨areaIndex (0,3,4), false, (7864232861/10000000000)⟩, ⟨areaIndex (0,2,8), false, (12750894987/31250000000)⟩, ⟨areaIndex (0,2,7), false, (26478221/62500000)⟩, ⟨areaIndex (0,2,6), false, (43410334581/250000000000)⟩, ⟨areaIndex (0,2,1), false, (92971267363/250000000000)⟩, ⟨areaIndex (0,2,5), false, (3367374991/5000000000)⟩, ⟨areaIndex (0,2,4), false, (32278545279/50000000000)⟩, ⟨areaIndex (0,2,3), false, (3248748349/20000000000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (1619338909/5000000000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (8422650543/50000000000)⟩, ⟨areaIndex (4,5,1), true, (27726261257/200000000000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (316761323831/500000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (89402260123/250000000000)⟩, ⟨areaIndex (3,4,1), true, (32422234691/50000000000)⟩, ⟨areaIndex (3,4,5), true, (7193/50000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (36704597119/250000000000)⟩, ⟨areaIndex (2,1,8), true, (19603895753/62500000000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (70613227781/125000000000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,7), true, (65855011179/250000000000)⟩, ⟨areaIndex (2,4,6), true, (17017205837/62500000000)⟩, ⟨areaIndex (2,4,1), true, (166281027649/250000000000)⟩, ⟨areaIndex (2,4,5), true, (1160453883/6250000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (326051/1000000)⟩, ⟨areaIndex (0,4,5), true, (2135767139/10000000000)⟩, ⟨areaIndex (0,3,8), true, (8852059649/50000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (13079827697/20000000000)⟩, ⟨areaIndex (0,2,8), true, (699840167/3906250000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,5), true, (115851895039/250000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (32700863859/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((32700863859/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (4493513109/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((4493513109/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (150550536761/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((150550536761/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (1261286091/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((1261286091/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (142237012213/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((142237012213/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (102301845193/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((102301845193/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (20466549671/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((20466549671/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (11686350197/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((11686350197/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (432155849957/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((432155849957/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (91797635453/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((91797635453/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (9357995463/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((9357995463/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (561913/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((561913/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (24577428643/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((24577428643/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (657631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((657631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (327603486067/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((327603486067/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (21806386329/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((21806386329/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (196857/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((196857/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (28151210217/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((28151210217/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (40223/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((40223/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (657631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((657631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (2667440933/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((2667440933/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (73371303203/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((73371303203/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (28151210217/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((28151210217/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (7864232861/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((7864232861/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (12750894987/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((12750894987/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (26478221/62500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((26478221/62500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (43410334581/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((43410334581/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (92971267363/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((92971267363/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (3367374991/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((3367374991/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (32278545279/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((32278545279/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (3248748349/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((3248748349/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (1619338909/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1619338909/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (8422650543/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-8422650543/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (27726261257/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-27726261257/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (316761323831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-316761323831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (89402260123/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-89402260123/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (32422234691/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-32422234691/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (7193/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-7193/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (36704597119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-36704597119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (19603895753/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-19603895753/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (70613227781/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-70613227781/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (65855011179/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-65855011179/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,6) true (17017205837/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-17017205837/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (166281027649/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-166281027649/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (1160453883/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-1160453883/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (326051/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-326051/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (2135767139/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2135767139/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (8852059649/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-8852059649/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (13079827697/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-13079827697/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (699840167/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-699840167/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (115851895039/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-115851895039/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,1,9,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (8,4,5,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (6,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 5 6 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,0,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 1 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 4 6 0 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 1 7 0 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 70, 56], ⟨areaIndex (0,2,4), true, (18331/40000)⟩⟩, ⟨.polynomial 0, [30, 79, 71], ⟨areaIndex (2,4,6), false, (459571/1000000)⟩⟩, ⟨.polynomial 1, [76, 72, 48], ⟨areaIndex (0,3,4), true, (543609/1000000)⟩⟩, ⟨.polynomial 2, [21, 73, 65], ⟨areaIndex (4,6,8), false, (14299/31250)⟩⟩, ⟨.polynomial 3, [72, 66, 39], ⟨areaIndex (0,5,8), true, (509867/1000000)⟩⟩, ⟨.polynomial 4, [4, 72, 82, 77, 33], ⟨areaIndex (0,4,7), true, (151761/1000000)⟩⟩, ⟨.polynomial 5, [5, 68, 82, 76, 32], ⟨areaIndex (0,4,8), true, (341401/1000000)⟩⟩, ⟨.polynomial 6, [4, 69, 80, 77, 25], ⟨areaIndex (0,3,6), true, (52069/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,6), true, (52069/500000)⟩, ⟨areaIndex (0,4,8), true, (341401/1000000)⟩, ⟨areaIndex (0,4,7), true, (151761/1000000)⟩, ⟨areaIndex (0,5,8), true, (509867/1000000)⟩, ⟨areaIndex (4,6,8), false, (14299/31250)⟩, ⟨areaIndex (0,3,4), true, (543609/1000000)⟩, ⟨areaIndex (2,4,6), false, (459571/1000000)⟩, ⟨areaIndex (0,2,4), true, (18331/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [80, 70, 78, 3, 26], ⟨areaIndex (0,5,6), true, (52271/500000)⟩⟩, ⟨.polynomial 8, [90, 63, 8, 68, 33], ⟨areaIndex (2,3,4), true, (125649/1000000)⟩⟩, ⟨.polynomial 9, [9, 62, 88, 67, 37], ⟨areaIndex (2,4,6), true, (35117/125000)⟩⟩, ⟨.polynomial 10, [1, 63, 71, 68, 9], ⟨areaIndex (2,3,1), true, (80011/500000)⟩⟩, ⟨.polynomial 11, [93, 57, 9, 71, 32], ⟨areaIndex (2,3,4), true, (867/6250)⟩⟩, ⟨.polynomial 12, [94, 56, 88, 72, 33], ⟨areaIndex (2,3,5), true, (162773/1000000)⟩⟩, ⟨.polynomial 13, [2, 59, 73, 61, 24], ⟨areaIndex (3,1,8), true, (6277/31250)⟩⟩, ⟨.polynomial 14, [94, 51, 79, 68, 32], ⟨areaIndex (2,1,9), true, (27879/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,9), true, (27879/200000)⟩, ⟨areaIndex (3,1,8), true, (6277/31250)⟩, ⟨areaIndex (2,3,5), true, (162773/1000000)⟩, ⟨areaIndex (2,3,4), true, (867/6250)⟩, ⟨areaIndex (2,3,1), true, (80011/500000)⟩, ⟨areaIndex (2,4,6), true, (35117/125000)⟩, ⟨areaIndex (2,3,4), true, (125649/1000000)⟩, ⟨areaIndex (0,5,6), true, (52271/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [73, 52, 0, 58, 21], ⟨areaIndex (4,1,9), true, (99193/1000000)⟩⟩, ⟨.polynomial 16, [95, 50, 80, 69, 32], ⟨areaIndex (2,6,7), true, (24789/250000)⟩⟩, ⟨.polynomial 17, [6, 9, 70, 93, 78, 87, 46], ⟨areaIndex (3,1,6), true, (38419/250000)⟩⟩, ⟨.polynomial 18, [71, 14, 69, 88, 70, 10, 47], ⟨areaIndex (1,6,8), true, (89959/500000)⟩⟩, ⟨.polynomial 19, [58, 86, 51, 92, 3, 87, 37], ⟨areaIndex (4,7,9), true, (24437/250000)⟩⟩, ⟨.polynomial 20, [76, 85, 0, 100, 70, 92, 27], ⟨areaIndex (0,1,7), true, (25069/250000)⟩⟩, ⟨.polynomial 21, [53, 100, 71, 87, 6, 85, 34], ⟨areaIndex (2,1,7), true, (15391/100000)⟩⟩, ⟨.polynomial 22, [20, 75, 93, 11, 15, 80, 50], ⟨areaIndex (3,4,6), true, (72443/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,6), true, (72443/200000)⟩, ⟨areaIndex (2,1,7), true, (15391/100000)⟩, ⟨areaIndex (0,1,7), true, (25069/250000)⟩, ⟨areaIndex (4,7,9), true, (24437/250000)⟩, ⟨areaIndex (1,6,8), true, (89959/500000)⟩, ⟨areaIndex (3,1,6), true, (38419/250000)⟩, ⟨areaIndex (2,6,7), true, (24789/250000)⟩, ⟨areaIndex (4,1,9), true, (99193/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [94, 75, 86, 81, 17, 76, 51], ⟨areaIndex (4,6,8), true, (82537/250000)⟩⟩, ⟨.polynomial 24, [16, 76, 87, 78, 20, 77, 52], ⟨areaIndex (5,6,8), true, (356951/1000000)⟩⟩, ⟨.polynomial 25, [89, 77, 87, 78, 88, 3, 53], ⟨areaIndex (6,7,8), true, (1867/10000)⟩⟩, ⟨.polynomial 26, [107, 65, 94, 84, 104, 69, 46], ⟨areaIndex (2,5,7), true, (218407/1000000)⟩⟩, ⟨.polynomial 27, [0, 98, 95, 17, 105, 69, 56], ⟨areaIndex (4,6,7), true, (138739/1000000)⟩⟩, ⟨.polynomial 28, [109, 60, 98, 78, 108, 63, 34], ⟨areaIndex (0,7,9), true, (58033/500000)⟩⟩, ⟨.polynomial 29, [108, 100, 19], ⟨areaIndex (0,2,4), true, (58367/125000)⟩⟩, ⟨.polynomial 30, [109, 94, 13], ⟨areaIndex (0,2,7), true, (71289/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,7), true, (71289/250000)⟩, ⟨areaIndex (0,2,4), true, (58367/125000)⟩, ⟨areaIndex (0,7,9), true, (58033/500000)⟩, ⟨areaIndex (4,6,7), true, (138739/1000000)⟩, ⟨areaIndex (2,5,7), true, (218407/1000000)⟩, ⟨areaIndex (6,7,8), true, (1867/10000)⟩, ⟨areaIndex (5,6,8), true, (356951/1000000)⟩, ⟨areaIndex (4,6,8), true, (82537/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [24, 102, 8], ⟨areaIndex (0,3,4), true, (559353/1000000)⟩⟩, ⟨.polynomial 32, [103, 48, 37], ⟨areaIndex (0,4,1), false, (813/1250)⟩⟩, ⟨.polynomial 33, [28, 12, 72], ⟨areaIndex (0,4,1), true, (345037/1000000)⟩⟩, ⟨.polynomial 34, [105, 97, 10], ⟨areaIndex (0,4,8), true, (129037/250000)⟩⟩, ⟨.polynomial 35, [106, 48, 38], ⟨areaIndex (0,4,9), false, (352911/500000)⟩⟩, ⟨.polynomial 36, [28, 99, 11], ⟨areaIndex (0,5,8), true, (554493/1000000)⟩⟩, ⟨.polynomial 37, [103, 100, 18], ⟨areaIndex (0,1,8), true, (182959/500000)⟩⟩, ⟨.polynomial 38, [102, 101, 12], ⟨areaIndex (0,7,8), true, (3727/10000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,7,8), true, (3727/10000)⟩, ⟨areaIndex (0,1,8), true, (182959/500000)⟩, ⟨areaIndex (0,5,8), true, (554493/1000000)⟩, ⟨areaIndex (0,4,9), false, (352911/500000)⟩, ⟨areaIndex (0,4,8), true, (129037/250000)⟩, ⟨areaIndex (0,4,1), true, (345037/1000000)⟩, ⟨areaIndex (0,4,1), false, (813/1250)⟩, ⟨areaIndex (0,3,4), true, (559353/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [12, 89, 74], ⟨areaIndex (2,5,9), true, (404407/1000000)⟩⟩, ⟨.polynomial 40, [79, 12, 74], ⟨areaIndex (4,1,6), true, (324739/1000000)⟩⟩, ⟨.polynomial 41, [6, 71], ⟨areaIndex (2,4,8), true, (190429/1000000)⟩⟩, ⟨.polynomial 42, [3, 68], ⟨areaIndex (2,7,8), true, (43671/200000)⟩⟩, ⟨.polynomial 43, [12, 71], ⟨areaIndex (2,1,7), true, (90747/500000)⟩⟩, ⟨.polynomial 44, [124, 70], ⟨areaIndex (0,1,7), true, (81729/500000)⟩⟩, ⟨.polynomial 45, [10, 57], ⟨areaIndex (4,7,8), true, (116319/500000)⟩⟩, ⟨.polynomial 46, [36, 43], ⟨areaIndex (2,6,8), true, (77639/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,6,8), true, (77639/500000)⟩, ⟨areaIndex (4,7,8), true, (116319/500000)⟩, ⟨areaIndex (0,1,7), true, (81729/500000)⟩, ⟨areaIndex (2,1,7), true, (90747/500000)⟩, ⟨areaIndex (2,7,8), true, (43671/200000)⟩, ⟨areaIndex (2,4,8), true, (190429/1000000)⟩, ⟨areaIndex (4,1,6), true, (324739/1000000)⟩, ⟨areaIndex (2,5,9), true, (404407/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [77, 37, 118, 126, 115, 20, 88], ⟨areaIndex (5,6,7), true, (22213/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [76, 101, 114, 127, 18, 106], ⟨areaIndex (2,4,6), true, (141551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [77, 102, 115, 128, 18, 5], ⟨areaIndex (2,6,7), true, (58349/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [78, 103, 116, 129, 18, 38, 98], ⟨areaIndex (3,4,6), true, (371381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [79, 104, 117, 130, 125, 111, 37], ⟨areaIndex (3,6,8), true, (140991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [80, 105, 118, 131, 125, 111, 95], ⟨areaIndex (4,5,6), true, (169137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [81, 106, 119, 132, 14, 10, 86], ⟨areaIndex (6,7,8), true, (38859/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [82, 107, 120, 133, 25, 104, 86], ⟨areaIndex (6,7,9), true, (6173/62500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (6,7,9), true, (6173/62500)⟩, ⟨areaIndex (6,7,8), true, (38859/200000)⟩, ⟨areaIndex (4,5,6), true, (169137/1000000)⟩, ⟨areaIndex (3,6,8), true, (140991/1000000)⟩, ⟨areaIndex (3,4,6), true, (371381/1000000)⟩, ⟨areaIndex (2,6,7), true, (58349/500000)⟩, ⟨areaIndex (2,4,6), true, (141551/500000)⟩, ⟨areaIndex (5,6,7), true, (22213/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [81, 5, 119, 134, 120, 40, 87], ⟨areaIndex (1,6,9), true, (6449/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [23, 95, 11, 51, 75, 70], ⟨areaIndex (0,7,8), false, (560063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [76, 33, 120, 128, 27, 134], ⟨areaIndex (0,2,6), true, (18673/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [77, 34, 121, 129, 26, 132], ⟨areaIndex (0,3,6), true, (53207/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [78, 35, 122, 130, 132, 22], ⟨areaIndex (0,5,6), true, (110991/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [79, 36, 123, 131, 26, 22], ⟨areaIndex (0,1,6), true, (102737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [80, 37, 124, 132, 91, 19], ⟨areaIndex (2,4,6), false, (215737/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [81, 38, 125, 133, 85, 110, 48], ⟨areaIndex (3,1,6), false, (69393/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,1,6), false, (69393/250000)⟩, ⟨areaIndex (2,4,6), false, (215737/500000)⟩, ⟨areaIndex (0,1,6), true, (102737/1000000)⟩, ⟨areaIndex (0,5,6), true, (110991/1000000)⟩, ⟨areaIndex (0,3,6), true, (53207/500000)⟩, ⟨areaIndex (0,2,6), true, (18673/200000)⟩, ⟨areaIndex (0,7,8), false, (560063/1000000)⟩, ⟨areaIndex (1,6,9), true, (6449/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [82, 39, 126, 134, 30, 67], ⟨areaIndex (4,1,6), false, (111149/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [83, 40, 127, 135, 28, 66], ⟨areaIndex (4,6,9), false, (292473/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [83, 103, 20, 133, 35, 124, 123], ⟨areaIndex (2,4,7), true, (311327/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [84, 104, 21, 134, 137, 13, 25], ⟨areaIndex (4,6,7), true, (76691/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 48, 130, 6, 149, 56, 127], ⟨areaIndex (2,3,6), true, (51239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 107, 24, 2, 28, 108, 105], ⟨areaIndex (5,7,9), true, (126507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [76, 49, 119, 3, 122, 28, 13], ⟨areaIndex (1,6,7), true, (61599/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,6, true⟩, [74, 103, 24, 109, 21, 123, 23], ⟨areaIndex (2,6,7), true, (25869/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,6,7), true, (25869/200000)⟩, ⟨areaIndex (1,6,7), true, (61599/500000)⟩, ⟨areaIndex (5,7,9), true, (126507/1000000)⟩, ⟨areaIndex (2,3,6), true, (51239/500000)⟩, ⟨areaIndex (4,6,7), true, (76691/500000)⟩, ⟨areaIndex (2,4,7), true, (311327/1000000)⟩, ⟨areaIndex (4,6,9), false, (292473/500000)⟩, ⟨areaIndex (4,1,6), false, (111149/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [75, 104, 25, 110, 20, 53, 19], ⟨areaIndex (3,6,7), true, (178739/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [73, 2, 24, 110, 59, 61, 4], ⟨areaIndex (2,3,7), true, (12889/100000)⟩⟩, ⟨.polynomial 0, [15, 144, 24], ⟨areaIndex (0,2,4), true, (469467/1000000)⟩⟩, ⟨.polynomial 47, [16, 13, 127], ⟨areaIndex (0,2,1), true, (144551/500000)⟩⟩, ⟨.polynomial 48, [17, 139, 4], ⟨areaIndex (0,2,7), true, (31571/100000)⟩⟩, ⟨.polynomial 1, [17, 147, 25], ⟨areaIndex (0,3,4), true, (114159/200000)⟩⟩, ⟨.polynomial 49, [18, 16, 59], ⟨areaIndex (0,3,1), true, (362827/1000000)⟩⟩, ⟨.polynomial 50, [19, 142, 6], ⟨areaIndex (0,3,7), true, (378153/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,7), true, (378153/1000000)⟩, ⟨areaIndex (0,3,1), true, (362827/1000000)⟩, ⟨areaIndex (0,3,4), true, (114159/200000)⟩, ⟨areaIndex (0,2,7), true, (31571/100000)⟩, ⟨areaIndex (0,2,1), true, (144551/500000)⟩, ⟨areaIndex (0,2,4), true, (469467/1000000)⟩, ⟨areaIndex (2,3,7), true, (12889/100000)⟩, ⟨areaIndex (3,6,7), true, (178739/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [74, 34, 118], ⟨areaIndex (0,4,1), true, (408219/1000000)⟩⟩, ⟨.polynomial 52, [148, 35, 118], ⟨areaIndex (0,5,1), true, (174729/500000)⟩⟩, ⟨.polynomial 3, [21, 144, 56], ⟨areaIndex (0,5,8), true, (280471/500000)⟩⟩, ⟨.polynomial 53, [21, 145, 63], ⟨areaIndex (0,1,8), true, (75131/200000)⟩⟩, ⟨.polynomial 54, [147, 146, 29], ⟨areaIndex (0,7,8), true, (76059/200000)⟩⟩, ⟨.polynomial 55, [123, 17, 14], ⟨areaIndex (4,1,6), true, (18479/50000)⟩⟩, ⟨.polynomial 56, [37, 16, 30], ⟨areaIndex (5,6,9), true, (16817/50000)⟩⟩, ⟨.polynomial 5, [12, 149, 163, 157, 105], ⟨areaIndex (0,2,6), true, (9373/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,6), true, (9373/100000)⟩, ⟨areaIndex (5,6,9), true, (16817/50000)⟩, ⟨areaIndex (4,1,6), true, (18479/50000)⟩, ⟨areaIndex (0,7,8), true, (76059/200000)⟩, ⟨areaIndex (0,1,8), true, (75131/200000)⟩, ⟨areaIndex (0,5,8), true, (280471/500000)⟩, ⟨areaIndex (0,5,1), true, (174729/500000)⟩, ⟨areaIndex (0,4,1), true, (408219/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 6, [10, 150, 161, 158, 106], ⟨areaIndex (0,3,6), true, (108067/1000000)⟩⟩, ⟨.polynomial 7, [161, 151, 159, 6, 107], ⟨areaIndex (0,5,6), true, (111923/1000000)⟩⟩, ⟨.polynomial 57, [9, 152, 160, 6, 108], ⟨areaIndex (0,1,6), true, (4531/40000)⟩⟩, ⟨.polynomial 8, [172, 48, 16, 150, 115], ⟨areaIndex (2,3,4), true, (75203/500000)⟩⟩, ⟨.polynomial 9, [17, 144, 4, 149, 119], ⟨areaIndex (2,4,6), true, (285041/1000000)⟩⟩, ⟨.polynomial 10, [1, 145, 24, 150, 30], ⟨areaIndex (2,3,1), true, (19039/100000)⟩⟩, ⟨.polynomial 13, [0, 139, 153, 141, 104], ⟨areaIndex (3,1,8), true, (208409/1000000)⟩⟩, ⟨.polynomial 14, [19, 131, 159, 148, 112], ⟨areaIndex (2,1,9), true, (17633/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,1,9), true, (17633/125000)⟩, ⟨areaIndex (3,1,8), true, (208409/1000000)⟩, ⟨areaIndex (2,3,1), true, (19039/100000)⟩, ⟨areaIndex (2,4,6), true, (285041/1000000)⟩, ⟨areaIndex (2,3,4), true, (75203/500000)⟩, ⟨areaIndex (0,1,6), true, (4531/40000)⟩, ⟨areaIndex (0,5,6), true, (111923/1000000)⟩, ⟨areaIndex (0,3,6), true, (108067/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [5, 147, 12, 148, 123], ⟨areaIndex (1,6,8), true, (189483/1000000)⟩⟩, ⟨.polynomial 59, [18, 133, 161, 141, 114], ⟨areaIndex (3,1,9), true, (5143/31250)⟩⟩, ⟨.polynomial 15, [155, 134, 2, 140, 103], ⟨areaIndex (4,1,9), true, (3979/40000)⟩⟩, ⟨.polynomial 60, [169, 2, 161, 13, 95], ⟨areaIndex (0,1,6), true, (28407/250000)⟩⟩, ⟨.polynomial 61, [152, 64, 52, 19, 151, 170, 129], ⟨areaIndex (1,6,8), true, (217729/1000000)⟩⟩, ⟨.polynomial 17, [7, 11, 153, 176, 32, 19, 129], ⟨areaIndex (3,1,6), true, (43781/250000)⟩⟩, ⟨.polynomial 62, [160, 56, 144, 25, 159, 169, 107], ⟨areaIndex (0,4,7), true, (83071/500000)⟩⟩, ⟨.polynomial 22, [25, 155, 173, 9, 14, 160, 130], ⟨areaIndex (3,4,6), true, (76727/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,6), true, (76727/200000)⟩, ⟨areaIndex (0,4,7), true, (83071/500000)⟩, ⟨areaIndex (3,1,6), true, (43781/250000)⟩, ⟨areaIndex (1,6,8), true, (217729/1000000)⟩, ⟨areaIndex (0,1,6), true, (28407/250000)⟩, ⟨areaIndex (4,1,9), true, (3979/40000)⟩, ⟨areaIndex (3,1,9), true, (5143/31250)⟩, ⟨areaIndex (1,6,8), true, (189483/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [15, 59, 167, 10, 24, 156, 131], ⟨areaIndex (3,6,7), true, (4873/25000)⟩⟩, ⟨.polynomial 23, [175, 156, 167, 162, 69, 157, 132], ⟨areaIndex (4,6,8), true, (373849/1000000)⟩⟩, ⟨.polynomial 23, [176, 157, 168, 163, 70, 158, 102], ⟨areaIndex (0,2,1), true, (303843/1000000)⟩⟩, ⟨.polynomial 24, [17, 158, 169, 160, 24, 159, 134], ⟨areaIndex (5,6,8), true, (375949/1000000)⟩⟩, ⟨.polynomial 25, [171, 159, 23, 160, 170, 63, 135], ⟨areaIndex (6,7,8), true, (21893/100000)⟩⟩, ⟨.polynomial 64, [184, 161, 153, 21, 27, 40, 131], ⟨areaIndex (2,5,6), true, (138549/500000)⟩⟩, ⟨.polynomial 65, [185, 148, 177, 157, 30, 152, 76], ⟨areaIndex (3,5,7), true, (66709/250000)⟩⟩, ⟨.polynomial 66, [149, 24, 142, 57, 12, 62, 111], ⟨areaIndex (4,7,9), true, (110963/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,7,9), true, (110963/1000000)⟩, ⟨areaIndex (3,5,7), true, (66709/250000)⟩, ⟨areaIndex (2,5,6), true, (138549/500000)⟩, ⟨areaIndex (6,7,8), true, (21893/100000)⟩, ⟨areaIndex (5,6,8), true, (375949/1000000)⟩, ⟨areaIndex (0,2,1), true, (303843/1000000)⟩, ⟨areaIndex (4,6,8), true, (373849/1000000)⟩, ⟨areaIndex (3,6,7), true, (4873/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [34, 144, 157, 66, 185, 150, 130], ⟨areaIndex (3,1,7), true, (16461/125000)⟩⟩, ⟨.polynomial 68, [59, 144, 26, 151, 152, 42, 47], ⟨areaIndex (5,1,7), true, (6247/62500)⟩⟩, ⟨.polynomial 28, [194, 145, 32, 163, 7, 44, 119], ⟨areaIndex (0,7,9), true, (17417/125000)⟩⟩, ⟨.polynomial 29, [27, 185, 22], ⟨areaIndex (0,2,4), true, (471771/1000000)⟩⟩, ⟨.polynomial 30, [28, 179, 44], ⟨areaIndex (0,2,7), true, (12643/40000)⟩⟩, ⟨.polynomial 31, [28, 187, 13], ⟨areaIndex (0,3,4), true, (292351/500000)⟩⟩, ⟨.polynomial 69, [29, 181, 13], ⟨areaIndex (0,3,7), true, (395987/1000000)⟩⟩, ⟨.polynomial 32, [189, 134, 54], ⟨areaIndex (0,4,1), false, (637197/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,1), false, (637197/1000000)⟩, ⟨areaIndex (0,3,7), true, (395987/1000000)⟩, ⟨areaIndex (0,3,4), true, (292351/500000)⟩, ⟨areaIndex (0,2,7), true, (12643/40000)⟩, ⟨areaIndex (0,2,4), true, (471771/1000000)⟩, ⟨areaIndex (0,7,9), true, (17417/125000)⟩, ⟨areaIndex (5,1,7), true, (6247/62500)⟩, ⟨areaIndex (3,1,7), true, (16461/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [17, 74, 158], ⟨areaIndex (0,4,1), true, (2113/5000)⟩⟩, ⟨.polynomial 34, [191, 183, 15], ⟨areaIndex (0,4,8), true, (559849/1000000)⟩⟩, ⟨.polynomial 35, [192, 134, 56], ⟨areaIndex (0,4,9), false, (344283/500000)⟩⟩, ⟨.polynomial 36, [33, 185, 15], ⟨areaIndex (0,5,8), true, (72609/125000)⟩⟩, ⟨.polynomial 37, [24, 186, 23], ⟨areaIndex (0,1,8), true, (424357/1000000)⟩⟩, ⟨.polynomial 38, [188, 187, 16], ⟨areaIndex (0,7,8), true, (40493/100000)⟩⟩, ⟨.polynomial 70, [135, 178, 62], ⟨areaIndex (2,3,1), false, (46021/125000)⟩⟩, ⟨.polynomial 43, [10, 154], ⟨areaIndex (2,1,7), true, (100587/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,1,7), true, (100587/500000)⟩, ⟨areaIndex (2,3,1), false, (46021/125000)⟩, ⟨areaIndex (0,7,8), true, (40493/100000)⟩, ⟨areaIndex (0,1,8), true, (424357/1000000)⟩, ⟨areaIndex (0,5,8), true, (72609/125000)⟩, ⟨areaIndex (0,4,9), false, (344283/500000)⟩, ⟨areaIndex (0,4,8), true, (559849/1000000)⟩, ⟨areaIndex (0,4,1), true, (2113/5000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [21, 153], ⟨areaIndex (0,1,7), true, (178013/1000000)⟩⟩, ⟨.polynomial 45, [7, 71], ⟨areaIndex (4,7,8), true, (253347/1000000)⟩⟩, ⟨.polynomial 46, [37, 126], ⟨areaIndex (2,6,8), true, (157547/1000000)⟩⟩, ⟨.polynomial 71, [25, 68], ⟨areaIndex (2,4,8), true, (216169/1000000)⟩⟩, ⟨.polynomial 72, [5], ⟨areaIndex (2,3,4), false, (46021/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [160, 185, 33, 45, 17, 190], ⟨areaIndex (2,4,6), true, (285617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [161, 186, 34, 46, 16, 42, 181], ⟨areaIndex (3,4,6), true, (384539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [162, 187, 35, 47, 16, 61, 22], ⟨areaIndex (3,6,7), true, (19639/100000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,6,7), true, (19639/100000)⟩, ⟨areaIndex (3,4,6), true, (384539/1000000)⟩, ⟨areaIndex (2,4,6), true, (285617/1000000)⟩, ⟨areaIndex (2,3,4), false, (46021/125000)⟩, ⟨areaIndex (2,4,8), true, (216169/1000000)⟩, ⟨areaIndex (2,6,8), true, (157547/1000000)⟩, ⟨areaIndex (4,7,8), true, (253347/1000000)⟩, ⟨areaIndex (0,1,7), true, (178013/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [163, 188, 36, 48, 209, 195, 41], ⟨areaIndex (3,6,8), true, (2236/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [164, 189, 37, 49, 209, 195, 179], ⟨areaIndex (4,5,6), true, (85873/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [165, 190, 38, 50, 23, 187, 169], ⟨areaIndex (6,7,9), true, (104587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,8, true⟩, [162, 4, 209, 50, 163, 198, 146], ⟨areaIndex (2,6,8), false, (172049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [163, 5, 210, 51, 207, 29, 180], ⟨areaIndex (5,6,7), true, (113557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [162, 5, 204, 52, 205, 43, 172], ⟨areaIndex (1,6,9), true, (5217/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [22, 180, 13, 39, 160, 155], ⟨areaIndex (0,7,8), false, (13943/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [161, 37, 205, 213, 27, 219], ⟨areaIndex (0,2,6), true, (94063/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,2,6), true, (94063/1000000)⟩, ⟨areaIndex (0,7,8), false, (13943/25000)⟩, ⟨areaIndex (1,6,9), true, (5217/50000)⟩, ⟨areaIndex (5,6,7), true, (113557/1000000)⟩, ⟨areaIndex (2,6,8), false, (172049/500000)⟩, ⟨areaIndex (6,7,9), true, (104587/1000000)⟩, ⟨areaIndex (4,5,6), true, (85873/500000)⟩, ⟨areaIndex (3,6,8), true, (2236/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [162, 38, 206, 214, 26, 217], ⟨areaIndex (0,3,6), true, (110077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [163, 39, 207, 215, 217, 21], ⟨areaIndex (0,5,6), true, (114803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [164, 40, 208, 216, 25, 21], ⟨areaIndex (0,1,6), true, (122391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [165, 41, 209, 217, 176, 15], ⟨areaIndex (2,4,6), false, (85551/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [166, 42, 210, 218, 170, 195, 53], ⟨areaIndex (3,1,6), false, (138241/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [167, 43, 211, 219, 29, 152], ⟨areaIndex (4,1,6), false, (21899/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [168, 44, 212, 220, 27, 151], ⟨areaIndex (4,6,9), false, (572677/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [168, 37, 22, 218, 35, 209, 208], ⟨areaIndex (2,4,7), true, (157829/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,7), true, (157829/500000)⟩, ⟨areaIndex (4,6,9), false, (572677/1000000)⟩, ⟨areaIndex (4,1,6), false, (21899/40000)⟩, ⟨areaIndex (3,1,6), false, (138241/500000)⟩, ⟨areaIndex (2,4,6), false, (85551/200000)⟩, ⟨areaIndex (0,1,6), true, (122391/1000000)⟩, ⟨areaIndex (0,5,6), true, (114803/1000000)⟩, ⟨areaIndex (0,3,6), true, (110077/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [169, 38, 23, 219, 222, 14, 66], ⟨areaIndex (4,6,7), true, (81791/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [166, 52, 215, 6, 234, 59, 212], ⟨areaIndex (2,3,6), true, (26693/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [160, 42, 203, 2, 206, 68, 12], ⟨areaIndex (1,6,7), true, (128791/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 0, 2, 193, 194, 191, 68], ⟨areaIndex (5,7,9), true, (2099/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,6, true⟩, [159, 188, 26, 194, 22, 208, 25], ⟨areaIndex (2,6,7), true, (65017/500000)⟩⟩, ⟨.polynomial 0, [13, 227, 23], ⟨areaIndex (0,2,4), true, (11817/25000)⟩⟩, ⟨.polynomial 73, [14, 12, 48], ⟨areaIndex (0,2,5), true, (121491/250000)⟩⟩, ⟨.polynomial 47, [15, 12, 211], ⟨areaIndex (0,2,1), true, (154727/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,2,1), true, (154727/500000)⟩, ⟨areaIndex (0,2,5), true, (121491/250000)⟩, ⟨areaIndex (0,2,4), true, (11817/25000)⟩, ⟨areaIndex (2,6,7), true, (65017/500000)⟩, ⟨areaIndex (5,7,9), true, (2099/15625)⟩, ⟨areaIndex (1,6,7), true, (128791/1000000)⟩, ⟨areaIndex (2,3,6), true, (26693/250000)⟩, ⟨areaIndex (4,6,7), true, (81791/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [16, 223, 3], ⟨areaIndex (0,2,7), true, (317097/1000000)⟩⟩, ⟨.polynomial 1, [16, 231, 26], ⟨areaIndex (0,3,4), true, (18363/31250)⟩⟩, ⟨.polynomial 49, [17, 15, 60], ⟨areaIndex (0,3,1), true, (50949/125000)⟩⟩, ⟨.polynomial 50, [18, 226, 27], ⟨areaIndex (0,3,7), true, (399467/1000000)⟩⟩, ⟨.polynomial 51, [61, 35, 202], ⟨areaIndex (0,4,1), true, (87431/200000)⟩⟩, ⟨.polynomial 52, [232, 36, 51], ⟨areaIndex (0,5,1), true, (74193/200000)⟩⟩, ⟨.polynomial 3, [20, 228, 58], ⟨areaIndex (0,5,8), true, (72969/125000)⟩⟩, ⟨.polynomial 53, [20, 229, 66], ⟨areaIndex (0,1,8), true, (2707/6250)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,1,8), true, (2707/6250)⟩, ⟨areaIndex (0,5,8), true, (72969/125000)⟩, ⟨areaIndex (0,5,1), true, (74193/200000)⟩, ⟨areaIndex (0,4,1), true, (87431/200000)⟩, ⟨areaIndex (0,3,7), true, (399467/1000000)⟩, ⟨areaIndex (0,3,1), true, (50949/125000)⟩, ⟨areaIndex (0,3,4), true, (18363/31250)⟩, ⟨areaIndex (0,2,7), true, (317097/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [206, 15, 13], ⟨areaIndex (4,1,6), true, (385373/1000000)⟩⟩, ⟨.polynomial 56, [28, 13, 30], ⟨areaIndex (5,6,9), true, (2203/6250)⟩⟩, ⟨.polynomial 5, [12, 232, 246, 240, 188], ⟨areaIndex (0,2,6), true, (18839/200000)⟩⟩, ⟨.polynomial 6, [9, 233, 244, 241, 189], ⟨areaIndex (0,3,6), true, (55249/500000)⟩⟩, ⟨.polynomial 7, [244, 234, 242, 5, 190], ⟨areaIndex (0,5,6), true, (115219/1000000)⟩⟩, ⟨.polynomial 74, [245, 47, 51, 240, 189], ⟨areaIndex (0,4,7), true, (10997/62500)⟩⟩, ⟨.polynomial 57, [9, 236, 244, 6, 192], ⟨areaIndex (0,1,6), true, (393/3125)⟩⟩, ⟨.polynomial 8, [256, 43, 17, 234, 199], ⟨areaIndex (2,3,4), true, (78503/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,4), true, (78503/500000)⟩, ⟨areaIndex (0,1,6), true, (393/3125)⟩, ⟨areaIndex (0,4,7), true, (10997/62500)⟩, ⟨areaIndex (0,5,6), true, (115219/1000000)⟩, ⟨areaIndex (0,3,6), true, (55249/500000)⟩, ⟨areaIndex (0,2,6), true, (18839/200000)⟩, ⟨areaIndex (5,6,9), true, (2203/6250)⟩, ⟨areaIndex (4,1,6), true, (385373/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 75, [5, 48, 15, 228, 203], ⟨areaIndex (2,6,7), true, (65127/500000)⟩⟩, ⟨.polynomial 10, [1, 229, 23, 234, 29], ⟨areaIndex (2,3,1), true, (200157/1000000)⟩⟩, ⟨.polynomial 13, [0, 223, 237, 225, 45], ⟨areaIndex (3,1,8), true, (107179/500000)⟩⟩, ⟨.polynomial 76, [19, 80, 243, 236, 59], ⟨areaIndex (2,1,9), true, (29077/200000)⟩⟩, ⟨.polynomial 59, [17, 216, 244, 224, 197], ⟨areaIndex (3,1,9), true, (17197/100000)⟩⟩, ⟨.polynomial 15, [238, 217, 1, 223, 186], ⟨areaIndex (4,1,9), true, (100207/1000000)⟩⟩, ⟨.polynomial 77, [258, 227, 60, 241, 189], ⟨areaIndex (0,3,8), true, (91891/500000)⟩⟩, ⟨.polynomial 78, [240, 11, 14, 264, 235, 21, 205], ⟨areaIndex (2,4,6), true, (291253/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,4,6), true, (291253/1000000)⟩, ⟨areaIndex (0,3,8), true, (91891/500000)⟩, ⟨areaIndex (4,1,9), true, (100207/1000000)⟩, ⟨areaIndex (3,1,9), true, (17197/100000)⟩, ⟨areaIndex (2,1,9), true, (29077/200000)⟩, ⟨areaIndex (3,1,8), true, (107179/500000)⟩, ⟨areaIndex (2,3,1), true, (200157/1000000)⟩, ⟨areaIndex (2,6,7), true, (65127/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 79, [6, 254, 236, 22, 30, 19, 213], ⟨areaIndex (3,1,6), true, (185787/1000000)⟩⟩, ⟨.polynomial 80, [0, 63, 48, 20, 6, 255, 208], ⟨areaIndex (1,6,8), true, (118579/500000)⟩⟩, ⟨.polynomial 22, [24, 238, 256, 8, 14, 243, 213], ⟨areaIndex (3,4,6), true, (49329/125000)⟩⟩, ⟨.polynomial 81, [232, 27, 65, 9, 4, 244, 210], ⟨areaIndex (2,1,8), true, (8363/25000)⟩⟩, ⟨.polynomial 63, [16, 60, 251, 10, 24, 240, 215], ⟨areaIndex (3,6,7), true, (209727/1000000)⟩⟩, ⟨.polynomial 23, [185, 216, 251, 246, 67, 241, 259], ⟨areaIndex (2,1,8), false, (302367/500000)⟩⟩, ⟨.polynomial 23, [260, 2, 252, 247, 68, 242, 217], ⟨areaIndex (4,6,8), true, (389993/1000000)⟩⟩, ⟨.polynomial 23, [261, 3, 253, 248, 69, 243, 187], ⟨areaIndex (0,2,1), true, (79241/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,2,1), true, (79241/250000)⟩, ⟨areaIndex (4,6,8), true, (389993/1000000)⟩, ⟨areaIndex (2,1,8), false, (302367/500000)⟩, ⟨areaIndex (3,6,7), true, (209727/1000000)⟩, ⟨areaIndex (2,1,8), true, (8363/25000)⟩, ⟨areaIndex (3,4,6), true, (49329/125000)⟩, ⟨areaIndex (1,6,8), true, (118579/500000)⟩, ⟨areaIndex (3,1,6), true, (185787/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [19, 4, 254, 245, 25, 244, 219], ⟨areaIndex (5,6,8), true, (78179/200000)⟩⟩, ⟨.polynomial 25, [256, 5, 67, 245, 255, 65, 220], ⟨areaIndex (6,7,8), true, (58807/250000)⟩⟩, ⟨.polynomial 64, [269, 246, 238, 23, 28, 40, 216], ⟨areaIndex (2,5,6), true, (56873/200000)⟩⟩, ⟨.polynomial 65, [270, 233, 262, 242, 31, 237, 75], ⟨areaIndex (3,5,7), true, (138501/500000)⟩⟩, ⟨.polynomial 66, [234, 26, 227, 58, 14, 55, 196], ⟨areaIndex (4,7,9), true, (7183/62500)⟩⟩, ⟨.polynomial 82, [278, 11, 256, 22, 14, 249, 48], ⟨areaIndex (0,2,8), true, (45973/250000)⟩⟩, ⟨.polynomial 83, [243, 23, 76, 13, 15, 29, 221], ⟨areaIndex (1,6,8), true, (237191/1000000)⟩⟩, ⟨.polynomial 68, [61, 230, 29, 237, 238, 44, 48], ⟨areaIndex (5,1,7), true, (53023/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,1,7), true, (53023/500000)⟩, ⟨areaIndex (1,6,8), true, (237191/1000000)⟩, ⟨areaIndex (0,2,8), true, (45973/250000)⟩, ⟨areaIndex (4,7,9), true, (7183/62500)⟩, ⟨areaIndex (3,5,7), true, (138501/500000)⟩, ⟨areaIndex (2,5,6), true, (56873/200000)⟩, ⟨areaIndex (6,7,8), true, (58807/250000)⟩, ⟨areaIndex (5,6,8), true, (78179/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [41, 231, 34, 249, 8, 44, 205], ⟨areaIndex (0,7,9), true, (149403/1000000)⟩⟩, ⟨.polynomial 29, [30, 271, 17], ⟨areaIndex (0,2,4), true, (29903/62500)⟩⟩, ⟨.polynomial 84, [229, 27, 254], ⟨areaIndex (0,2,6), false, (76563/500000)⟩⟩, ⟨.polynomial 30, [32, 266, 26], ⟨areaIndex (0,2,7), true, (317449/1000000)⟩⟩, ⟨.polynomial 85, [1, 266, 64], ⟨areaIndex (0,2,8), false, (6316/15625)⟩⟩, ⟨.polynomial 31, [33, 275, 18], ⟨areaIndex (0,3,4), true, (59813/100000)⟩⟩, ⟨.polynomial 32, [276, 221, 56], ⟨areaIndex (0,4,1), false, (628927/1000000)⟩⟩, ⟨.polynomial 33, [33, 78, 245], ⟨areaIndex (0,4,1), true, (89393/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,1), true, (89393/200000)⟩, ⟨areaIndex (0,4,1), false, (628927/1000000)⟩, ⟨areaIndex (0,3,4), true, (59813/100000)⟩, ⟨areaIndex (0,2,8), false, (6316/15625)⟩, ⟨areaIndex (0,2,7), true, (317449/1000000)⟩, ⟨areaIndex (0,2,6), false, (76563/500000)⟩, ⟨areaIndex (0,2,4), true, (29903/62500)⟩, ⟨areaIndex (0,7,9), true, (149403/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [278, 270, 17], ⟨areaIndex (0,4,8), true, (575993/1000000)⟩⟩, ⟨.polynomial 35, [279, 221, 58], ⟨areaIndex (0,4,9), false, (676297/1000000)⟩⟩, ⟨.polynomial 36, [37, 272, 17], ⟨areaIndex (0,5,8), true, (299557/500000)⟩⟩, ⟨.polynomial 37, [36, 273, 12], ⟨areaIndex (0,1,8), true, (455951/1000000)⟩⟩, ⟨.polynomial 38, [275, 274, 18], ⟨areaIndex (0,7,8), true, (105307/250000)⟩⟩, ⟨.polynomial 70, [222, 265, 64], ⟨areaIndex (2,3,1), false, (183539/500000)⟩⟩, ⟨.polynomial 43, [10, 241], ⟨areaIndex (2,1,7), true, (3157/15625)⟩⟩, ⟨.polynomial 44, [23, 240], ⟨areaIndex (0,1,7), true, (1857/10000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,1,7), true, (1857/10000)⟩, ⟨areaIndex (2,1,7), true, (3157/15625)⟩, ⟨areaIndex (2,3,1), false, (183539/500000)⟩, ⟨areaIndex (0,7,8), true, (105307/250000)⟩, ⟨areaIndex (0,1,8), true, (455951/1000000)⟩, ⟨areaIndex (0,5,8), true, (299557/500000)⟩, ⟨areaIndex (0,4,9), false, (676297/1000000)⟩, ⟨areaIndex (0,4,8), true, (575993/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [7, 73], ⟨areaIndex (4,7,8), true, (65493/250000)⟩⟩, ⟨.polynomial 46, [33, 213], ⟨areaIndex (2,6,8), true, (160981/1000000)⟩⟩, ⟨.polynomial 71, [27, 70], ⟨areaIndex (2,4,8), true, (113461/500000)⟩⟩, ⟨.polynomial 72, [5], ⟨areaIndex (2,3,4), false, (183539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [247, 272, 45, 49, 37, 279, 41], ⟨areaIndex (3,6,8), true, (146441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [248, 273, 46, 50, 293, 279, 263], ⟨areaIndex (4,5,6), true, (173281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [249, 274, 47, 51, 21, 271, 253], ⟨areaIndex (6,7,9), true, (21421/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,8, true⟩, [246, 36, 293, 51, 18, 282, 230], ⟨areaIndex (2,6,8), false, (85293/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,6,8), false, (85293/250000)⟩, ⟨areaIndex (6,7,9), true, (21421/200000)⟩, ⟨areaIndex (4,5,6), true, (173281/1000000)⟩, ⟨areaIndex (3,6,8), true, (146441/1000000)⟩, ⟨areaIndex (2,3,4), false, (183539/500000)⟩, ⟨areaIndex (2,4,8), true, (113461/500000)⟩, ⟨areaIndex (2,6,8), true, (160981/1000000)⟩, ⟨areaIndex (4,7,8), true, (65493/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [247, 37, 294, 52, 291, 28, 264], ⟨areaIndex (5,6,7), true, (114759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [246, 36, 288, 53, 289, 44, 256], ⟨areaIndex (1,6,9), true, (13189/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [19, 264, 10, 52, 244, 239], ⟨areaIndex (0,7,8), false, (111247/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [245, 36, 289, 297, 25, 29], ⟨areaIndex (0,2,6), true, (2991/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [246, 37, 290, 298, 22, 45], ⟨areaIndex (0,3,6), true, (112991/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [247, 38, 291, 299, 301, 18], ⟨areaIndex (0,5,6), true, (117439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [248, 39, 292, 300, 22, 18], ⟨areaIndex (0,1,6), true, (130477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [249, 40, 293, 301, 260, 12], ⟨areaIndex (2,4,6), false, (426201/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,4,6), false, (426201/1000000)⟩, ⟨areaIndex (0,1,6), true, (130477/1000000)⟩, ⟨areaIndex (0,5,6), true, (117439/1000000)⟩, ⟨areaIndex (0,3,6), true, (112991/1000000)⟩, ⟨areaIndex (0,2,6), true, (2991/31250)⟩, ⟨areaIndex (0,7,8), false, (111247/200000)⟩, ⟨areaIndex (1,6,9), true, (13189/125000)⟩, ⟨areaIndex (5,6,7), true, (114759/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [250, 41, 294, 302, 254, 279, 53], ⟨areaIndex (3,1,6), false, (137811/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [251, 42, 295, 303, 26, 236], ⟨areaIndex (4,1,6), false, (67781/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [252, 43, 296, 304, 24, 235], ⟨areaIndex (4,6,9), false, (281977/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [252, 35, 19, 302, 33, 293, 292], ⟨areaIndex (2,4,7), true, (80003/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [253, 36, 20, 303, 306, 14, 67], ⟨areaIndex (4,6,7), true, (41943/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [250, 38, 299, 6, 318, 59, 296], ⟨areaIndex (2,3,6), true, (108153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [244, 41, 287, 2, 290, 69, 12], ⟨areaIndex (1,6,7), true, (4097/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 0, 2, 277, 278, 275, 69], ⟨areaIndex (5,7,9), true, (68751/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (5,7,9), true, (68751/500000)⟩, ⟨areaIndex (1,6,7), true, (4097/31250)⟩, ⟨areaIndex (2,3,6), true, (108153/1000000)⟩, ⟨areaIndex (4,6,7), true, (41943/250000)⟩, ⟨areaIndex (2,4,7), true, (80003/250000)⟩, ⟨areaIndex (4,6,9), false, (281977/500000)⟩, ⟨areaIndex (4,1,6), false, (67781/125000)⟩, ⟨areaIndex (3,1,6), false, (137811/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,6, true⟩, [243, 272, 23, 278, 56, 292, 22], ⟨areaIndex (2,6,7), true, (6567/50000)⟩⟩, ⟨.polynomial 0, [13, 311, 57], ⟨areaIndex (0,2,4), true, (95993/200000)⟩⟩, ⟨.polynomial 73, [14, 12, 47], ⟨areaIndex (0,2,5), true, (124379/250000)⟩⟩, ⟨.polynomial 47, [15, 12, 295], ⟨areaIndex (0,2,1), true, (319189/1000000)⟩⟩, ⟨.polynomial 48, [16, 307, 3], ⟨areaIndex (0,2,7), true, (80013/250000)⟩⟩, ⟨.polynomial 1, [16, 315, 58], ⟨areaIndex (0,3,4), true, (600623/1000000)⟩⟩, ⟨.polynomial 49, [17, 15, 61], ⟨areaIndex (0,3,1), true, (85851/200000)⟩⟩, ⟨.polynomial 50, [18, 310, 58], ⟨areaIndex (0,3,7), true, (207859/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,7), true, (207859/500000)⟩, ⟨areaIndex (0,3,1), true, (85851/200000)⟩, ⟨areaIndex (0,3,4), true, (600623/1000000)⟩, ⟨areaIndex (0,2,7), true, (80013/250000)⟩, ⟨areaIndex (0,2,1), true, (319189/1000000)⟩, ⟨areaIndex (0,2,5), true, (124379/250000)⟩, ⟨areaIndex (0,2,4), true, (95993/200000)⟩, ⟨areaIndex (2,6,7), true, (6567/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [74, 32, 286], ⟨areaIndex (0,4,1), true, (113663/250000)⟩⟩, ⟨.polynomial 52, [316, 33, 49], ⟨areaIndex (0,5,1), true, (192373/500000)⟩⟩, ⟨.polynomial 3, [20, 312, 57], ⟨areaIndex (0,5,8), true, (300667/500000)⟩⟩, ⟨.polynomial 53, [20, 313, 52], ⟨areaIndex (0,1,8), true, (115167/250000)⟩⟩, ⟨.polynomial 55, [290, 15, 13], ⟨areaIndex (4,1,6), true, (97969/250000)⟩⟩, ⟨.polynomial 86, [291, 36, 285], ⟨areaIndex (4,1,8), true, (111993/250000)⟩⟩, ⟨.polynomial 56, [29, 14, 31], ⟨areaIndex (5,6,9), true, (179683/500000)⟩⟩, ⟨.polynomial 5, [13, 317, 57, 325, 273], ⟨areaIndex (0,2,6), true, (95931/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,6), true, (95931/1000000)⟩, ⟨areaIndex (5,6,9), true, (179683/500000)⟩, ⟨areaIndex (4,1,8), true, (111993/250000)⟩, ⟨areaIndex (4,1,6), true, (97969/250000)⟩, ⟨areaIndex (0,1,8), true, (115167/250000)⟩, ⟨areaIndex (0,5,8), true, (300667/500000)⟩, ⟨areaIndex (0,5,1), true, (192373/500000)⟩, ⟨areaIndex (0,4,1), true, (113663/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 6, [10, 318, 73, 326, 274], ⟨areaIndex (0,3,6), true, (113351/1000000)⟩⟩, ⟨.polynomial 7, [329, 319, 327, 6, 275], ⟨areaIndex (0,5,6), true, (368/3125)⟩⟩, ⟨.polynomial 74, [330, 45, 49, 325, 274], ⟨areaIndex (0,4,7), true, (182279/1000000)⟩⟩, ⟨.polynomial 57, [10, 321, 329, 7, 277], ⟨areaIndex (0,1,6), true, (13227/100000)⟩⟩, ⟨.polynomial 8, [341, 41, 18, 319, 55], ⟨areaIndex (2,3,4), true, (162633/1000000)⟩⟩, ⟨.polynomial 75, [5, 46, 16, 313, 288], ⟨areaIndex (2,6,7), true, (132157/1000000)⟩⟩, ⟨.polynomial 10, [1, 314, 24, 319, 30], ⟨areaIndex (2,3,1), true, (204269/1000000)⟩⟩, ⟨.polynomial 87, [0, 44, 322, 320, 73], ⟨areaIndex (2,3,4), true, (178937/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,3,4), true, (178937/1000000)⟩, ⟨areaIndex (2,3,1), true, (204269/1000000)⟩, ⟨areaIndex (2,6,7), true, (132157/1000000)⟩, ⟨areaIndex (2,3,4), true, (162633/1000000)⟩, ⟨areaIndex (0,1,6), true, (13227/100000)⟩, ⟨areaIndex (0,4,7), true, (182279/1000000)⟩, ⟨areaIndex (0,5,6), true, (368/3125)⟩, ⟨areaIndex (0,3,6), true, (113351/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 13, [1, 309, 323, 311, 44], ⟨areaIndex (3,1,8), true, (54009/250000)⟩⟩, ⟨.polynomial 76, [21, 83, 329, 322, 58], ⟨areaIndex (2,1,9), true, (18651/125000)⟩⟩, ⟨.polynomial 59, [19, 302, 330, 310, 283], ⟨areaIndex (3,1,9), true, (43887/250000)⟩⟩, ⟨.polynomial 15, [324, 303, 1, 309, 272], ⟨areaIndex (4,1,9), true, (20171/200000)⟩⟩, ⟨.polynomial 77, [70, 313, 59, 327, 275], ⟨areaIndex (0,3,8), true, (188973/1000000)⟩⟩, ⟨.polynomial 78, [326, 12, 16, 350, 321, 23, 291], ⟨areaIndex (2,4,6), true, (148923/500000)⟩⟩, ⟨.polynomial 79, [7, 340, 322, 24, 32, 21, 299], ⟨areaIndex (3,1,6), true, (192119/1000000)⟩⟩, ⟨.polynomial 80, [0, 62, 50, 22, 6, 341, 294], ⟨areaIndex (1,6,8), true, (250921/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,8), true, (250921/1000000)⟩, ⟨areaIndex (3,1,6), true, (192119/1000000)⟩, ⟨areaIndex (2,4,6), true, (148923/500000)⟩, ⟨areaIndex (0,3,8), true, (188973/1000000)⟩, ⟨areaIndex (4,1,9), true, (20171/200000)⟩, ⟨areaIndex (3,1,9), true, (43887/250000)⟩, ⟨areaIndex (2,1,9), true, (18651/125000)⟩, ⟨areaIndex (3,1,8), true, (54009/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [26, 324, 342, 9, 15, 329, 299], ⟨areaIndex (3,4,6), true, (80803/200000)⟩⟩, ⟨.polynomial 81, [318, 29, 64, 10, 4, 330, 296], ⟨areaIndex (2,1,8), true, (173591/500000)⟩⟩, ⟨.polynomial 63, [17, 59, 337, 11, 26, 326, 301], ⟨areaIndex (3,6,7), true, (216629/1000000)⟩⟩, ⟨.polynomial 23, [271, 302, 337, 332, 66, 327, 345], ⟨areaIndex (2,1,8), false, (58859/100000)⟩⟩, ⟨.polynomial 23, [346, 2, 338, 333, 67, 328, 303], ⟨areaIndex (4,6,8), true, (397197/1000000)⟩⟩, ⟨.polynomial 23, [347, 3, 339, 334, 68, 329, 273], ⟨areaIndex (0,2,1), true, (322819/1000000)⟩⟩, ⟨.polynomial 24, [20, 4, 340, 331, 27, 330, 305], ⟨areaIndex (5,6,8), true, (401587/1000000)⟩⟩, ⟨.polynomial 25, [342, 5, 66, 331, 341, 64, 306], ⟨areaIndex (6,7,8), true, (242689/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (6,7,8), true, (242689/1000000)⟩, ⟨areaIndex (5,6,8), true, (401587/1000000)⟩, ⟨areaIndex (0,2,1), true, (322819/1000000)⟩, ⟨areaIndex (4,6,8), true, (397197/1000000)⟩, ⟨areaIndex (2,1,8), false, (58859/100000)⟩, ⟨areaIndex (3,6,7), true, (216629/1000000)⟩, ⟨areaIndex (2,1,8), true, (173591/500000)⟩, ⟨areaIndex (3,4,6), true, (80803/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [355, 332, 324, 24, 30, 42, 302], ⟨areaIndex (2,5,6), true, (2319/8000)⟩⟩, ⟨.polynomial 88, [329, 83, 353, 340, 356, 62, 304], ⟨areaIndex (2,5,8), true, (49521/200000)⟩⟩, ⟨.polynomial 65, [357, 320, 349, 329, 34, 324, 75], ⟨areaIndex (3,5,7), true, (284227/1000000)⟩⟩, ⟨.polynomial 89, [350, 29, 70, 325, 32, 321, 76], ⟨areaIndex (5,7,8), true, (248011/1000000)⟩⟩, ⟨.polynomial 90, [351, 7, 0, 354, 71, 62, 300], ⟨areaIndex (4,6,7), true, (84449/500000)⟩⟩, ⟨.polynomial 66, [323, 30, 316, 63, 17, 60, 285], ⟨areaIndex (4,7,9), true, (116797/1000000)⟩⟩, ⟨.polynomial 82, [367, 14, 345, 26, 17, 338, 53], ⟨areaIndex (0,2,8), true, (96529/500000)⟩⟩, ⟨.polynomial 68, [65, 318, 32, 325, 326, 48, 52], ⟨areaIndex (5,1,7), true, (109457/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,1,7), true, (109457/1000000)⟩, ⟨areaIndex (0,2,8), true, (96529/500000)⟩, ⟨areaIndex (4,7,9), true, (116797/1000000)⟩, ⟨areaIndex (4,6,7), true, (84449/500000)⟩, ⟨areaIndex (5,7,8), true, (248011/1000000)⟩, ⟨areaIndex (3,5,7), true, (284227/1000000)⟩, ⟨areaIndex (2,5,8), true, (49521/200000)⟩, ⟨areaIndex (2,5,6), true, (2319/8000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 28, [45, 319, 38, 337, 10, 48, 293], ⟨areaIndex (0,7,9), true, (38623/250000)⟩⟩, ⟨.polynomial 29, [33, 359, 19], ⟨areaIndex (0,2,4), true, (486777/1000000)⟩⟩, ⟨.polynomial 84, [317, 30, 342], ⟨areaIndex (0,2,6), false, (18327/125000)⟩⟩, ⟨.polynomial 30, [35, 354, 29], ⟨areaIndex (0,2,7), true, (5017/15625)⟩⟩, ⟨.polynomial 85, [1, 354, 68], ⟨areaIndex (0,2,8), false, (98697/250000)⟩⟩, ⟨.polynomial 31, [36, 363, 20], ⟨areaIndex (0,3,4), true, (305183/500000)⟩⟩, ⟨.polynomial 32, [364, 309, 60], ⟨areaIndex (0,4,1), false, (6237/10000)⟩⟩, ⟨.polynomial 33, [36, 79, 333], ⟨areaIndex (0,4,1), true, (460979/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,1), true, (460979/1000000)⟩, ⟨areaIndex (0,4,1), false, (6237/10000)⟩, ⟨areaIndex (0,3,4), true, (305183/500000)⟩, ⟨areaIndex (0,2,8), false, (98697/250000)⟩, ⟨areaIndex (0,2,7), true, (5017/15625)⟩, ⟨areaIndex (0,2,6), false, (18327/125000)⟩, ⟨areaIndex (0,2,4), true, (486777/1000000)⟩, ⟨areaIndex (0,7,9), true, (38623/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 34, [366, 358, 19], ⟨areaIndex (0,4,8), true, (583197/1000000)⟩⟩, ⟨.polynomial 35, [367, 309, 62], ⟨areaIndex (0,4,9), false, (333787/500000)⟩⟩, ⟨.polynomial 36, [40, 360, 19], ⟨areaIndex (0,5,8), true, (612347/1000000)⟩⟩, ⟨.polynomial 37, [39, 361, 27], ⟨areaIndex (0,1,8), true, (476191/1000000)⟩⟩, ⟨.polynomial 38, [363, 362, 20], ⟨areaIndex (0,7,8), true, (428689/1000000)⟩⟩, ⟨.polynomial 70, [310, 353, 68], ⟨areaIndex (2,3,1), false, (183109/500000)⟩⟩, ⟨.polynomial 40, [340, 17, 63], ⟨areaIndex (4,1,6), true, (196501/500000)⟩⟩, ⟨.polynomial 43, [11, 330], ⟨areaIndex (2,1,7), true, (51091/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,1,7), true, (51091/250000)⟩, ⟨areaIndex (4,1,6), true, (196501/500000)⟩, ⟨areaIndex (2,3,1), false, (183109/500000)⟩, ⟨areaIndex (0,7,8), true, (428689/1000000)⟩, ⟨areaIndex (0,1,8), true, (476191/1000000)⟩, ⟨areaIndex (0,5,8), true, (612347/1000000)⟩, ⟨areaIndex (0,4,9), false, (333787/500000)⟩, ⟨areaIndex (0,4,8), true, (583197/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [26, 329], ⟨areaIndex (0,1,7), true, (189131/1000000)⟩⟩, ⟨.polynomial 45, [8, 78], ⟨areaIndex (4,7,8), true, (53219/200000)⟩⟩, ⟨.polynomial 71, [29, 74], ⟨areaIndex (2,4,8), true, (231717/1000000)⟩⟩, ⟨.polynomial 72, [5], ⟨areaIndex (2,3,4), false, (183109/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [335, 360, 48, 52, 16, 4], ⟨areaIndex (2,6,7), true, (66507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [336, 361, 49, 53, 16, 33], ⟨areaIndex (2,6,8), false, (330779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [337, 362, 50, 54, 16, 46, 357], ⟨areaIndex (3,4,6), true, (407941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [338, 363, 51, 55, 42, 370, 46], ⟨areaIndex (3,6,8), true, (74369/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,6,8), true, (74369/500000)⟩, ⟨areaIndex (3,4,6), true, (407941/1000000)⟩, ⟨areaIndex (2,6,8), false, (330779/1000000)⟩, ⟨areaIndex (2,6,7), true, (66507/500000)⟩, ⟨areaIndex (2,3,4), false, (183109/500000)⟩, ⟨areaIndex (2,4,8), true, (231717/1000000)⟩, ⟨areaIndex (4,7,8), true, (53219/200000)⟩, ⟨areaIndex (0,1,7), true, (189131/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [339, 364, 52, 56, 384, 370, 354], ⟨areaIndex (4,5,6), true, (21763/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [340, 365, 53, 57, 24, 362, 344], ⟨areaIndex (6,7,9), true, (108377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [337, 3, 384, 57, 381, 31, 354], ⟨areaIndex (5,6,7), true, (115613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [336, 40, 378, 58, 379, 48, 346], ⟨areaIndex (1,6,9), true, (53039/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [21, 354, 11, 57, 334, 329], ⟨areaIndex (0,7,8), false, (138827/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [335, 40, 379, 387, 27, 30], ⟨areaIndex (0,2,6), true, (307/3125)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [336, 41, 380, 388, 24, 49], ⟨areaIndex (0,3,6), true, (115509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [337, 42, 381, 389, 391, 20], ⟨areaIndex (0,5,6), true, (119351/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,6), true, (119351/1000000)⟩, ⟨areaIndex (0,3,6), true, (115509/1000000)⟩, ⟨areaIndex (0,2,6), true, (307/3125)⟩, ⟨areaIndex (0,7,8), false, (138827/250000)⟩, ⟨areaIndex (1,6,9), true, (53039/500000)⟩, ⟨areaIndex (5,6,7), true, (115613/1000000)⟩, ⟨areaIndex (6,7,9), true, (108377/1000000)⟩, ⟨areaIndex (4,5,6), true, (21763/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [338, 43, 382, 390, 24, 20], ⟨areaIndex (0,1,6), true, (135427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [339, 44, 383, 391, 350, 14], ⟨areaIndex (2,4,6), false, (106377/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [340, 45, 384, 392, 344, 369, 57], ⟨areaIndex (3,1,6), false, (13769/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [341, 46, 385, 393, 28, 326], ⟨areaIndex (4,1,6), false, (538833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [342, 47, 386, 394, 26, 325], ⟨areaIndex (4,6,9), false, (69719/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [342, 37, 20, 392, 35, 383, 382], ⟨areaIndex (2,4,7), true, (64681/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [343, 38, 21, 393, 396, 13, 23], ⟨areaIndex (4,6,7), true, (84899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [340, 55, 389, 6, 408, 64, 386], ⟨areaIndex (2,3,6), true, (21747/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,3,6), true, (21747/200000)⟩, ⟨areaIndex (4,6,7), true, (84899/500000)⟩, ⟨areaIndex (2,4,7), true, (64681/200000)⟩, ⟨areaIndex (4,6,9), false, (69719/125000)⟩, ⟨areaIndex (4,1,6), false, (538833/1000000)⟩, ⟨areaIndex (3,1,6), false, (13769/50000)⟩, ⟨areaIndex (2,4,6), false, (106377/250000)⟩, ⟨areaIndex (0,1,6), true, (135427/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [334, 42, 377, 2, 380, 25, 12], ⟨areaIndex (1,6,7), true, (66123/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 0, 2, 367, 368, 365, 74], ⟨areaIndex (5,7,9), true, (138973/1000000)⟩⟩, ⟨.polynomial 0, [12, 400, 60], ⟨areaIndex (0,2,4), true, (244543/500000)⟩⟩, ⟨.polynomial 73, [13, 11, 50], ⟨areaIndex (0,2,5), true, (253733/500000)⟩⟩, ⟨.polynomial 47, [14, 11, 384], ⟨areaIndex (0,2,1), true, (326667/1000000)⟩⟩, ⟨.polynomial 48, [15, 396, 24], ⟨areaIndex (0,2,7), true, (162127/500000)⟩⟩, ⟨.polynomial 1, [15, 404, 23], ⟨areaIndex (0,3,4), true, (12329/20000)⟩⟩, ⟨.polynomial 49, [16, 14, 64], ⟨areaIndex (0,3,1), true, (88611/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,1), true, (88611/200000)⟩, ⟨areaIndex (0,3,4), true, (12329/20000)⟩, ⟨areaIndex (0,2,7), true, (162127/500000)⟩, ⟨areaIndex (0,2,1), true, (326667/1000000)⟩, ⟨areaIndex (0,2,5), true, (253733/500000)⟩, ⟨areaIndex (0,2,4), true, (244543/500000)⟩, ⟨areaIndex (5,7,9), true, (138973/1000000)⟩, ⟨areaIndex (1,6,7), true, (66123/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 50, [17, 399, 61], ⟨areaIndex (0,3,7), true, (212569/500000)⟩⟩, ⟨.polynomial 51, [78, 32, 375], ⟨areaIndex (0,4,1), true, (46441/100000)⟩⟩, ⟨.polynomial 52, [405, 33, 50], ⟨areaIndex (0,5,1), true, (97897/250000)⟩⟩, ⟨.polynomial 3, [19, 401, 60], ⟨areaIndex (0,5,8), true, (306969/500000)⟩⟩, ⟨.polynomial 53, [19, 402, 68], ⟨areaIndex (0,1,8), true, (119837/250000)⟩⟩, ⟨.polynomial 86, [379, 35, 373], ⟨areaIndex (4,1,8), true, (90419/200000)⟩⟩, ⟨.polynomial 56, [27, 12, 28], ⟨areaIndex (5,6,9), true, (362963/1000000)⟩⟩, ⟨.polynomial 5, [12, 405, 56, 413, 361], ⟨areaIndex (0,2,6), true, (49287/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,2,6), true, (49287/500000)⟩, ⟨areaIndex (5,6,9), true, (362963/1000000)⟩, ⟨areaIndex (4,1,8), true, (90419/200000)⟩, ⟨areaIndex (0,1,8), true, (119837/250000)⟩, ⟨areaIndex (0,5,8), true, (306969/500000)⟩, ⟨areaIndex (0,5,1), true, (97897/250000)⟩, ⟨areaIndex (0,4,1), true, (46441/100000)⟩, ⟨areaIndex (0,3,7), true, (212569/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 6, [9, 406, 75, 414, 362], ⟨areaIndex (0,3,6), true, (116389/1000000)⟩⟩, ⟨.polynomial 7, [417, 407, 415, 5, 363], ⟨areaIndex (0,5,6), true, (119581/1000000)⟩⟩, ⟨.polynomial 74, [418, 45, 49, 413, 362], ⟨areaIndex (0,4,7), true, (185153/1000000)⟩⟩, ⟨.polynomial 57, [9, 409, 417, 6, 365], ⟨areaIndex (0,1,6), true, (136379/1000000)⟩⟩, ⟨.polynomial 91, [429, 66, 16, 407, 55], ⟨areaIndex (2,3,5), true, (177871/1000000)⟩⟩, ⟨.polynomial 75, [5, 45, 15, 401, 376], ⟨areaIndex (2,6,7), true, (67629/500000)⟩⟩, ⟨.polynomial 10, [86, 402, 22, 407, 28], ⟨areaIndex (2,3,1), true, (8363/40000)⟩⟩, ⟨.polynomial 87, [0, 44, 410, 408, 75], ⟨areaIndex (2,3,4), true, (187401/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,3,4), true, (187401/1000000)⟩, ⟨areaIndex (2,3,1), true, (8363/40000)⟩, ⟨areaIndex (2,6,7), true, (67629/500000)⟩, ⟨areaIndex (2,3,5), true, (177871/1000000)⟩, ⟨areaIndex (0,1,6), true, (136379/1000000)⟩, ⟨areaIndex (0,4,7), true, (185153/1000000)⟩, ⟨areaIndex (0,5,6), true, (119581/1000000)⟩, ⟨areaIndex (0,3,6), true, (116389/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 13, [1, 397, 411, 399, 44], ⟨areaIndex (3,1,8), true, (54441/250000)⟩⟩, ⟨.polynomial 76, [20, 85, 417, 410, 58], ⟨areaIndex (2,1,9), true, (19/125)⟩⟩, ⟨.polynomial 59, [18, 390, 418, 398, 371], ⟨areaIndex (3,1,9), true, (44457/250000)⟩⟩, ⟨.polynomial 15, [412, 391, 1, 397, 360], ⟨areaIndex (4,1,9), true, (6333/62500)⟩⟩, ⟨.polynomial 77, [69, 401, 59, 415, 363], ⟨areaIndex (0,3,8), true, (48261/250000)⟩⟩, ⟨.polynomial 79, [6, 427, 409, 22, 29, 19, 386], ⟨areaIndex (3,1,6), true, (39429/200000)⟩⟩, ⟨.polynomial 80, [0, 61, 46, 20, 5, 428, 381], ⟨areaIndex (1,6,8), true, (129893/500000)⟩⟩, ⟨.polynomial 22, [24, 411, 429, 8, 14, 416, 386], ⟨areaIndex (3,4,6), true, (414609/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,4,6), true, (414609/1000000)⟩, ⟨areaIndex (1,6,8), true, (129893/500000)⟩, ⟨areaIndex (3,1,6), true, (39429/200000)⟩, ⟨areaIndex (0,3,8), true, (48261/250000)⟩, ⟨areaIndex (4,1,9), true, (6333/62500)⟩, ⟨areaIndex (3,1,9), true, (44457/250000)⟩, ⟨areaIndex (2,1,9), true, (19/125)⟩, ⟨areaIndex (3,1,8), true, (54441/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 81, [405, 27, 63, 9, 3, 417, 383], ⟨areaIndex (2,1,8), true, (71389/200000)⟩⟩, ⟨.polynomial 63, [16, 57, 424, 10, 24, 413, 388], ⟨areaIndex (3,6,7), true, (111281/500000)⟩⟩, ⟨.polynomial 23, [358, 389, 424, 419, 65, 414, 432], ⟨areaIndex (2,1,8), false, (290693/500000)⟩⟩, ⟨.polynomial 23, [433, 2, 425, 420, 66, 415, 390], ⟨areaIndex (4,6,8), true, (2509/6250)⟩⟩, ⟨.polynomial 24, [18, 3, 426, 417, 24, 416, 391], ⟨areaIndex (5,6,8), true, (409579/1000000)⟩⟩, ⟨.polynomial 25, [428, 4, 64, 417, 427, 61, 392], ⟨areaIndex (6,7,8), true, (9903/40000)⟩⟩, ⟨.polynomial 92, [31, 418, 413, 22, 28, 38, 388], ⟨areaIndex (2,4,6), true, (76261/250000)⟩⟩, ⟨.polynomial 64, [442, 419, 411, 23, 28, 39, 389], ⟨areaIndex (2,5,6), true, (36821/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,5,6), true, (36821/125000)⟩, ⟨areaIndex (2,4,6), true, (76261/250000)⟩, ⟨areaIndex (6,7,8), true, (9903/40000)⟩, ⟨areaIndex (5,6,8), true, (409579/1000000)⟩, ⟨areaIndex (4,6,8), true, (2509/6250)⟩, ⟨areaIndex (2,1,8), false, (290693/500000)⟩, ⟨areaIndex (3,6,7), true, (111281/500000)⟩, ⟨areaIndex (2,1,8), true, (71389/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 88, [416, 81, 440, 427, 443, 61, 391], ⟨areaIndex (2,5,8), true, (253269/1000000)⟩⟩, ⟨.polynomial 26, [37, 407, 436, 426, 35, 411, 74], ⟨areaIndex (2,5,7), true, (246917/1000000)⟩⟩, ⟨.polynomial 89, [437, 28, 69, 412, 30, 408, 75], ⟨areaIndex (5,7,8), true, (127121/500000)⟩⟩, ⟨.polynomial 90, [438, 7, 0, 441, 70, 58, 387], ⟨areaIndex (4,6,7), true, (6889/40000)⟩⟩, ⟨.polynomial 66, [410, 29, 403, 59, 16, 57, 372], ⟨areaIndex (4,7,9), true, (29463/250000)⟩⟩, ⟨.polynomial 82, [454, 14, 432, 25, 16, 425, 50], ⟨areaIndex (0,2,8), true, (24873/125000)⟩⟩, ⟨.polynomial 68, [61, 405, 31, 412, 413, 45, 49], ⟨areaIndex (5,1,7), true, (111601/1000000)⟩⟩, ⟨.polynomial 28, [43, 406, 36, 424, 42, 45, 380], ⟨areaIndex (0,7,9), true, (157633/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,7,9), true, (157633/1000000)⟩, ⟨areaIndex (5,1,7), true, (111601/1000000)⟩, ⟨areaIndex (0,2,8), true, (24873/125000)⟩, ⟨areaIndex (4,7,9), true, (29463/250000)⟩, ⟨areaIndex (4,6,7), true, (6889/40000)⟩, ⟨areaIndex (5,7,8), true, (127121/500000)⟩, ⟨areaIndex (2,5,7), true, (246917/1000000)⟩, ⟨areaIndex (2,5,8), true, (253269/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 29, [32, 446, 9], ⟨areaIndex (0,2,4), true, (248309/500000)⟩⟩, ⟨.polynomial 84, [33, 29, 429], ⟨areaIndex (0,2,1), true, (327953/1000000)⟩⟩, ⟨.polynomial 84, [405, 30, 430], ⟨areaIndex (0,2,6), false, (142507/1000000)⟩⟩, ⟨.polynomial 30, [35, 442, 29], ⟨areaIndex (0,2,7), true, (20427/62500)⟩⟩, ⟨.polynomial 85, [1, 442, 70], ⟨areaIndex (0,2,8), false, (190143/500000)⟩⟩, ⟨.polynomial 31, [36, 451, 21], ⟨areaIndex (0,3,4), true, (311999/500000)⟩⟩, ⟨.polynomial 32, [452, 397, 58], ⟨areaIndex (0,4,1), false, (124057/200000)⟩⟩, ⟨.polynomial 33, [36, 78, 421], ⟨areaIndex (0,4,1), true, (116821/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,4,1), true, (116821/250000)⟩, ⟨areaIndex (0,4,1), false, (124057/200000)⟩, ⟨areaIndex (0,3,4), true, (311999/500000)⟩, ⟨areaIndex (0,2,8), false, (190143/500000)⟩, ⟨areaIndex (0,2,7), true, (20427/62500)⟩, ⟨areaIndex (0,2,6), false, (142507/1000000)⟩, ⟨areaIndex (0,2,1), true, (327953/1000000)⟩, ⟨areaIndex (0,2,4), true, (248309/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [454, 446, 20], ⟨areaIndex (0,4,8), true, (7343/12500)⟩⟩, ⟨.polynomial 35, [455, 397, 60], ⟨areaIndex (0,4,9), false, (165343/250000)⟩⟩, ⟨.polynomial 36, [40, 448, 21], ⟨areaIndex (0,5,8), true, (7777/12500)⟩⟩, ⟨.polynomial 37, [39, 449, 28], ⟨areaIndex (0,1,8), true, (97833/200000)⟩⟩, ⟨.polynomial 38, [451, 450, 22], ⟨areaIndex (0,7,8), true, (17343/40000)⟩⟩, ⟨.polynomial 70, [398, 441, 66], ⟨areaIndex (2,3,1), false, (45747/125000)⟩⟩, ⟨.polynomial 40, [428, 18, 61], ⟨areaIndex (4,1,6), true, (397471/1000000)⟩⟩, ⟨.polynomial 43, [11, 418], ⟨areaIndex (2,1,7), true, (10401/50000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,1,7), true, (10401/50000)⟩, ⟨areaIndex (4,1,6), true, (397471/1000000)⟩, ⟨areaIndex (2,3,1), false, (45747/125000)⟩, ⟨areaIndex (0,7,8), true, (17343/40000)⟩, ⟨areaIndex (0,1,8), true, (97833/200000)⟩, ⟨areaIndex (0,5,8), true, (7777/12500)⟩, ⟨areaIndex (0,4,9), false, (165343/250000)⟩, ⟨areaIndex (0,4,8), true, (7343/12500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [14, 417], ⟨areaIndex (0,1,7), true, (96069/500000)⟩⟩, ⟨.polynomial 45, [8, 76], ⟨areaIndex (4,7,8), true, (67141/250000)⟩⟩, ⟨.polynomial 71, [30, 72], ⟨areaIndex (2,4,8), true, (7327/31250)⟩⟩, ⟨.polynomial 72, [5], ⟨areaIndex (2,3,4), false, (45747/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,3, true⟩, [423, 448, 48, 52, 426, 6], ⟨areaIndex (2,3,6), false, (2826/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [424, 449, 49, 53, 17, 5], ⟨areaIndex (2,6,7), true, (17109/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [425, 450, 50, 54, 17, 35], ⟨areaIndex (2,6,8), false, (4967/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [426, 451, 51, 55, 17, 47, 446], ⟨areaIndex (3,4,6), true, (41879/100000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,4,6), true, (41879/100000)⟩, ⟨areaIndex (2,6,8), false, (4967/15625)⟩, ⟨areaIndex (2,6,7), true, (17109/125000)⟩, ⟨areaIndex (2,3,6), false, (2826/15625)⟩, ⟨areaIndex (2,3,4), false, (45747/125000)⟩, ⟨areaIndex (2,4,8), true, (7327/31250)⟩, ⟨areaIndex (4,7,8), true, (67141/250000)⟩, ⟨areaIndex (0,1,7), true, (96069/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [427, 452, 52, 56, 475, 51, 444], ⟨areaIndex (3,5,6), true, (83543/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [428, 453, 53, 57, 44, 460, 48], ⟨areaIndex (3,6,8), true, (151089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [429, 454, 54, 58, 474, 460, 444], ⟨areaIndex (4,5,6), true, (5457/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [430, 455, 55, 59, 27, 452, 434], ⟨areaIndex (6,7,9), true, (109163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [425, 42, 467, 59, 468, 49, 435], ⟨areaIndex (1,6,9), true, (2661/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [22, 443, 12, 58, 423, 418], ⟨areaIndex (0,7,8), false, (138669/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [424, 42, 468, 476, 29, 32], ⟨areaIndex (0,2,6), true, (100519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [425, 43, 469, 477, 25, 50], ⟨areaIndex (0,3,6), true, (29517/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,6), true, (29517/250000)⟩, ⟨areaIndex (0,2,6), true, (100519/1000000)⟩, ⟨areaIndex (0,7,8), false, (138669/250000)⟩, ⟨areaIndex (1,6,9), true, (2661/25000)⟩, ⟨areaIndex (6,7,9), true, (109163/1000000)⟩, ⟨areaIndex (4,5,6), true, (5457/31250)⟩, ⟨areaIndex (3,6,8), true, (151089/1000000)⟩, ⟨areaIndex (3,5,6), true, (83543/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [426, 44, 470, 478, 480, 21], ⟨areaIndex (0,5,6), true, (120769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [427, 45, 471, 479, 25, 21], ⟨areaIndex (0,1,6), true, (138213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [428, 46, 472, 480, 439, 15], ⟨areaIndex (2,4,6), false, (425111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [429, 47, 473, 481, 433, 458, 58], ⟨areaIndex (3,1,6), false, (27513/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [430, 48, 474, 482, 29, 415], ⟨areaIndex (4,1,6), false, (536557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [431, 49, 475, 483, 27, 414], ⟨areaIndex (4,6,9), false, (553343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [432, 50, 476, 484, 481, 454, 43], ⟨areaIndex (5,6,7), true, (1163/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [432, 40, 22, 482, 38, 473, 472], ⟨areaIndex (2,4,7), true, (163251/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,4,7), true, (163251/500000)⟩, ⟨areaIndex (5,6,7), true, (1163/10000)⟩, ⟨areaIndex (4,6,9), false, (553343/1000000)⟩, ⟨areaIndex (4,1,6), false, (536557/1000000)⟩, ⟨areaIndex (3,1,6), false, (27513/100000)⟩, ⟨areaIndex (2,4,6), false, (425111/1000000)⟩, ⟨areaIndex (0,1,6), true, (138213/1000000)⟩, ⟨areaIndex (0,5,6), true, (120769/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [429, 57, 478, 6, 497, 65, 475], ⟨areaIndex (2,3,6), true, (54707/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [423, 44, 466, 1, 469, 26, 12], ⟨areaIndex (1,6,7), true, (33237/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 0, 46, 456, 457, 454, 75], ⟨areaIndex (5,7,9), true, (139791/1000000)⟩⟩, ⟨.polynomial 0, [12, 489, 52], ⟨areaIndex (0,2,4), true, (498563/1000000)⟩⟩, ⟨.polynomial 73, [13, 11, 52], ⟨areaIndex (0,2,5), true, (32241/62500)⟩⟩, ⟨.polynomial 47, [14, 11, 473], ⟨areaIndex (0,2,1), true, (82933/250000)⟩⟩, ⟨.polynomial 48, [15, 485, 24], ⟨areaIndex (0,2,7), true, (330391/1000000)⟩⟩, ⟨.polynomial 1, [15, 493, 23], ⟨areaIndex (0,3,4), true, (314929/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,3,4), true, (314929/500000)⟩, ⟨areaIndex (0,2,7), true, (330391/1000000)⟩, ⟨areaIndex (0,2,1), true, (82933/250000)⟩, ⟨areaIndex (0,2,5), true, (32241/62500)⟩, ⟨areaIndex (0,2,4), true, (498563/1000000)⟩, ⟨areaIndex (5,7,9), true, (139791/1000000)⟩, ⟨areaIndex (1,6,7), true, (33237/250000)⟩, ⟨areaIndex (2,3,6), true, (54707/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 93, [16, 15, 23], ⟨areaIndex (0,3,5), true, (82069/125000)⟩⟩, ⟨.polynomial 49, [17, 15, 67], ⟨areaIndex (0,3,1), true, (226713/500000)⟩⟩, ⟨.polynomial 50, [18, 489, 64], ⟨areaIndex (0,3,7), true, (43363/100000)⟩⟩, ⟨.polynomial 51, [80, 34, 465], ⟨areaIndex (0,4,1), true, (470291/1000000)⟩⟩, ⟨.polynomial 52, [495, 35, 53], ⟨areaIndex (0,5,1), true, (396739/1000000)⟩⟩, ⟨.polynomial 3, [20, 491, 64], ⟨areaIndex (0,5,8), true, (155837/250000)⟩⟩, ⟨.polynomial 53, [20, 492, 71], ⟨areaIndex (0,1,8), true, (490999/1000000)⟩⟩, ⟨.polynomial 94, [61, 39, 56], ⟨areaIndex (2,5,1), true, (283269/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,5,1), true, (283269/500000)⟩, ⟨areaIndex (0,1,8), true, (490999/1000000)⟩, ⟨areaIndex (0,5,8), true, (155837/250000)⟩, ⟨areaIndex (0,5,1), true, (396739/1000000)⟩, ⟨areaIndex (0,4,1), true, (470291/1000000)⟩, ⟨areaIndex (0,3,7), true, (43363/100000)⟩, ⟨areaIndex (0,3,1), true, (226713/500000)⟩, ⟨areaIndex (0,3,5), true, (82069/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 86, [470, 38, 464], ⟨areaIndex (4,1,8), true, (113641/250000)⟩⟩, ⟨.polynomial 56, [18, 14, 29], ⟨areaIndex (5,6,9), true, (182627/500000)⟩⟩, ⟨.polynomial 5, [14, 496, 60, 504, 452], ⟨areaIndex (0,2,6), true, (63/625)⟩⟩, ⟨.polynomial 6, [11, 497, 78, 505, 453], ⟨areaIndex (0,3,6), true, (59457/500000)⟩⟩, ⟨.polynomial 7, [508, 498, 506, 6, 454], ⟨areaIndex (0,5,6), true, (120941/1000000)⟩⟩, ⟨.polynomial 74, [509, 48, 52, 504, 453], ⟨areaIndex (0,4,7), true, (9349/50000)⟩⟩, ⟨.polynomial 57, [10, 500, 508, 7, 456], ⟨areaIndex (0,1,6), true, (138913/1000000)⟩⟩, ⟨.polynomial 91, [520, 70, 18, 498, 58], ⟨areaIndex (2,3,5), true, (188091/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,5), true, (188091/1000000)⟩, ⟨areaIndex (0,1,6), true, (138913/1000000)⟩, ⟨areaIndex (0,4,7), true, (9349/50000)⟩, ⟨areaIndex (0,5,6), true, (120941/1000000)⟩, ⟨areaIndex (0,3,6), true, (59457/500000)⟩, ⟨areaIndex (0,2,6), true, (63/625)⟩, ⟨areaIndex (5,6,9), true, (182627/500000)⟩, ⟨areaIndex (4,1,8), true, (113641/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 75, [5, 48, 17, 492, 467], ⟨areaIndex (2,6,7), true, (139007/1000000)⟩⟩, ⟨.polynomial 10, [89, 493, 24, 498, 30], ⟨areaIndex (2,3,1), true, (42437/200000)⟩⟩, ⟨.polynomial 87, [0, 47, 501, 499, 79], ⟨areaIndex (2,3,4), true, (38393/200000)⟩⟩, ⟨.polynomial 13, [1, 488, 502, 490, 47], ⟨areaIndex (3,1,8), true, (109349/500000)⟩⟩, ⟨.polynomial 76, [22, 88, 508, 501, 61], ⟨areaIndex (2,1,9), true, (153913/1000000)⟩⟩, ⟨.polynomial 59, [19, 481, 509, 489, 462], ⟨areaIndex (3,1,9), true, (179541/1000000)⟩⟩, ⟨.polynomial 15, [503, 482, 1, 488, 451], ⟨areaIndex (4,1,9), true, (25413/250000)⟩⟩, ⟨.polynomial 77, [73, 492, 62, 506, 454], ⟨areaIndex (0,3,8), true, (195573/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,3,8), true, (195573/1000000)⟩, ⟨areaIndex (4,1,9), true, (25413/250000)⟩, ⟨areaIndex (3,1,9), true, (179541/1000000)⟩, ⟨areaIndex (2,1,9), true, (153913/1000000)⟩, ⟨areaIndex (3,1,8), true, (109349/500000)⟩, ⟨areaIndex (2,3,4), true, (38393/200000)⟩, ⟨areaIndex (2,3,1), true, (42437/200000)⟩, ⟨areaIndex (2,6,7), true, (139007/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 79, [6, 518, 500, 24, 31, 20, 477], ⟨areaIndex (3,1,6), true, (20101/100000)⟩⟩, ⟨.polynomial 80, [0, 64, 47, 21, 5, 519, 472], ⟨areaIndex (1,6,8), true, (53273/200000)⟩⟩, ⟨.polynomial 22, [26, 502, 520, 8, 14, 507, 477], ⟨areaIndex (3,4,6), true, (84651/200000)⟩⟩, ⟨.polynomial 81, [496, 29, 66, 9, 3, 508, 474], ⟨areaIndex (2,1,8), true, (181567/500000)⟩⟩, ⟨.polynomial 63, [16, 60, 515, 10, 25, 504, 479], ⟨areaIndex (3,6,7), true, (11401/50000)⟩⟩, ⟨.polynomial 23, [449, 480, 515, 510, 68, 505, 523], ⟨areaIndex (2,1,8), false, (577143/1000000)⟩⟩, ⟨.polynomial 23, [524, 2, 516, 511, 69, 506, 481], ⟨areaIndex (4,6,8), true, (404049/1000000)⟩⟩, ⟨.polynomial 24, [18, 3, 517, 23, 25, 507, 482], ⟨areaIndex (5,6,8), true, (207829/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,6,8), true, (207829/500000)⟩, ⟨areaIndex (4,6,8), true, (404049/1000000)⟩, ⟨areaIndex (2,1,8), false, (577143/1000000)⟩, ⟨areaIndex (3,6,7), true, (11401/50000)⟩, ⟨areaIndex (2,1,8), true, (181567/500000)⟩, ⟨areaIndex (3,4,6), true, (84651/200000)⟩, ⟨areaIndex (1,6,8), true, (53273/200000)⟩, ⟨areaIndex (3,1,6), true, (20101/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 25, [519, 4, 67, 508, 518, 64, 483], ⟨areaIndex (6,7,8), true, (251259/1000000)⟩⟩, ⟨.polynomial 92, [33, 509, 504, 22, 29, 40, 479], ⟨areaIndex (2,4,6), true, (12461/40000)⟩⟩, ⟨.polynomial 64, [33, 510, 502, 23, 29, 41, 480], ⟨areaIndex (2,5,6), true, (298969/1000000)⟩⟩, ⟨.polynomial 88, [507, 85, 531, 518, 34, 64, 482], ⟨areaIndex (2,5,8), true, (257401/1000000)⟩⟩, ⟨.polynomial 26, [39, 498, 527, 517, 37, 502, 77], ⟨areaIndex (2,5,7), true, (125453/500000)⟩⟩, ⟨.polynomial 89, [528, 28, 72, 503, 31, 499, 78], ⟨areaIndex (5,7,8), true, (129257/500000)⟩⟩, ⟨.polynomial 90, [529, 7, 0, 532, 73, 59, 478], ⟨areaIndex (4,6,7), true, (43601/250000)⟩⟩, ⟨.polynomial 66, [501, 29, 494, 60, 16, 48, 463], ⟨areaIndex (4,7,9), true, (118557/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (4,7,9), true, (118557/1000000)⟩, ⟨areaIndex (4,6,7), true, (43601/250000)⟩, ⟨areaIndex (5,7,8), true, (129257/500000)⟩, ⟨areaIndex (2,5,7), true, (125453/500000)⟩, ⟨areaIndex (2,5,8), true, (257401/1000000)⟩, ⟨areaIndex (2,5,6), true, (298969/1000000)⟩, ⟨areaIndex (2,4,6), true, (12461/40000)⟩, ⟨areaIndex (6,7,8), true, (251259/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 82, [545, 14, 523, 25, 16, 516, 52], ⟨areaIndex (0,2,8), true, (2031/10000)⟩⟩, ⟨.polynomial 68, [62, 496, 31, 503, 504, 47, 51], ⟨areaIndex (5,1,7), true, (113081/1000000)⟩⟩, ⟨.polynomial 28, [45, 497, 37, 515, 44, 47, 471], ⟨areaIndex (0,7,9), true, (40091/250000)⟩⟩, ⟨.polynomial 29, [32, 537, 9], ⟨areaIndex (0,2,4), true, (20213/40000)⟩⟩, ⟨.polynomial 84, [33, 29, 520], ⟨areaIndex (0,2,1), true, (332713/1000000)⟩⟩, ⟨.polynomial 84, [496, 30, 521], ⟨areaIndex (0,2,6), false, (139973/1000000)⟩⟩, ⟨.polynomial 30, [35, 533, 29], ⟨areaIndex (0,2,7), true, (332807/1000000)⟩⟩, ⟨.polynomial 85, [1, 533, 72], ⟨areaIndex (0,2,8), false, (364861/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,2,8), false, (364861/1000000)⟩, ⟨areaIndex (0,2,7), true, (332807/1000000)⟩, ⟨areaIndex (0,2,6), false, (139973/1000000)⟩, ⟨areaIndex (0,2,1), true, (332713/1000000)⟩, ⟨areaIndex (0,2,4), true, (20213/40000)⟩, ⟨areaIndex (0,7,9), true, (40091/250000)⟩, ⟨areaIndex (5,1,7), true, (113081/1000000)⟩, ⟨areaIndex (0,2,8), true, (2031/10000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 31, [36, 542, 21], ⟨areaIndex (0,3,4), true, (635169/1000000)⟩⟩, ⟨.polynomial 95, [37, 36, 72], ⟨areaIndex (0,3,5), true, (65757/100000)⟩⟩, ⟨.polynomial 32, [544, 489, 61], ⟨areaIndex (0,4,1), false, (618009/1000000)⟩⟩, ⟨.polynomial 33, [37, 82, 513], ⟨areaIndex (0,4,1), true, (236059/500000)⟩⟩, ⟨.polynomial 34, [546, 538, 21], ⟨areaIndex (0,4,8), true, (590049/1000000)⟩⟩, ⟨.polynomial 35, [547, 489, 63], ⟨areaIndex (0,4,9), false, (656963/1000000)⟩⟩, ⟨.polynomial 36, [41, 540, 22], ⟨areaIndex (0,5,8), true, (629599/1000000)⟩⟩, ⟨.polynomial 37, [40, 541, 29], ⟨areaIndex (0,1,8), true, (249139/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,1,8), true, (249139/500000)⟩, ⟨areaIndex (0,5,8), true, (629599/1000000)⟩, ⟨areaIndex (0,4,9), false, (656963/1000000)⟩, ⟨areaIndex (0,4,8), true, (590049/1000000)⟩, ⟨areaIndex (0,4,1), true, (236059/500000)⟩, ⟨areaIndex (0,4,1), false, (618009/1000000)⟩, ⟨areaIndex (0,3,5), true, (65757/100000)⟩, ⟨areaIndex (0,3,4), true, (635169/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 38, [543, 542, 23], ⟨areaIndex (0,7,8), true, (437259/1000000)⟩⟩, ⟨.polynomial 70, [84, 533, 69], ⟨areaIndex (2,3,1), false, (181497/500000)⟩⟩, ⟨.polynomial 40, [520, 19, 64], ⟨areaIndex (4,1,6), true, (12511/31250)⟩⟩, ⟨.polynomial 43, [12, 510], ⟨areaIndex (2,1,7), true, (211823/1000000)⟩⟩, ⟨.polynomial 44, [15, 509], ⟨areaIndex (0,1,7), true, (194927/1000000)⟩⟩, ⟨.polynomial 45, [8, 79], ⟨areaIndex (4,7,8), true, (270121/1000000)⟩⟩, ⟨.polynomial 71, [31, 75], ⟨areaIndex (2,4,8), true, (47229/200000)⟩⟩, ⟨.polynomial 72, [5], ⟨areaIndex (2,3,4), false, (181497/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,3,4), false, (181497/500000)⟩, ⟨areaIndex (2,4,8), true, (47229/200000)⟩, ⟨areaIndex (4,7,8), true, (270121/1000000)⟩, ⟨areaIndex (0,1,7), true, (194927/1000000)⟩, ⟨areaIndex (2,1,7), true, (211823/1000000)⟩, ⟨areaIndex (4,1,6), true, (12511/31250)⟩, ⟨areaIndex (2,3,1), false, (181497/500000)⟩, ⟨areaIndex (0,7,8), true, (437259/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,3, true⟩, [515, 540, 49, 53, 518, 6], ⟨areaIndex (2,3,6), false, (5539/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [516, 541, 50, 54, 18, 5], ⟨areaIndex (2,6,7), true, (70321/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [517, 542, 51, 55, 18, 36], ⟨areaIndex (2,6,8), false, (38559/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [518, 543, 52, 56, 18, 48, 538], ⟨areaIndex (3,4,6), true, (426529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [519, 544, 53, 57, 18, 52, 536], ⟨areaIndex (3,5,6), true, (426231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [520, 545, 54, 58, 45, 552, 49], ⟨areaIndex (3,6,8), true, (152721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [521, 546, 55, 59, 566, 552, 536], ⟨areaIndex (4,5,6), true, (34989/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [522, 547, 56, 60, 28, 544, 526], ⟨areaIndex (6,7,9), true, (54923/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (6,7,9), true, (54923/500000)⟩, ⟨areaIndex (4,5,6), true, (34989/200000)⟩, ⟨areaIndex (3,6,8), true, (152721/1000000)⟩, ⟨areaIndex (3,5,6), true, (426231/1000000)⟩, ⟨areaIndex (3,4,6), true, (426529/1000000)⟩, ⟨areaIndex (2,6,8), false, (38559/125000)⟩, ⟨areaIndex (2,6,7), true, (70321/500000)⟩, ⟨areaIndex (2,3,6), false, (5539/31250)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [517, 43, 559, 60, 560, 50, 527], ⟨areaIndex (1,6,9), true, (106711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [22, 535, 12, 59, 515, 510], ⟨areaIndex (0,7,8), false, (554233/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [516, 43, 560, 568, 30, 33], ⟨areaIndex (0,2,6), true, (25593/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [517, 44, 561, 569, 26, 51], ⟨areaIndex (0,3,6), true, (120047/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [518, 45, 562, 570, 572, 21], ⟨areaIndex (0,5,6), true, (30461/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [519, 46, 563, 571, 25, 21], ⟨areaIndex (0,1,6), true, (35057/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [520, 47, 564, 572, 531, 15], ⟨areaIndex (2,4,6), false, (106217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [521, 48, 565, 573, 525, 550, 59], ⟨areaIndex (3,1,6), false, (54999/200000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,1,6), false, (54999/200000)⟩, ⟨areaIndex (2,4,6), false, (106217/250000)⟩, ⟨areaIndex (0,1,6), true, (35057/250000)⟩, ⟨areaIndex (0,5,6), true, (30461/250000)⟩, ⟨areaIndex (0,3,6), true, (120047/1000000)⟩, ⟨areaIndex (0,2,6), true, (25593/250000)⟩, ⟨areaIndex (0,7,8), false, (554233/1000000)⟩, ⟨areaIndex (1,6,9), true, (106711/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [522, 49, 566, 574, 29, 507], ⟨areaIndex (4,1,6), false, (21401/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [523, 50, 567, 575, 27, 506], ⟨areaIndex (4,6,9), false, (8597/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [524, 51, 568, 576, 573, 546, 44], ⟨areaIndex (5,6,7), true, (116917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [524, 41, 22, 574, 39, 565, 564], ⟨areaIndex (2,4,7), true, (82267/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [521, 58, 570, 6, 589, 66, 567], ⟨areaIndex (2,3,6), true, (54927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [515, 45, 558, 1, 561, 26, 12], ⟨areaIndex (1,6,7), true, (66713/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 0, 47, 548, 549, 546, 76], ⟨areaIndex (5,7,9), true, (35081/250000)⟩⟩, ⟨.polynomial 0, [12, 581, 53], ⟨areaIndex (0,2,4), true, (506897/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,2,4), true, (506897/1000000)⟩, ⟨areaIndex (5,7,9), true, (35081/250000)⟩, ⟨areaIndex (1,6,7), true, (66713/500000)⟩, ⟨areaIndex (2,3,6), true, (54927/500000)⟩, ⟨areaIndex (2,4,7), true, (82267/250000)⟩, ⟨areaIndex (5,6,7), true, (116917/1000000)⟩, ⟨areaIndex (4,6,9), false, (8597/15625)⟩, ⟨areaIndex (4,1,6), false, (21401/40000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 73, [13, 11, 53], ⟨areaIndex (0,2,5), true, (104637/200000)⟩⟩, ⟨.polynomial 47, [14, 11, 565], ⟨areaIndex (0,2,1), true, (839/2500)⟩⟩, ⟨.polynomial 48, [15, 577, 24], ⟨areaIndex (0,2,7), true, (168007/500000)⟩⟩, ⟨.polynomial 1, [15, 585, 23], ⟨areaIndex (0,3,4), true, (79947/125000)⟩⟩, ⟨.polynomial 93, [16, 15, 23], ⟨areaIndex (0,3,5), true, (334061/500000)⟩⟩, ⟨.polynomial 49, [17, 15, 68], ⟨areaIndex (0,3,1), true, (92257/200000)⟩⟩, ⟨.polynomial 50, [18, 581, 65], ⟨areaIndex (0,3,7), true, (441067/1000000)⟩⟩, ⟨.polynomial 51, [81, 34, 557], ⟨areaIndex (0,4,1), true, (474907/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,4,1), true, (474907/1000000)⟩, ⟨areaIndex (0,3,7), true, (441067/1000000)⟩, ⟨areaIndex (0,3,1), true, (92257/200000)⟩, ⟨areaIndex (0,3,5), true, (334061/500000)⟩, ⟨areaIndex (0,3,4), true, (79947/125000)⟩, ⟨areaIndex (0,2,7), true, (168007/500000)⟩, ⟨areaIndex (0,2,1), true, (839/2500)⟩, ⟨areaIndex (0,2,5), true, (104637/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 52, [587, 35, 54], ⟨areaIndex (0,5,1), true, (25063/62500)⟩⟩, ⟨.polynomial 3, [20, 583, 65], ⟨areaIndex (0,5,8), true, (315251/500000)⟩⟩, ⟨.polynomial 53, [20, 584, 72], ⟨areaIndex (0,1,8), true, (499593/1000000)⟩⟩, ⟨.polynomial 94, [62, 39, 57], ⟨areaIndex (2,5,1), true, (57581/100000)⟩⟩, ⟨.polynomial 86, [562, 38, 556], ⟨areaIndex (4,1,8), true, (456121/1000000)⟩⟩, ⟨.polynomial 56, [18, 14, 29], ⟨areaIndex (5,6,9), true, (367087/1000000)⟩⟩, ⟨.polynomial 5, [14, 588, 61, 596, 544], ⟨areaIndex (0,2,6), true, (102599/1000000)⟩⟩, ⟨.polynomial 6, [11, 589, 79, 597, 545], ⟨areaIndex (0,3,6), true, (30171/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,3,6), true, (30171/250000)⟩, ⟨areaIndex (0,2,6), true, (102599/1000000)⟩, ⟨areaIndex (5,6,9), true, (367087/1000000)⟩, ⟨areaIndex (4,1,8), true, (456121/1000000)⟩, ⟨areaIndex (2,5,1), true, (57581/100000)⟩, ⟨areaIndex (0,1,8), true, (499593/1000000)⟩, ⟨areaIndex (0,5,8), true, (315251/500000)⟩, ⟨areaIndex (0,5,1), true, (25063/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 7, [600, 590, 598, 6, 546], ⟨areaIndex (0,5,6), true, (4879/40000)⟩⟩, ⟨.polynomial 74, [601, 48, 52, 596, 545], ⟨areaIndex (0,4,7), true, (188287/1000000)⟩⟩, ⟨.polynomial 57, [10, 592, 600, 7, 548], ⟨areaIndex (0,1,6), true, (140821/1000000)⟩⟩, ⟨.polynomial 91, [612, 71, 18, 590, 59], ⟨areaIndex (2,3,5), true, (49741/250000)⟩⟩, ⟨.polynomial 75, [5, 48, 17, 584, 559], ⟨areaIndex (2,6,7), true, (142469/1000000)⟩⟩, ⟨.polynomial 10, [90, 585, 24, 590, 30], ⟨areaIndex (2,3,1), true, (106997/500000)⟩⟩, ⟨.polynomial 87, [0, 47, 593, 591, 80], ⟨areaIndex (2,3,4), true, (38947/200000)⟩⟩, ⟨.polynomial 13, [1, 580, 594, 582, 47], ⟨areaIndex (3,1,8), true, (220959/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (3,1,8), true, (220959/1000000)⟩, ⟨areaIndex (2,3,4), true, (38947/200000)⟩, ⟨areaIndex (2,3,1), true, (106997/500000)⟩, ⟨areaIndex (2,6,7), true, (142469/1000000)⟩, ⟨areaIndex (2,3,5), true, (49741/250000)⟩, ⟨areaIndex (0,1,6), true, (140821/1000000)⟩, ⟨areaIndex (0,4,7), true, (188287/1000000)⟩, ⟨areaIndex (0,5,6), true, (4879/40000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 96, [22, 567, 600, 52, 550], ⟨areaIndex (2,1,9), true, (77701/500000)⟩⟩, ⟨.polynomial 59, [19, 573, 601, 581, 554], ⟨areaIndex (3,1,9), true, (180839/1000000)⟩⟩, ⟨.polynomial 15, [595, 574, 1, 580, 543], ⟨areaIndex (4,1,9), true, (6369/62500)⟩⟩, ⟨.polynomial 77, [74, 584, 62, 598, 546], ⟨areaIndex (0,3,8), true, (98623/500000)⟩⟩, ⟨.polynomial 79, [6, 610, 592, 24, 31, 20, 569], ⟨areaIndex (3,1,6), true, (3184/15625)⟩⟩, ⟨.polynomial 80, [0, 64, 47, 21, 5, 611, 564], ⟨areaIndex (1,6,8), true, (271247/1000000)⟩⟩, ⟨.polynomial 22, [26, 594, 612, 8, 14, 599, 569], ⟨areaIndex (3,4,6), true, (53663/125000)⟩⟩, ⟨.polynomial 81, [588, 29, 66, 9, 3, 600, 566], ⟨areaIndex (2,1,8), true, (367067/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,1,8), true, (367067/1000000)⟩, ⟨areaIndex (3,4,6), true, (53663/125000)⟩, ⟨areaIndex (1,6,8), true, (271247/1000000)⟩, ⟨areaIndex (3,1,6), true, (3184/15625)⟩, ⟨areaIndex (0,3,8), true, (98623/500000)⟩, ⟨areaIndex (4,1,9), true, (6369/62500)⟩, ⟨areaIndex (3,1,9), true, (180839/1000000)⟩, ⟨areaIndex (2,1,9), true, (77701/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 63, [16, 60, 607, 10, 25, 596, 571], ⟨areaIndex (3,6,7), true, (58139/250000)⟩⟩, ⟨.polynomial 23, [541, 572, 607, 602, 68, 597, 615], ⟨areaIndex (2,1,8), false, (287267/500000)⟩⟩, ⟨.polynomial 23, [616, 2, 608, 603, 69, 598, 573], ⟨areaIndex (4,6,8), true, (81137/200000)⟩⟩, ⟨.polynomial 24, [18, 3, 609, 23, 25, 599, 574], ⟨areaIndex (5,6,8), true, (84413/200000)⟩⟩, ⟨.polynomial 25, [611, 4, 67, 600, 610, 64, 575], ⟨areaIndex (6,7,8), true, (50823/200000)⟩⟩, ⟨.polynomial 92, [33, 601, 596, 22, 29, 40, 571], ⟨areaIndex (2,4,6), true, (31647/100000)⟩⟩, ⟨.polynomial 64, [33, 602, 594, 23, 29, 41, 572], ⟨areaIndex (2,5,6), true, (19003/62500)⟩⟩, ⟨.polynomial 88, [599, 86, 623, 610, 34, 64, 574], ⟨areaIndex (2,5,8), true, (263031/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,5,8), true, (263031/1000000)⟩, ⟨areaIndex (2,5,6), true, (19003/62500)⟩, ⟨areaIndex (2,4,6), true, (31647/100000)⟩, ⟨areaIndex (6,7,8), true, (50823/200000)⟩, ⟨areaIndex (5,6,8), true, (84413/200000)⟩, ⟨areaIndex (4,6,8), true, (81137/200000)⟩, ⟨areaIndex (2,1,8), false, (287267/500000)⟩, ⟨areaIndex (3,6,7), true, (58139/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 26, [39, 590, 619, 609, 37, 594, 77], ⟨areaIndex (2,5,7), true, (50839/200000)⟩⟩, ⟨.polynomial 89, [620, 28, 72, 595, 31, 591, 78], ⟨areaIndex (5,7,8), true, (65401/250000)⟩⟩, ⟨.polynomial 90, [621, 7, 0, 624, 73, 59, 570], ⟨areaIndex (4,6,7), true, (175957/1000000)⟩⟩, ⟨.polynomial 66, [593, 29, 586, 60, 16, 48, 555], ⟨areaIndex (4,7,9), true, (29779/250000)⟩⟩, ⟨.polynomial 82, [637, 14, 615, 25, 16, 608, 52], ⟨areaIndex (0,2,8), true, (103031/500000)⟩⟩, ⟨.polynomial 68, [62, 588, 31, 595, 596, 47, 51], ⟨areaIndex (5,1,7), true, (11417/100000)⟩⟩, ⟨.polynomial 28, [45, 589, 37, 607, 44, 47, 563], ⟨areaIndex (0,7,9), true, (162561/1000000)⟩⟩, ⟨.polynomial 29, [32, 629, 9], ⟨areaIndex (0,2,4), true, (512069/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,2,4), true, (512069/1000000)⟩, ⟨areaIndex (0,7,9), true, (162561/1000000)⟩, ⟨areaIndex (5,1,7), true, (11417/100000)⟩, ⟨areaIndex (0,2,8), true, (103031/500000)⟩, ⟨areaIndex (4,7,9), true, (29779/250000)⟩, ⟨areaIndex (4,6,7), true, (175957/1000000)⟩, ⟨areaIndex (5,7,8), true, (65401/250000)⟩, ⟨areaIndex (2,5,7), true, (50839/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 84, [33, 29, 612], ⟨areaIndex (0,2,1), true, (16821/50000)⟩⟩, ⟨.polynomial 84, [588, 30, 613], ⟨areaIndex (0,2,6), false, (27613/200000)⟩⟩, ⟨.polynomial 30, [35, 625, 29], ⟨areaIndex (0,2,7), true, (84517/250000)⟩⟩, ⟨.polynomial 85, [1, 625, 72], ⟨areaIndex (0,2,8), false, (353537/1000000)⟩⟩, ⟨.polynomial 31, [36, 634, 21], ⟨areaIndex (0,3,4), true, (160747/250000)⟩⟩, ⟨.polynomial 95, [37, 36, 72], ⟨areaIndex (0,3,5), true, (66889/100000)⟩⟩, ⟨.polynomial 32, [636, 581, 61], ⟨areaIndex (0,4,1), false, (616477/1000000)⟩⟩, ⟨.polynomial 33, [37, 82, 605], ⟨areaIndex (0,4,1), true, (238107/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,4,1), true, (238107/500000)⟩, ⟨areaIndex (0,4,1), false, (616477/1000000)⟩, ⟨areaIndex (0,3,5), true, (66889/100000)⟩, ⟨areaIndex (0,3,4), true, (160747/250000)⟩, ⟨areaIndex (0,2,8), false, (353537/1000000)⟩, ⟨areaIndex (0,2,7), true, (84517/250000)⟩, ⟨areaIndex (0,2,6), false, (27613/200000)⟩, ⟨areaIndex (0,2,1), true, (16821/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 34, [638, 630, 21], ⟨areaIndex (0,4,8), true, (118337/200000)⟩⟩, ⟨.polynomial 35, [639, 581, 63], ⟨areaIndex (0,4,9), false, (163457/250000)⟩⟩, ⟨.polynomial 36, [41, 632, 22], ⟨areaIndex (0,5,8), true, (7963/12500)⟩⟩, ⟨.polynomial 37, [40, 633, 29], ⟨areaIndex (0,1,8), true, (126267/250000)⟩⟩, ⟨.polynomial 38, [635, 634, 23], ⟨areaIndex (0,7,8), true, (88023/200000)⟩⟩, ⟨.polynomial 70, [84, 625, 69], ⟨areaIndex (2,3,1), false, (359243/1000000)⟩⟩, ⟨.polynomial 40, [612, 19, 64], ⟨areaIndex (4,1,6), true, (402383/1000000)⟩⟩, ⟨.polynomial 43, [12, 602], ⟨areaIndex (2,1,7), true, (53793/250000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,1,7), true, (53793/250000)⟩, ⟨areaIndex (4,1,6), true, (402383/1000000)⟩, ⟨areaIndex (2,3,1), false, (359243/1000000)⟩, ⟨areaIndex (0,7,8), true, (88023/200000)⟩, ⟨areaIndex (0,1,8), true, (126267/250000)⟩, ⟨areaIndex (0,5,8), true, (7963/12500)⟩, ⟨areaIndex (0,4,9), false, (163457/250000)⟩, ⟨areaIndex (0,4,8), true, (118337/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 44, [15, 601], ⟨areaIndex (0,1,7), true, (197099/1000000)⟩⟩, ⟨.polynomial 45, [8, 79], ⟨areaIndex (4,7,8), true, (135563/500000)⟩⟩, ⟨.polynomial 71, [31, 75], ⟨areaIndex (2,4,8), true, (237197/1000000)⟩⟩, ⟨.polynomial 72, [5], ⟨areaIndex (2,3,4), false, (359243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,3, true⟩, [607, 632, 49, 53, 610, 6], ⟨areaIndex (2,3,6), false, (173993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [608, 633, 50, 54, 18, 5], ⟨areaIndex (2,6,7), true, (71953/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [609, 634, 51, 55, 18, 36], ⟨areaIndex (2,6,8), false, (30171/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [610, 635, 52, 56, 18, 48, 630], ⟨areaIndex (3,4,6), true, (216003/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (3,4,6), true, (216003/500000)⟩, ⟨areaIndex (2,6,8), false, (30171/100000)⟩, ⟨areaIndex (2,6,7), true, (71953/500000)⟩, ⟨areaIndex (2,3,6), false, (173993/1000000)⟩, ⟨areaIndex (2,3,4), false, (359243/1000000)⟩, ⟨areaIndex (2,4,8), true, (237197/1000000)⟩, ⟨areaIndex (4,7,8), true, (135563/500000)⟩, ⟨areaIndex (0,1,7), true, (197099/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [611, 636, 53, 57, 18, 52, 628], ⟨areaIndex (3,5,6), true, (436371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [612, 637, 54, 58, 45, 644, 49], ⟨areaIndex (3,6,8), true, (38593/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [613, 638, 55, 59, 658, 644, 628], ⟨areaIndex (4,5,6), true, (87593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [614, 639, 56, 60, 28, 636, 618], ⟨areaIndex (6,7,9), true, (22079/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [609, 43, 651, 60, 652, 50, 619], ⟨areaIndex (1,6,9), true, (106917/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [22, 627, 12, 59, 607, 602], ⟨areaIndex (0,7,8), false, (553927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [608, 43, 652, 660, 30, 33], ⟨areaIndex (0,2,6), true, (51887/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [609, 44, 653, 661, 26, 51], ⟨areaIndex (0,3,6), true, (121419/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,3,6), true, (121419/1000000)⟩, ⟨areaIndex (0,2,6), true, (51887/500000)⟩, ⟨areaIndex (0,7,8), false, (553927/1000000)⟩, ⟨areaIndex (1,6,9), true, (106917/1000000)⟩, ⟨areaIndex (6,7,9), true, (22079/200000)⟩, ⟨areaIndex (4,5,6), true, (87593/500000)⟩, ⟨areaIndex (3,6,8), true, (38593/250000)⟩, ⟨areaIndex (3,5,6), true, (436371/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [610, 45, 654, 662, 664, 21], ⟨areaIndex (0,5,6), true, (122919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [611, 46, 655, 663, 25, 21], ⟨areaIndex (0,1,6), true, (141801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [612, 47, 656, 664, 623, 15], ⟨areaIndex (2,4,6), false, (106179/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [613, 48, 657, 665, 617, 642, 59], ⟨areaIndex (3,1,6), false, (68667/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [614, 49, 658, 666, 29, 599], ⟨areaIndex (4,1,6), false, (533989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [615, 50, 659, 667, 27, 598], ⟨areaIndex (4,6,9), false, (547979/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [616, 51, 660, 668, 665, 638, 44], ⟨areaIndex (5,6,7), true, (29341/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [616, 41, 22, 666, 39, 657, 656], ⟨areaIndex (2,4,7), true, (165527/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,4,7), true, (165527/500000)⟩, ⟨areaIndex (5,6,7), true, (29341/250000)⟩, ⟨areaIndex (4,6,9), false, (547979/1000000)⟩, ⟨areaIndex (4,1,6), false, (533989/1000000)⟩, ⟨areaIndex (3,1,6), false, (68667/250000)⟩, ⟨areaIndex (2,4,6), false, (106179/250000)⟩, ⟨areaIndex (0,1,6), true, (141801/1000000)⟩, ⟨areaIndex (0,5,6), true, (122919/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [613, 58, 662, 6, 681, 66, 659], ⟨areaIndex (2,3,6), true, (11011/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [607, 45, 650, 1, 653, 26, 12], ⟨areaIndex (1,6,7), true, (133773/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 0, 47, 640, 641, 638, 76], ⟨areaIndex (5,7,9), true, (28147/200000)⟩⟩, ⟨.polynomial 0, [12, 673, 53], ⟨areaIndex (0,2,4), true, (128311/250000)⟩⟩, ⟨.polynomial 73, [13, 11, 53], ⟨areaIndex (0,2,5), true, (530741/1000000)⟩⟩, ⟨.polynomial 47, [14, 11, 657], ⟨areaIndex (0,2,1), true, (13543/40000)⟩⟩, ⟨.polynomial 48, [15, 669, 24], ⟨areaIndex (0,2,7), true, (8517/25000)⟩⟩, ⟨.polynomial 1, [15, 677, 23], ⟨areaIndex (0,3,4), true, (25857/40000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,3,4), true, (25857/40000)⟩, ⟨areaIndex (0,2,7), true, (8517/25000)⟩, ⟨areaIndex (0,2,1), true, (13543/40000)⟩, ⟨areaIndex (0,2,5), true, (530741/1000000)⟩, ⟨areaIndex (0,2,4), true, (128311/250000)⟩, ⟨areaIndex (5,7,9), true, (28147/200000)⟩, ⟨areaIndex (1,6,7), true, (133773/1000000)⟩, ⟨areaIndex (2,3,6), true, (11011/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 51, [78, 31, 646], ⟨areaIndex (0,4,1), true, (239193/500000)⟩⟩, ⟨.polynomial 52, [676, 32, 51], ⟨areaIndex (0,5,1), true, (404269/1000000)⟩⟩, ⟨.polynomial 3, [17, 672, 62], ⟨areaIndex (0,5,8), true, (19937/31250)⟩⟩, ⟨.polynomial 53, [17, 673, 69], ⟨areaIndex (0,1,8), true, (7907/15625)⟩⟩, ⟨.polynomial 94, [59, 36, 54], ⟨areaIndex (2,5,1), true, (583537/1000000)⟩⟩, ⟨.polynomial 86, [651, 35, 645], ⟨areaIndex (4,1,8), true, (228563/500000)⟩⟩, ⟨.polynomial 56, [15, 11, 26], ⟨areaIndex (5,6,9), true, (184247/500000)⟩⟩, ⟨.polynomial 5, [11, 677, 58, 685, 633], ⟨areaIndex (0,2,6), true, (12993/125000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,2,6), true, (12993/125000)⟩, ⟨areaIndex (5,6,9), true, (184247/500000)⟩, ⟨areaIndex (4,1,8), true, (228563/500000)⟩, ⟨areaIndex (2,5,1), true, (583537/1000000)⟩, ⟨areaIndex (0,1,8), true, (7907/15625)⟩, ⟨areaIndex (0,5,8), true, (19937/31250)⟩, ⟨areaIndex (0,5,1), true, (404269/1000000)⟩, ⟨areaIndex (0,4,1), true, (239193/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 6, [8, 678, 76, 686, 634], ⟨areaIndex (0,3,6), true, (30479/250000)⟩⟩, ⟨.polynomial 7, [689, 679, 687, 6, 635], ⟨areaIndex (0,5,6), true, (7691/62500)⟩⟩, ⟨.polynomial 74, [690, 45, 49, 685, 634], ⟨areaIndex (0,4,7), true, (37851/200000)⟩⟩, ⟨.polynomial 57, [10, 681, 689, 7, 637], ⟨areaIndex (0,1,6), true, (142257/1000000)⟩⟩, ⟨.polynomial 8, [701, 41, 16, 679, 56], ⟨areaIndex (2,3,4), true, (197407/1000000)⟩⟩, ⟨.polynomial 91, [702, 69, 16, 680, 57], ⟨areaIndex (2,3,5), true, (104403/500000)⟩⟩, ⟨.polynomial 75, [6, 46, 15, 674, 649], ⟨areaIndex (2,6,7), true, (72669/500000)⟩⟩, ⟨.polynomial 10, [2, 675, 22, 680, 28], ⟨areaIndex (2,3,1), true, (215663/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,3,1), true, (215663/1000000)⟩, ⟨areaIndex (2,6,7), true, (72669/500000)⟩, ⟨areaIndex (2,3,5), true, (104403/500000)⟩, ⟨areaIndex (2,3,4), true, (197407/1000000)⟩, ⟨areaIndex (0,1,6), true, (142257/1000000)⟩, ⟨areaIndex (0,4,7), true, (37851/200000)⟩, ⟨areaIndex (0,5,6), true, (7691/62500)⟩, ⟨areaIndex (0,3,6), true, (30479/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 13, [0, 669, 683, 671, 44], ⟨areaIndex (3,1,8), true, (111849/500000)⟩⟩, ⟨.polynomial 96, [19, 656, 689, 49, 639], ⟨areaIndex (2,1,9), true, (157197/1000000)⟩⟩, ⟨.polynomial 15, [683, 662, 0, 668, 631], ⟨areaIndex (4,1,9), true, (1597/15625)⟩⟩, ⟨.polynomial 77, [70, 672, 58, 686, 634], ⟨areaIndex (0,3,8), true, (198389/1000000)⟩⟩, ⟨.polynomial 79, [4, 698, 680, 20, 27, 19, 657], ⟨areaIndex (3,1,6), true, (41157/200000)⟩⟩, ⟨.polynomial 80, [0, 60, 43, 20, 4, 699, 652], ⟨areaIndex (1,6,8), true, (137593/500000)⟩⟩, ⟨.polynomial 22, [22, 682, 700, 6, 13, 687, 657], ⟨areaIndex (3,4,6), true, (433637/1000000)⟩⟩, ⟨.polynomial 81, [676, 25, 62, 7, 3, 688, 654], ⟨areaIndex (2,1,8), true, (370087/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,1,8), true, (370087/1000000)⟩, ⟨areaIndex (3,4,6), true, (433637/1000000)⟩, ⟨areaIndex (1,6,8), true, (137593/500000)⟩, ⟨areaIndex (3,1,6), true, (41157/200000)⟩, ⟨areaIndex (0,3,8), true, (198389/1000000)⟩, ⟨areaIndex (4,1,9), true, (1597/15625)⟩, ⟨areaIndex (2,1,9), true, (157197/1000000)⟩, ⟨areaIndex (3,1,8), true, (111849/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 23, [628, 659, 694, 689, 63, 684, 702], ⟨areaIndex (2,1,8), false, (286449/500000)⟩⟩, ⟨.polynomial 23, [703, 1, 695, 690, 64, 685, 660], ⟨areaIndex (4,6,8), true, (406849/1000000)⟩⟩, ⟨.polynomial 24, [16, 2, 696, 21, 23, 686, 661], ⟨areaIndex (5,6,8), true, (85587/200000)⟩⟩, ⟨.polynomial 25, [698, 3, 62, 687, 697, 59, 662], ⟨areaIndex (6,7,8), true, (128211/500000)⟩⟩, ⟨.polynomial 92, [28, 688, 683, 20, 27, 35, 658], ⟨areaIndex (2,4,6), true, (320047/1000000)⟩⟩, ⟨.polynomial 26, [32, 675, 704, 694, 30, 679, 70], ⟨areaIndex (2,5,7), true, (51403/200000)⟩⟩, ⟨.polynomial 89, [705, 24, 65, 680, 27, 676, 71], ⟨areaIndex (5,7,8), true, (16511/62500)⟩⟩, ⟨.polynomial 90, [706, 5, 0, 709, 66, 52, 655], ⟨areaIndex (4,6,7), true, (11073/62500)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (4,6,7), true, (11073/62500)⟩, ⟨areaIndex (5,7,8), true, (16511/62500)⟩, ⟨areaIndex (2,5,7), true, (51403/200000)⟩, ⟨areaIndex (2,4,6), true, (320047/1000000)⟩, ⟨areaIndex (6,7,8), true, (128211/500000)⟩, ⟨areaIndex (5,6,8), true, (85587/200000)⟩, ⟨areaIndex (4,6,8), true, (406849/1000000)⟩, ⟨areaIndex (2,1,8), false, (286449/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 66, [678, 25, 671, 53, 13, 41, 640], ⟨areaIndex (4,7,9), true, (29891/250000)⟩⟩, ⟨.polynomial 82, [722, 11, 700, 21, 13, 693, 45], ⟨areaIndex (0,2,8), true, (104257/500000)⟩⟩, ⟨.polynomial 68, [55, 673, 27, 680, 681, 40, 44], ⟨areaIndex (5,1,7), true, (114973/1000000)⟩⟩, ⟨.polynomial 28, [38, 674, 33, 692, 37, 40, 648], ⟨areaIndex (0,7,9), true, (16447/100000)⟩⟩, ⟨.polynomial 29, [28, 714, 7], ⟨areaIndex (0,2,4), true, (516991/1000000)⟩⟩, ⟨.polynomial 84, [29, 25, 697], ⟨areaIndex (0,2,1), true, (339201/1000000)⟩⟩, ⟨.polynomial 84, [673, 26, 698], ⟨areaIndex (0,2,6), false, (136629/1000000)⟩⟩, ⟨.polynomial 30, [31, 710, 24], ⟨areaIndex (0,2,7), true, (171141/500000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,2,7), true, (171141/500000)⟩, ⟨areaIndex (0,2,6), false, (136629/1000000)⟩, ⟨areaIndex (0,2,1), true, (339201/1000000)⟩, ⟨areaIndex (0,2,4), true, (516991/1000000)⟩, ⟨areaIndex (0,7,9), true, (16447/100000)⟩, ⟨areaIndex (5,1,7), true, (114973/1000000)⟩, ⟨areaIndex (0,2,8), true, (104257/500000)⟩, ⟨areaIndex (4,7,9), true, (29891/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 85, [1, 710, 65], ⟨areaIndex (0,2,8), false, (345339/1000000)⟩⟩, ⟨.polynomial 31, [32, 719, 18], ⟨areaIndex (0,3,4), true, (648553/1000000)⟩⟩, ⟨.polynomial 95, [33, 32, 65], ⟨areaIndex (0,3,5), true, (681343/1000000)⟩⟩, ⟨.polynomial 32, [721, 666, 54], ⟨areaIndex (0,4,1), false, (615441/1000000)⟩⟩, ⟨.polynomial 33, [33, 75, 690], ⟨areaIndex (0,4,1), true, (239677/500000)⟩⟩, ⟨.polynomial 34, [723, 715, 19], ⟨areaIndex (0,4,8), true, (592849/1000000)⟩⟩, ⟨.polynomial 35, [724, 666, 56], ⟨areaIndex (0,4,9), false, (651599/1000000)⟩⟩, ⟨.polynomial 36, [37, 717, 20], ⟨areaIndex (0,5,8), true, (643991/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,5,8), true, (643991/1000000)⟩, ⟨areaIndex (0,4,9), false, (651599/1000000)⟩, ⟨areaIndex (0,4,8), true, (592849/1000000)⟩, ⟨areaIndex (0,4,1), true, (239677/500000)⟩, ⟨areaIndex (0,4,1), false, (615441/1000000)⟩, ⟨areaIndex (0,3,5), true, (681343/1000000)⟩, ⟨areaIndex (0,3,4), true, (648553/1000000)⟩, ⟨areaIndex (0,2,8), false, (345339/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 37, [36, 718, 26], ⟨areaIndex (0,1,8), true, (510443/1000000)⟩⟩, ⟨.polynomial 38, [720, 719, 21], ⟨areaIndex (0,7,8), true, (221211/500000)⟩⟩, ⟨.polynomial 70, [77, 710, 62], ⟨areaIndex (2,3,1), false, (355661/1000000)⟩⟩, ⟨.polynomial 40, [697, 19, 57], ⟨areaIndex (4,1,6), true, (403941/1000000)⟩⟩, ⟨.polynomial 43, [12, 687], ⟨areaIndex (2,1,7), true, (108927/500000)⟩⟩, ⟨.polynomial 44, [15, 686], ⟨areaIndex (0,1,7), true, (24841/125000)⟩⟩, ⟨.polynomial 45, [8, 72], ⟨areaIndex (4,7,8), true, (271837/1000000)⟩⟩, ⟨.polynomial 71, [29, 68], ⟨areaIndex (2,4,8), true, (118969/500000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (2,4,8), true, (118969/500000)⟩, ⟨areaIndex (4,7,8), true, (271837/1000000)⟩, ⟨areaIndex (0,1,7), true, (24841/125000)⟩, ⟨areaIndex (2,1,7), true, (108927/500000)⟩, ⟨areaIndex (4,1,6), true, (403941/1000000)⟩, ⟨areaIndex (2,3,1), false, (355661/1000000)⟩, ⟨areaIndex (0,7,8), true, (221211/500000)⟩, ⟨areaIndex (0,1,8), true, (510443/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 72, [5], ⟨areaIndex (2,3,4), false, (355661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [692, 717, 45, 49, 17, 4], ⟨areaIndex (2,6,7), true, (18311/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [693, 718, 46, 50, 17, 33], ⟨areaIndex (2,6,8), false, (296841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [694, 719, 47, 51, 17, 46, 714], ⟨areaIndex (3,4,6), true, (87259/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [695, 720, 48, 52, 17, 46, 712], ⟨areaIndex (3,5,6), true, (445687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [696, 721, 49, 53, 41, 728, 44], ⟨areaIndex (3,6,8), true, (77943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [697, 722, 50, 54, 742, 728, 712], ⟨areaIndex (4,5,6), true, (21921/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [698, 723, 51, 55, 27, 720, 702], ⟨areaIndex (6,7,9), true, (110873/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (6,7,9), true, (110873/1000000)⟩, ⟨areaIndex (4,5,6), true, (21921/125000)⟩, ⟨areaIndex (3,6,8), true, (77943/500000)⟩, ⟨areaIndex (3,5,6), true, (445687/1000000)⟩, ⟨areaIndex (3,4,6), true, (87259/200000)⟩, ⟨areaIndex (2,6,8), false, (296841/1000000)⟩, ⟨areaIndex (2,6,7), true, (18311/125000)⟩, ⟨areaIndex (2,3,4), false, (355661/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [697, 6, 735, 56, 736, 46, 703], ⟨areaIndex (1,6,9), true, (26773/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [691, 39, 735, 743, 28, 31], ⟨areaIndex (0,2,6), true, (2621/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [692, 40, 736, 744, 24, 46], ⟨areaIndex (0,3,6), true, (30597/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [693, 41, 737, 745, 747, 19], ⟨areaIndex (0,5,6), true, (30981/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [694, 42, 738, 746, 23, 19], ⟨areaIndex (0,1,6), true, (17879/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [695, 43, 739, 747, 706, 13], ⟨areaIndex (2,4,6), false, (424609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [696, 44, 740, 748, 700, 725, 53], ⟨areaIndex (3,1,6), false, (8571/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [697, 45, 741, 749, 27, 682], ⟨areaIndex (4,1,6), false, (533281/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (4,1,6), false, (533281/1000000)⟩, ⟨areaIndex (3,1,6), false, (8571/31250)⟩, ⟨areaIndex (2,4,6), false, (424609/1000000)⟩, ⟨areaIndex (0,1,6), true, (17879/125000)⟩, ⟨areaIndex (0,5,6), true, (30981/250000)⟩, ⟨areaIndex (0,3,6), true, (30597/250000)⟩, ⟨areaIndex (0,2,6), true, (2621/25000)⟩, ⟨areaIndex (1,6,9), true, (26773/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [698, 46, 742, 750, 747, 720, 41], ⟨areaIndex (5,6,7), true, (14717/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [698, 38, 19, 748, 36, 739, 738], ⟨areaIndex (2,4,7), true, (13301/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [695, 52, 744, 5, 763, 58, 741], ⟨areaIndex (2,3,6), true, (55173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [689, 42, 732, 1, 735, 23, 10], ⟨areaIndex (1,6,7), true, (67023/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 0, 44, 722, 723, 720, 69], ⟨areaIndex (5,7,9), true, (141043/1000000)⟩⟩, ⟨.polynomial 0, [11, 755, 48], ⟨areaIndex (0,2,4), true, (517887/1000000)⟩⟩, ⟨.polynomial 47, [12, 9, 738], ⟨areaIndex (0,2,1), true, (42609/125000)⟩⟩, ⟨.polynomial 48, [13, 750, 21], ⟨areaIndex (0,2,7), true, (43041/125000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,2,7), true, (43041/125000)⟩, ⟨areaIndex (0,2,1), true, (42609/125000)⟩, ⟨areaIndex (0,2,4), true, (517887/1000000)⟩, ⟨areaIndex (5,7,9), true, (141043/1000000)⟩, ⟨areaIndex (1,6,7), true, (67023/500000)⟩, ⟨areaIndex (2,3,6), true, (55173/500000)⟩, ⟨areaIndex (2,4,7), true, (13301/40000)⟩, ⟨areaIndex (5,6,7), true, (14717/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 1, [13, 758, 20], ⟨areaIndex (0,3,4), true, (651683/1000000)⟩⟩, ⟨.polynomial 93, [14, 13, 20], ⟨areaIndex (0,3,5), true, (691999/1000000)⟩⟩, ⟨.polynomial 51, [71, 28, 728], ⟨areaIndex (0,4,1), true, (480983/1000000)⟩⟩, ⟨.polynomial 52, [758, 29, 48], ⟨areaIndex (0,5,1), true, (406701/1000000)⟩⟩, ⟨.polynomial 3, [16, 754, 57], ⟨areaIndex (0,5,8), true, (644859/1000000)⟩⟩, ⟨.polynomial 97, [760, 49, 8], ⟨areaIndex (0,5,9), true, (398513/1000000)⟩⟩, ⟨.polynomial 53, [17, 756, 64], ⟨areaIndex (0,1,8), true, (255609/500000)⟩⟩, ⟨.polynomial 94, [57, 34, 52], ⟨areaIndex (2,5,1), true, (294921/500000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (2,5,1), true, (294921/500000)⟩, ⟨areaIndex (0,1,8), true, (255609/500000)⟩, ⟨areaIndex (0,5,9), true, (398513/1000000)⟩, ⟨areaIndex (0,5,8), true, (644859/1000000)⟩, ⟨areaIndex (0,5,1), true, (406701/1000000)⟩, ⟨areaIndex (0,4,1), true, (480983/1000000)⟩, ⟨areaIndex (0,3,5), true, (691999/1000000)⟩, ⟨areaIndex (0,3,4), true, (651683/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 86, [734, 33, 728], ⟨areaIndex (4,1,8), true, (457837/1000000)⟩⟩, ⟨.polynomial 56, [16, 12, 25], ⟨areaIndex (5,6,9), true, (92413/250000)⟩⟩, ⟨.polynomial 5, [12, 760, 56, 768, 716], ⟨areaIndex (0,2,6), true, (104969/1000000)⟩⟩, ⟨.polynomial 6, [10, 761, 71, 769, 717], ⟨areaIndex (0,3,6), true, (122841/1000000)⟩⟩, ⟨.polynomial 7, [772, 762, 770, 7, 718], ⟨areaIndex (0,5,6), true, (124049/1000000)⟩⟩, ⟨.polynomial 74, [773, 43, 47, 768, 717], ⟨areaIndex (0,4,7), true, (95009/500000)⟩⟩, ⟨.polynomial 57, [11, 764, 772, 7, 720], ⟨areaIndex (0,1,6), true, (143379/1000000)⟩⟩, ⟨.polynomial 8, [784, 39, 17, 762, 54], ⟨areaIndex (2,3,4), true, (25443/125000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (2,3,4), true, (25443/125000)⟩, ⟨areaIndex (0,1,6), true, (143379/1000000)⟩, ⟨areaIndex (0,4,7), true, (95009/500000)⟩, ⟨areaIndex (0,5,6), true, (124049/1000000)⟩, ⟨areaIndex (0,3,6), true, (122841/1000000)⟩, ⟨areaIndex (0,2,6), true, (104969/1000000)⟩, ⟨areaIndex (5,6,9), true, (92413/250000)⟩, ⟨areaIndex (4,1,8), true, (457837/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 75, [5, 43, 16, 756, 731], ⟨areaIndex (2,6,7), true, (369/2500)⟩⟩, ⟨.polynomial 10, [1, 757, 22, 762, 27], ⟨areaIndex (2,3,1), true, (217431/1000000)⟩⟩, ⟨.polynomial 13, [0, 751, 765, 753, 41], ⟨areaIndex (3,1,8), true, (226413/1000000)⟩⟩, ⟨.polynomial 77, [65, 752, 53, 766, 714], ⟨areaIndex (0,3,8), true, (199289/1000000)⟩⟩, ⟨.polynomial 79, [2, 778, 760, 19, 25, 17, 737], ⟨areaIndex (3,1,6), true, (25927/125000)⟩⟩, ⟨.polynomial 80, [0, 55, 39, 18, 2, 779, 732], ⟨areaIndex (1,6,8), true, (278477/1000000)⟩⟩, ⟨.polynomial 22, [21, 762, 780, 4, 10, 767, 737], ⟨areaIndex (3,4,6), true, (437049/1000000)⟩⟩, ⟨.polynomial 81, [756, 24, 57, 5, 3, 768, 734], ⟨areaIndex (2,1,8), true, (93193/250000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (2,1,8), true, (93193/250000)⟩, ⟨areaIndex (3,4,6), true, (437049/1000000)⟩, ⟨areaIndex (1,6,8), true, (278477/1000000)⟩, ⟨areaIndex (3,1,6), true, (25927/125000)⟩, ⟨areaIndex (0,3,8), true, (199289/1000000)⟩, ⟨areaIndex (3,1,8), true, (226413/1000000)⟩, ⟨areaIndex (2,3,1), true, (217431/1000000)⟩, ⟨areaIndex (2,6,7), true, (369/2500)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 23, [782, 0, 774, 769, 58, 764, 739], ⟨areaIndex (4,6,8), true, (101953/250000)⟩⟩, ⟨.polynomial 24, [12, 1, 775, 17, 20, 765, 740], ⟨areaIndex (5,6,8), true, (86623/200000)⟩⟩, ⟨.polynomial 92, [25, 766, 761, 15, 23, 31, 736], ⟨areaIndex (2,4,6), true, (161403/500000)⟩⟩, ⟨.polynomial 64, [25, 767, 759, 16, 23, 32, 737], ⟨areaIndex (2,5,6), true, (2497/8000)⟩⟩, ⟨.polynomial 89, [783, 19, 58, 758, 23, 754, 64], ⟨areaIndex (5,7,8), true, (266287/1000000)⟩⟩, ⟨.polynomial 90, [784, 4, 0, 787, 59, 46, 733], ⟨areaIndex (4,6,7), true, (89073/500000)⟩⟩, ⟨.polynomial 82, [799, 8, 777, 15, 10, 770, 39], ⟨areaIndex (0,2,8), true, (210617/1000000)⟩⟩, ⟨.polynomial 98, [791, 750, 758, 57, 25, 757, 64], ⟨areaIndex (5,1,7), true, (28931/250000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (5,1,7), true, (28931/250000)⟩, ⟨areaIndex (0,2,8), true, (210617/1000000)⟩, ⟨areaIndex (4,6,7), true, (89073/500000)⟩, ⟨areaIndex (5,7,8), true, (266287/1000000)⟩, ⟨areaIndex (2,5,6), true, (2497/8000)⟩, ⟨areaIndex (2,4,6), true, (161403/500000)⟩, ⟨areaIndex (5,6,8), true, (86623/200000)⟩, ⟨areaIndex (4,6,8), true, (101953/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 29, [21, 790, 5], ⟨areaIndex (0,2,4), true, (20831/40000)⟩⟩, ⟨.polynomial 84, [22, 18, 773], ⟨areaIndex (0,2,1), true, (85337/250000)⟩⟩, ⟨.polynomial 84, [749, 23, 774], ⟨areaIndex (0,1,6), false, (173917/1000000)⟩⟩, ⟨.polynomial 84, [750, 20, 775], ⟨areaIndex (0,2,6), false, (135507/1000000)⟩⟩, ⟨.polynomial 30, [25, 787, 19], ⟨areaIndex (0,2,7), true, (345569/1000000)⟩⟩, ⟨.polynomial 85, [1, 787, 58], ⟨areaIndex (0,2,8), false, (84837/250000)⟩⟩, ⟨.polynomial 31, [26, 796, 15], ⟨areaIndex (0,3,4), true, (65289/100000)⟩⟩, ⟨.polynomial 32, [797, 4, 47], ⟨areaIndex (0,4,1), false, (307099/500000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,4,1), false, (307099/500000)⟩, ⟨areaIndex (0,3,4), true, (65289/100000)⟩, ⟨areaIndex (0,2,8), false, (84837/250000)⟩, ⟨areaIndex (0,2,7), true, (345569/1000000)⟩, ⟨areaIndex (0,2,6), false, (135507/1000000)⟩, ⟨areaIndex (0,1,6), false, (173917/1000000)⟩, ⟨areaIndex (0,2,1), true, (85337/250000)⟩, ⟨areaIndex (0,2,4), true, (20831/40000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 33, [26, 66, 766], ⟨areaIndex (0,4,1), true, (240873/500000)⟩⟩, ⟨.polynomial 34, [799, 791, 16], ⟨areaIndex (0,4,8), true, (148453/250000)⟩⟩, ⟨.polynomial 36, [29, 792, 16], ⟨areaIndex (0,5,8), true, (162541/250000)⟩⟩, ⟨.polynomial 37, [28, 793, 21], ⟨areaIndex (0,1,8), true, (64357/125000)⟩⟩, ⟨.polynomial 43, [7, 759], ⟨areaIndex (2,1,7), true, (109973/500000)⟩⟩, ⟨.polynomial 44, [11, 758], ⟨areaIndex (0,1,7), true, (99993/500000)⟩⟩, ⟨.polynomial 71, [21, 56], ⟨areaIndex (2,4,8), true, (14909/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [762, 787, 32, 36, 8, 31, 782], ⟨areaIndex (3,4,6), true, (441493/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (3,4,6), true, (441493/1000000)⟩, ⟨areaIndex (2,4,8), true, (14909/62500)⟩, ⟨areaIndex (0,1,7), true, (99993/500000)⟩, ⟨areaIndex (2,1,7), true, (109973/500000)⟩, ⟨areaIndex (0,1,8), true, (64357/125000)⟩, ⟨areaIndex (0,5,8), true, (162541/250000)⟩, ⟨areaIndex (0,4,8), true, (148453/250000)⟩, ⟨areaIndex (0,4,1), true, (240873/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [763, 788, 33, 37, 2, 3], ⟨areaIndex (1,6,7), true, (134811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [755, 24, 799, 807, 16, 18], ⟨areaIndex (0,2,6), true, (105691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [756, 25, 800, 808, 11, 30], ⟨areaIndex (0,3,6), true, (24629/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [757, 26, 801, 809, 811, 8], ⟨areaIndex (0,5,6), true, (7801/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [758, 27, 802, 810, 11, 8], ⟨areaIndex (0,1,6), true, (28803/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [759, 28, 803, 811, 770, 6], ⟨areaIndex (2,4,6), false, (424521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [760, 29, 804, 812, 14, 745], ⟨areaIndex (4,1,6), false, (16639/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [756, 33, 805, 2, 824, 37, 802], ⟨areaIndex (2,3,6), true, (27649/250000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,3,6), true, (27649/250000)⟩, ⟨areaIndex (4,1,6), false, (16639/31250)⟩, ⟨areaIndex (2,4,6), false, (424521/1000000)⟩, ⟨areaIndex (0,1,6), true, (28803/200000)⟩, ⟨areaIndex (0,5,6), true, (7801/62500)⟩, ⟨areaIndex (0,3,6), true, (24629/200000)⟩, ⟨areaIndex (0,2,6), true, (105691/1000000)⟩, ⟨areaIndex (1,6,7), true, (134811/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 26, 782, 783, 780, 46], ⟨areaIndex (5,7,9), true, (141321/1000000)⟩⟩, ⟨.polynomial 0, [7, 815, 30], ⟨areaIndex (0,2,4), true, (521497/1000000)⟩⟩, ⟨.polynomial 73, [8, 6, 30], ⟨areaIndex (0,2,5), true, (67829/125000)⟩⟩, ⟨.polynomial 47, [9, 6, 799], ⟨areaIndex (0,2,1), true, (171353/500000)⟩⟩, ⟨.polynomial 1, [9, 818, 12], ⟨areaIndex (0,3,4), true, (328819/500000)⟩⟩, ⟨.polynomial 51, [47, 15, 787], ⟨areaIndex (0,4,1), true, (120751/250000)⟩⟩, ⟨.polynomial 52, [817, 16, 30], ⟨areaIndex (0,5,1), true, (40871/100000)⟩⟩, ⟨.polynomial 53, [10, 813, 41], ⟨areaIndex (0,1,8), true, (128873/250000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (0,1,8), true, (128873/250000)⟩, ⟨areaIndex (0,5,1), true, (40871/100000)⟩, ⟨areaIndex (0,4,1), true, (120751/250000)⟩, ⟨areaIndex (0,3,4), true, (328819/500000)⟩, ⟨areaIndex (0,2,1), true, (171353/500000)⟩, ⟨areaIndex (0,2,5), true, (67829/125000)⟩, ⟨areaIndex (0,2,4), true, (521497/1000000)⟩, ⟨areaIndex (5,7,9), true, (141321/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 5, [6, 814, 33, 822, 770], ⟨areaIndex (0,2,6), true, (21159/200000)⟩⟩, ⟨.polynomial 6, [4, 815, 45, 823, 771], ⟨areaIndex (0,3,6), true, (123831/1000000)⟩⟩, ⟨.polynomial 57, [4, 816, 824, 2, 772], ⟨areaIndex (0,1,6), true, (144289/1000000)⟩⟩, ⟨.polynomial 8, [836, 20, 9, 814, 29], ⟨areaIndex (2,3,4), true, (208293/1000000)⟩⟩, ⟨.polynomial 10, [0, 808, 12, 813, 14], ⟨areaIndex (2,3,1), true, (54727/250000)⟩⟩, ⟨.polynomial 77, [38, 802, 27, 816, 764], ⟨areaIndex (0,3,8), true, (200051/1000000)⟩⟩, ⟨.polynomial 79, [1, 828, 810, 9, 14, 8, 787], ⟨areaIndex (3,1,6), true, (209019/1000000)⟩⟩, ⟨.polynomial 81, [804, 11, 29, 2, 1, 816, 782], ⟨areaIndex (2,1,8), true, (75003/200000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (2,1,8), true, (75003/200000)⟩, ⟨areaIndex (3,1,6), true, (209019/1000000)⟩, ⟨areaIndex (0,3,8), true, (200051/1000000)⟩, ⟨areaIndex (2,3,1), true, (54727/250000)⟩, ⟨areaIndex (2,3,4), true, (208293/1000000)⟩, ⟨areaIndex (0,1,6), true, (144289/1000000)⟩, ⟨areaIndex (0,3,6), true, (123831/1000000)⟩, ⟨areaIndex (0,2,6), true, (21159/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 23, [830, 0, 822, 817, 30, 812, 787], ⟨areaIndex (4,6,8), true, (204307/500000)⟩⟩, ⟨.polynomial 92, [12, 813, 808, 8, 11, 17, 783], ⟨areaIndex (2,4,6), true, (325351/1000000)⟩⟩, ⟨.polynomial 28, [15, 793, 11, 811, 14, 17, 767], ⟨areaIndex (0,7,9), true, (83641/500000)⟩⟩, ⟨.polynomial 29, [10, 833, 1], ⟨areaIndex (0,2,4), true, (262073/500000)⟩⟩, ⟨.polynomial 84, [11, 9, 816], ⟨areaIndex (0,2,1), true, (85771/250000)⟩⟩, ⟨.polynomial 31, [11, 835, 29], ⟨areaIndex (0,3,4), true, (164581/250000)⟩⟩, ⟨.polynomial 99, [12, 11, 7], ⟨areaIndex (0,3,1), true, (477139/1000000)⟩⟩, ⟨.polynomial 34, [837, 829, 6], ⟨areaIndex (0,4,8), true, (297307/500000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (0,4,8), true, (297307/500000)⟩, ⟨areaIndex (0,3,1), true, (477139/1000000)⟩, ⟨areaIndex (0,3,4), true, (164581/250000)⟩, ⟨areaIndex (0,2,1), true, (85771/250000)⟩, ⟨areaIndex (0,2,4), true, (262073/500000)⟩, ⟨areaIndex (0,7,9), true, (83641/500000)⟩, ⟨areaIndex (2,4,6), true, (325351/1000000)⟩, ⟨areaIndex (4,6,8), true, (204307/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 100, [835, 5, 23], ⟨areaIndex (0,5,9), true, (401603/1000000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,5,9), true, (401603/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-262073/500000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-85771/250000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-164581/250000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-477139/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-297307/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-401603/1000000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,4), true, (262073/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((262073/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (85771/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((85771/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,4), true, (164581/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((164581/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (477139/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((477139/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (297307/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((297307/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (401603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((401603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((53177/250000),(263503/1000000)), ((130451/250000),(141373/250000)), ((181423/250000),(42807/50000)), ((403593/500000),(42807/50000)), ((325761/500000),(42807/50000)), ((51213/62500),(870203/1000000)), ((34949/250000),(33159/125000)), ((299289/1000000),(419917/1000000)), ((277149/1000000),(498157/1000000)), ((71259/125000),(154897/200000)), ((229349/250000),1), ((53143/250000),(130763/500000)), ((28289/200000),(173017/500000)), ((854997/1000000),1)]

def box0 : Box := [((53177/250000),(263503/1000000)), ((130451/250000),(141373/250000)), ((181423/250000),(42807/50000)), ((403593/500000),(42807/50000)), ((125639/200000),(42807/50000)), ((51213/62500),(870203/1000000)), ((34949/250000),(33159/125000)), ((299289/1000000),(419917/1000000)), ((277149/1000000),(498157/1000000)), ((71259/125000),(154897/200000)), ((13169/15625),1), ((53143/250000),(436077/1000000)), ((17677/125000),(401149/1000000)), ((854997/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(53177/250000)⟩, ⟨1,3,true,(128283/200000)⟩, ⟨2,0,false,(263503/1000000)⟩, ⟨2,1,true,(130451/250000)⟩, ⟨2,5,true,(51213/62500)⟩, ⟨3,3,true,(724667/1000000)⟩, ⟨4,2,true,(181423/250000)⟩, ⟨5,3,true,(403593/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨5,10,true,(229349/250000)⟩, ⟨5,11,false,(130763/500000)⟩, ⟨6,4,true,(325761/500000)⟩, ⟨6,12,false,(173017/500000)⟩, ⟨7,12,true,(28289/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor8.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor8 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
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
  exact coordinate_false p hbox hs hstate96

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmp
