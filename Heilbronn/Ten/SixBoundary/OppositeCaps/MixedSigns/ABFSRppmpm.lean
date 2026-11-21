module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmpm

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

def facts : List SFact := [Bracket.fact (8,0,7) false, Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,2) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (1,6,8) true) :: tb0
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
  have hf3 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb4 := (Bracket.fact (6,9,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb5 := (Bracket.fact (6,9,4) false) :: tb4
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
  have hf7 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,5) true) :: tb7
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
  have hf10 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb11 := (Bracket.fact (6,4,2) false) :: tb10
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
  have hf12 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb13 := (Bracket.fact (6,8,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb14 := (Bracket.fact (7,8,2) false) :: tb13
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
  have hf17 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb18 := (Bracket.fact (2,9,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb19 := (Bracket.fact (4,0,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb20 := (Bracket.fact (8,0,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (5,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (105001787101/607420000000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (4,2,0,7,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 4 2 0 7 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,7) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,7,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 38, 27], ⟨areaIndex (2,4,7), false, (100899/200000)⟩⟩, ⟨.polynomial 1, [7, 39, 26], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [8, 42, 27], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 2, [64, 45, 60, 47, 19], ⟨areaIndex (2,5,8), true, (102571/1000000)⟩⟩, ⟨.polynomial 3, [64, 0, 61, 45, 19], ⟨areaIndex (2,1,8), true, (147221/500000)⟩⟩, ⟨.polynomial 4, [52, 47, 50, 48, 9], ⟨areaIndex (2,3,4), true, (107811/1000000)⟩⟩, ⟨.polynomial 5, [50, 44, 49, 46, 12], ⟨areaIndex (2,4,7), true, (26061/200000)⟩⟩, ⟨.polynomial 6, [51, 2, 49, 48, 14], ⟨areaIndex (2,5,8), true, (12761/100000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,8), true, (12761/100000)⟩, ⟨areaIndex (2,4,7), true, (26061/200000)⟩, ⟨areaIndex (2,3,4), true, (107811/1000000)⟩, ⟨areaIndex (2,1,8), true, (147221/500000)⟩, ⟨areaIndex (2,5,8), true, (102571/1000000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩, ⟨areaIndex (2,4,7), false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [51, 45, 1, 47, 5], ⟨areaIndex (2,4,6), true, (117337/1000000)⟩⟩, ⟨.polynomial 8, [50, 46, 49, 48, 6], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 9, [53, 39, 52, 40, 18], ⟨areaIndex (4,1,8), true, (22037/200000)⟩⟩, ⟨.polynomial 10, [52, 38, 49, 41, 18], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 11, [70, 0, 64, 50, 10], ⟨areaIndex (0,1,7), true, (122953/1000000)⟩⟩, ⟨.polynomial 12, [56, 61, 2, 72, 55, 64, 17], ⟨areaIndex (0,4,6), true, (9941/100000)⟩⟩, ⟨.polynomial 13, [55, 62, 38, 73, 6, 65, 18], ⟨areaIndex (0,5,6), true, (11019/100000)⟩⟩, ⟨.polynomial 14, [59, 2, 45, 73, 58, 67, 21], ⟨areaIndex (0,4,7), true, (8843/62500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,7), true, (8843/62500)⟩, ⟨areaIndex (0,5,6), true, (11019/100000)⟩, ⟨areaIndex (0,4,6), true, (9941/100000)⟩, ⟨areaIndex (0,1,7), true, (122953/1000000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩, ⟨areaIndex (4,1,8), true, (22037/200000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩, ⟨areaIndex (2,4,6), true, (117337/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [57, 48, 40, 10, 11, 50, 19], ⟨areaIndex (2,5,8), true, (34097/250000)⟩⟩, ⟨.polynomial 16, [78, 44, 69, 60, 75, 47, 28], ⟨areaIndex (2,5,7), true, (33187/200000)⟩⟩, ⟨.polynomial 17, [62, 37, 48, 55, 61, 40, 24], ⟨areaIndex (4,6,7), true, (3387/31250)⟩⟩, ⟨.polynomial 18, [62, 67, 72, 55, 79, 45, 35], ⟨areaIndex (1,6,8), true, (71839/500000)⟩⟩, ⟨.polynomial 19, [79, 6, 11], ⟨areaIndex (0,2,4), true, (309747/1000000)⟩⟩, ⟨.polynomial 20, [73, 8, 9], ⟨areaIndex (0,5,1), true, (328903/1000000)⟩⟩, ⟨.polynomial 21, [61, 58, 2], ⟨areaIndex (2,1,8), true, (164839/500000)⟩⟩, ⟨.polynomial 22, [50, 4, 42], ⟨areaIndex (4,1,6), true, (18399/62500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,1,6), true, (18399/62500)⟩, ⟨areaIndex (2,1,8), true, (164839/500000)⟩, ⟨areaIndex (0,5,1), true, (328903/1000000)⟩, ⟨areaIndex (0,2,4), true, (309747/1000000)⟩, ⟨areaIndex (1,6,8), true, (71839/500000)⟩, ⟨areaIndex (4,6,7), true, (3387/31250)⟩, ⟨areaIndex (2,5,7), true, (33187/200000)⟩, ⟨areaIndex (2,5,8), true, (34097/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [12, 46, 43], ⟨areaIndex (5,1,6), true, (5979/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [41, 16, 11, 84, 80, 70, 57], ⟨areaIndex (3,6,8), true, (124629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [40, 62, 74, 85, 78, 8, 46], ⟨areaIndex (5,6,7), true, (6549/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [39, 58, 78, 83, 81, 61, 57], ⟨areaIndex (4,5,6), true, (64371/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [38, 16, 15, 80, 7, 72, 71], ⟨areaIndex (2,4,7), true, (52267/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 17, 16, 81, 15, 1, 5], ⟨areaIndex (4,6,7), true, (33087/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [37, 57, 68, 1, 74, 36], ⟨areaIndex (2,5,7), false, (10799/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [38, 58, 69, 2, 38], ⟨areaIndex (2,1,7), false, (6527/12500)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,7), false, (6527/12500)⟩, ⟨areaIndex (2,5,7), false, (10799/25000)⟩, ⟨areaIndex (4,6,7), true, (33087/250000)⟩, ⟨areaIndex (2,4,7), true, (52267/200000)⟩, ⟨areaIndex (4,5,6), true, (64371/500000)⟩, ⟨areaIndex (5,6,7), true, (6549/62500)⟩, ⟨areaIndex (3,6,8), true, (124629/1000000)⟩, ⟨areaIndex (5,1,6), true, (5979/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,5, true⟩, [39, 59, 70, 3, 40, 33], ⟨areaIndex (4,5,7), false, (436249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [40, 60, 71, 4, 40], ⟨areaIndex (4,1,7), false, (2101/6250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, true⟩, [40, 9, 73, 24, 39, 34], ⟨areaIndex (5,6,9), false, (6269/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [41, 23, 73, 17, 77, 64, 24], ⟨areaIndex (4,7,8), true, (96397/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 55, 73, 75, 79, 7], ⟨areaIndex (2,4,6), true, (170151/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 56, 74, 76, 78, 19], ⟨areaIndex (2,5,6), true, (153159/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [6, 57, 75, 77, 45, 4], ⟨areaIndex (4,1,6), false, (156037/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [7, 58, 76, 78, 81, 28, 3], ⟨areaIndex (4,6,8), true, (19333/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,8), true, (19333/200000)⟩, ⟨areaIndex (4,1,6), false, (156037/250000)⟩, ⟨areaIndex (2,5,6), true, (153159/1000000)⟩, ⟨areaIndex (2,4,6), true, (170151/1000000)⟩, ⟨areaIndex (4,7,8), true, (96397/1000000)⟩, ⟨areaIndex (5,6,9), false, (6269/10000)⟩, ⟨areaIndex (4,1,7), false, (2101/6250)⟩, ⟨areaIndex (4,5,7), false, (436249/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 59, 10, 67, 68, 63, 61], ⟨areaIndex (5,7,9), true, (60357/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 58, 0, 14, 19, 92, 91], ⟨areaIndex (0,1,7), true, (25599/200000)⟩⟩, ⟨.polynomial 24, [41, 9], ⟨areaIndex (2,4,5), false, (330107/500000)⟩⟩, ⟨.polynomial 25, [102, 28, 5], ⟨areaIndex (0,2,5), true, (356349/1000000)⟩⟩, ⟨.polynomial 26, [100, 92, 18], ⟨areaIndex (0,3,8), true, (310629/1000000)⟩⟩, ⟨.polynomial 27, [29, 3, 72], ⟨areaIndex (0,4,1), true, (362483/1000000)⟩⟩, ⟨.polynomial 28, [19, 5, 63], ⟨areaIndex (5,6,9), true, (159249/500000)⟩⟩, ⟨.polynomial 9, [90, 76, 89, 77, 4], ⟨areaIndex (4,1,8), true, (28789/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,1,8), true, (28789/250000)⟩, ⟨areaIndex (5,6,9), true, (159249/500000)⟩, ⟨areaIndex (0,4,1), true, (362483/1000000)⟩, ⟨areaIndex (0,3,8), true, (310629/1000000)⟩, ⟨areaIndex (0,2,5), true, (356349/1000000)⟩, ⟨areaIndex (2,4,5), false, (330107/500000)⟩, ⟨areaIndex (0,1,7), true, (25599/200000)⟩, ⟨areaIndex (5,7,9), true, (60357/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [106, 36, 100, 86, 17], ⟨areaIndex (0,1,7), true, (133021/1000000)⟩⟩, ⟨.polynomial 29, [88, 33, 86, 3, 87, 35, 65], ⟨areaIndex (1,6,7), true, (54061/500000)⟩⟩, ⟨.polynomial 12, [93, 98, 2, 109, 92, 101, 54], ⟨areaIndex (0,4,6), true, (99961/1000000)⟩⟩, ⟨.polynomial 13, [92, 99, 75, 110, 34, 102, 55], ⟨areaIndex (0,5,6), true, (111163/1000000)⟩⟩, ⟨.polynomial 14, [96, 3, 82, 110, 95, 104, 58], ⟨areaIndex (0,4,7), true, (28683/200000)⟩⟩, ⟨.polynomial 15, [94, 85, 77, 47, 30, 87, 56], ⟨areaIndex (2,5,8), true, (70677/500000)⟩⟩, ⟨.polynomial 16, [10, 81, 106, 97, 112, 84, 65], ⟨areaIndex (2,5,7), true, (2742/15625)⟩⟩, ⟨.polynomial 18, [98, 103, 9, 91, 115, 15, 71], ⟨areaIndex (1,6,8), true, (4857/31250)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,8), true, (4857/31250)⟩, ⟨areaIndex (2,5,7), true, (2742/15625)⟩, ⟨areaIndex (2,5,8), true, (70677/500000)⟩, ⟨areaIndex (0,4,7), true, (28683/200000)⟩, ⟨areaIndex (0,5,6), true, (111163/1000000)⟩, ⟨areaIndex (0,4,6), true, (99961/1000000)⟩, ⟨areaIndex (1,6,7), true, (54061/500000)⟩, ⟨areaIndex (0,1,7), true, (133021/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 19, [115, 5, 19], ⟨areaIndex (0,2,4), true, (45389/125000)⟩⟩, ⟨.polynomial 30, [4, 8, 84], ⟨areaIndex (0,4,1), true, (92359/250000)⟩⟩, ⟨.polynomial 31, [97, 95, 8], ⟨areaIndex (2,1,7), true, (147061/500000)⟩⟩, ⟨.polynomial 21, [98, 95, 3], ⟨areaIndex (2,1,8), true, (21339/62500)⟩⟩, ⟨.polynomial 22, [87, 30, 10], ⟨areaIndex (4,1,6), true, (33347/100000)⟩⟩, ⟨.polynomial 23, [49, 34, 11], ⟨areaIndex (5,1,6), true, (10183/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 25, 11, 121, 17, 107, 94], ⟨areaIndex (3,6,8), true, (73333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [77, 99, 111, 122, 115, 8, 83], ⟨areaIndex (5,6,7), true, (13291/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (5,6,7), true, (13291/125000)⟩, ⟨areaIndex (3,6,8), true, (73333/500000)⟩, ⟨areaIndex (5,1,6), true, (10183/31250)⟩, ⟨areaIndex (4,1,6), true, (33347/100000)⟩, ⟨areaIndex (2,1,8), true, (21339/62500)⟩, ⟨areaIndex (2,1,7), true, (147061/500000)⟩, ⟨areaIndex (0,4,1), true, (92359/250000)⟩, ⟨areaIndex (0,2,4), true, (45389/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 52, 15, 116, 7, 108, 107], ⟨areaIndex (2,4,7), true, (67617/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [75, 53, 16, 117, 122, 11, 5], ⟨areaIndex (2,7,8), true, (96551/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [76, 54, 17, 118, 15, 38, 5], ⟨areaIndex (4,6,7), true, (27733/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [74, 94, 8, 2, 127, 9], ⟨areaIndex (0,1,7), true, (66919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [75, 95, 9, 3, 75], ⟨areaIndex (2,4,7), false, (489373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [76, 96, 10, 4, 113, 75], ⟨areaIndex (2,5,7), false, (414707/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 97, 11, 5, 77], ⟨areaIndex (2,1,7), false, (513027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [78, 98, 12, 6, 112, 101], ⟨areaIndex (5,1,7), true, (115081/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,1,7), true, (115081/1000000)⟩, ⟨areaIndex (2,1,7), false, (513027/1000000)⟩, ⟨areaIndex (2,5,7), false, (414707/1000000)⟩, ⟨areaIndex (2,4,7), false, (489373/1000000)⟩, ⟨areaIndex (0,1,7), true, (66919/500000)⟩, ⟨areaIndex (4,6,7), true, (27733/200000)⟩, ⟨areaIndex (2,7,8), true, (96551/500000)⟩, ⟨areaIndex (2,4,7), true, (67617/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [78, 10, 111, 34, 79, 102], ⟨areaIndex (4,1,6), false, (605751/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [79, 1, 14, 18, 30, 74], ⟨areaIndex (4,5,7), false, (102791/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [80, 2, 15, 19, 116, 103, 26], ⟨areaIndex (4,7,8), true, (3051/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 25, 112, 114, 118, 10], ⟨areaIndex (2,4,6), true, (34967/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 26, 113, 115, 117, 21], ⟨areaIndex (2,5,6), true, (78809/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [6, 27, 114, 116, 17, 11], ⟨areaIndex (2,6,8), true, (96897/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [7, 28, 115, 117, 120, 30, 3], ⟨areaIndex (4,6,8), true, (1529/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 29, 12, 106, 107, 102, 32], ⟨areaIndex (5,7,9), true, (6381/50000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,7,9), true, (6381/50000)⟩, ⟨areaIndex (4,6,8), true, (1529/15625)⟩, ⟨areaIndex (2,6,8), true, (96897/1000000)⟩, ⟨areaIndex (2,5,6), true, (78809/500000)⟩, ⟨areaIndex (2,4,6), true, (34967/200000)⟩, ⟨areaIndex (4,7,8), true, (3051/31250)⟩, ⟨areaIndex (4,5,7), false, (102791/250000)⟩, ⟨areaIndex (4,1,6), false, (605751/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [11, 6], ⟨areaIndex (2,4,5), false, (78657/125000)⟩⟩, ⟨.polynomial 25, [140, 29, 4], ⟨areaIndex (0,2,5), true, (361781/1000000)⟩⟩, ⟨.polynomial 26, [138, 130, 19], ⟨areaIndex (0,3,8), true, (166333/500000)⟩⟩, ⟨.polynomial 27, [30, 15, 110], ⟨areaIndex (0,4,1), true, (370253/1000000)⟩⟩, ⟨.polynomial 32, [123, 6, 28], ⟨areaIndex (2,1,8), true, (345321/1000000)⟩⟩, ⟨.polynomial 28, [21, 5, 102], ⟨areaIndex (5,6,9), true, (81737/250000)⟩⟩, ⟨.polynomial 33, [125, 20, 1, 123, 15], ⟨areaIndex (2,6,8), true, (97603/1000000)⟩⟩, ⟨.polynomial 9, [130, 116, 129, 117, 6], ⟨areaIndex (4,1,8), true, (60411/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,1,8), true, (60411/500000)⟩, ⟨areaIndex (2,6,8), true, (97603/1000000)⟩, ⟨areaIndex (5,6,9), true, (81737/250000)⟩, ⟨areaIndex (2,1,8), true, (345321/1000000)⟩, ⟨areaIndex (0,4,1), true, (370253/1000000)⟩, ⟨areaIndex (0,3,8), true, (166333/500000)⟩, ⟨areaIndex (0,2,5), true, (361781/1000000)⟩, ⟨areaIndex (2,4,5), false, (78657/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [146, 16, 140, 29, 18], ⟨areaIndex (0,1,7), true, (7169/50000)⟩⟩, ⟨.polynomial 29, [128, 36, 126, 5, 30, 38, 105], ⟨areaIndex (1,6,7), true, (111843/1000000)⟩⟩, ⟨.polynomial 12, [133, 138, 2, 149, 132, 141, 94], ⟨areaIndex (0,4,6), true, (100589/1000000)⟩⟩, ⟨.polynomial 13, [132, 139, 115, 150, 37, 142, 95], ⟨areaIndex (0,5,6), true, (111713/1000000)⟩⟩, ⟨.polynomial 14, [136, 3, 122, 150, 135, 144, 98], ⟨areaIndex (0,4,7), true, (72699/500000)⟩⟩, ⟨.polynomial 15, [134, 125, 117, 87, 8, 127, 96], ⟨areaIndex (2,5,8), true, (71779/500000)⟩⟩, ⟨.polynomial 16, [12, 121, 146, 137, 152, 124, 105], ⟨areaIndex (2,5,7), true, (176159/1000000)⟩⟩, ⟨.polynomial 18, [138, 143, 11, 8, 155, 16, 111], ⟨areaIndex (1,6,8), true, (79551/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,8), true, (79551/500000)⟩, ⟨areaIndex (2,5,7), true, (176159/1000000)⟩, ⟨areaIndex (2,5,8), true, (71779/500000)⟩, ⟨areaIndex (0,4,7), true, (72699/500000)⟩, ⟨areaIndex (0,5,6), true, (111713/1000000)⟩, ⟨areaIndex (0,4,6), true, (100589/1000000)⟩, ⟨areaIndex (1,6,7), true, (111843/1000000)⟩, ⟨areaIndex (0,1,7), true, (7169/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [155, 5, 20], ⟨areaIndex (0,2,4), true, (46053/125000)⟩⟩, ⟨.polynomial 34, [156, 145, 10], ⟨areaIndex (0,2,8), true, (283603/1000000)⟩⟩, ⟨.polynomial 30, [5, 9, 125], ⟨areaIndex (0,4,1), true, (190889/500000)⟩⟩, ⟨.polynomial 31, [138, 136, 9], ⟨areaIndex (2,1,7), true, (297843/1000000)⟩⟩, ⟨.polynomial 21, [139, 13, 4], ⟨areaIndex (2,1,8), true, (69941/200000)⟩⟩, ⟨.polynomial 22, [128, 34, 11], ⟨areaIndex (4,1,6), true, (85877/250000)⟩⟩, ⟨.polynomial 23, [30, 38, 12], ⟨areaIndex (5,1,6), true, (83313/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [119, 27, 12, 162, 20, 148, 135], ⟨areaIndex (3,6,8), true, (153727/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,6,8), true, (153727/1000000)⟩, ⟨areaIndex (5,1,6), true, (83313/250000)⟩, ⟨areaIndex (4,1,6), true, (85877/250000)⟩, ⟨areaIndex (2,1,8), true, (69941/200000)⟩, ⟨areaIndex (2,1,7), true, (297843/1000000)⟩, ⟨areaIndex (0,4,1), true, (190889/500000)⟩, ⟨areaIndex (0,2,8), true, (283603/1000000)⟩, ⟨areaIndex (0,2,4), true, (46053/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [118, 17, 152, 163, 156, 9, 124], ⟨areaIndex (5,6,7), true, (26609/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [115, 33, 16, 157, 8, 149, 148], ⟨areaIndex (2,4,7), true, (17003/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [116, 34, 17, 158, 8, 12, 5], ⟨areaIndex (2,7,8), true, (7881/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [117, 35, 18, 159, 16, 79, 5], ⟨areaIndex (4,6,7), true, (28187/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [115, 135, 8, 2, 115], ⟨areaIndex (2,4,7), false, (121413/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [116, 136, 9, 3, 153, 115], ⟨areaIndex (2,5,7), false, (205231/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [117, 137, 10, 4, 117], ⟨areaIndex (2,1,7), false, (511447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [118, 138, 11, 5, 152, 141], ⟨areaIndex (5,1,7), true, (23121/200000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,1,7), true, (23121/200000)⟩, ⟨areaIndex (2,1,7), false, (511447/1000000)⟩, ⟨areaIndex (2,5,7), false, (205231/500000)⟩, ⟨areaIndex (2,4,7), false, (121413/250000)⟩, ⟨areaIndex (4,6,7), true, (28187/200000)⟩, ⟨areaIndex (2,7,8), true, (7881/40000)⟩, ⟨areaIndex (2,4,7), true, (17003/62500)⟩, ⟨areaIndex (5,6,7), true, (26609/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [118, 9, 151, 35, 119, 142], ⟨areaIndex (4,1,6), false, (120219/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [119, 1, 13, 18, 32, 114], ⟨areaIndex (4,5,7), false, (78939/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [120, 2, 14, 19, 156, 143, 26], ⟨areaIndex (4,7,8), true, (98839/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 25, 152, 154, 158, 9], ⟨areaIndex (2,4,6), true, (175663/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 26, 153, 155, 157, 21], ⟨areaIndex (2,5,6), true, (158227/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [6, 27, 154, 156, 16, 10], ⟨areaIndex (2,6,8), true, (19883/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [7, 28, 155, 157, 160, 30, 3], ⟨areaIndex (4,6,8), true, (1239/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 29, 11, 146, 147, 142, 33], ⟨areaIndex (5,7,9), true, (25839/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,7,9), true, (25839/200000)⟩, ⟨areaIndex (4,6,8), true, (1239/12500)⟩, ⟨areaIndex (2,6,8), true, (19883/200000)⟩, ⟨areaIndex (2,5,6), true, (158227/1000000)⟩, ⟨areaIndex (2,4,6), true, (175663/1000000)⟩, ⟨areaIndex (4,7,8), true, (98839/1000000)⟩, ⟨areaIndex (4,5,7), false, (78939/200000)⟩, ⟨areaIndex (4,1,6), false, (120219/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [11, 6], ⟨areaIndex (2,4,5), false, (617403/1000000)⟩⟩, ⟨.polynomial 25, [180, 29, 4], ⟨areaIndex (0,2,5), true, (18147/50000)⟩⟩, ⟨.polynomial 26, [178, 170, 18], ⟨areaIndex (0,3,8), true, (339727/1000000)⟩⟩, ⟨.polynomial 35, [129, 6, 162], ⟨areaIndex (5,1,6), false, (588103/1000000)⟩⟩, ⟨.polynomial 32, [163, 6, 28], ⟨areaIndex (2,1,8), true, (351517/1000000)⟩⟩, ⟨.polynomial 28, [20, 5, 142], ⟨areaIndex (5,6,9), true, (328631/1000000)⟩⟩, ⟨.polynomial 33, [165, 19, 1, 163, 15], ⟨areaIndex (2,6,8), true, (19949/200000)⟩⟩, ⟨.polynomial 9, [170, 156, 169, 157, 6], ⟨areaIndex (4,1,8), true, (123141/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,1,8), true, (123141/1000000)⟩, ⟨areaIndex (2,6,8), true, (19949/200000)⟩, ⟨areaIndex (5,6,9), true, (328631/1000000)⟩, ⟨areaIndex (2,1,8), true, (351517/1000000)⟩, ⟨areaIndex (5,1,6), false, (588103/1000000)⟩, ⟨areaIndex (0,3,8), true, (339727/1000000)⟩, ⟨areaIndex (0,2,5), true, (18147/50000)⟩, ⟨areaIndex (2,4,5), false, (617403/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [186, 16, 180, 28, 18], ⟨areaIndex (0,1,7), true, (73031/500000)⟩⟩, ⟨.polynomial 29, [168, 36, 166, 30, 29, 38, 145], ⟨areaIndex (1,6,7), true, (57237/500000)⟩⟩, ⟨.polynomial 12, [173, 178, 2, 189, 172, 181, 134], ⟨areaIndex (0,4,6), true, (50423/500000)⟩⟩, ⟨.polynomial 13, [172, 179, 155, 190, 37, 182, 135], ⟨areaIndex (0,5,6), true, (111957/1000000)⟩⟩, ⟨.polynomial 14, [176, 3, 162, 190, 175, 184, 138], ⟨areaIndex (0,4,7), true, (145911/1000000)⟩⟩, ⟨.polynomial 15, [174, 165, 157, 127, 8, 167, 136], ⟨areaIndex (2,5,8), true, (144431/1000000)⟩⟩, ⟨.polynomial 16, [12, 161, 186, 177, 192, 164, 145], ⟨areaIndex (2,5,7), true, (88151/500000)⟩⟩, ⟨.polynomial 18, [178, 183, 36, 8, 195, 16, 151], ⟨areaIndex (1,6,8), true, (162087/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,6,8), true, (162087/1000000)⟩, ⟨areaIndex (2,5,7), true, (88151/500000)⟩, ⟨areaIndex (2,5,8), true, (144431/1000000)⟩, ⟨areaIndex (0,4,7), true, (145911/1000000)⟩, ⟨areaIndex (0,5,6), true, (111957/1000000)⟩, ⟨areaIndex (0,4,6), true, (50423/500000)⟩, ⟨areaIndex (1,6,7), true, (57237/500000)⟩, ⟨areaIndex (0,1,7), true, (73031/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [195, 5, 20], ⟨areaIndex (0,2,4), true, (369509/1000000)⟩⟩, ⟨.polynomial 34, [196, 185, 10], ⟨areaIndex (0,2,8), true, (57149/200000)⟩⟩, ⟨.polynomial 30, [5, 9, 165], ⟨areaIndex (0,4,1), true, (384973/1000000)⟩⟩, ⟨.polynomial 31, [178, 176, 9], ⟨areaIndex (2,1,7), true, (150237/500000)⟩⟩, ⟨.polynomial 21, [179, 13, 4], ⟨areaIndex (2,1,8), true, (22177/62500)⟩⟩, ⟨.polynomial 22, [168, 33, 11], ⟨areaIndex (4,1,6), true, (348409/1000000)⟩⟩, ⟨.polynomial 23, [30, 37, 12], ⟨areaIndex (5,1,6), true, (67303/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [159, 27, 12, 202, 20, 188, 175], ⟨areaIndex (3,6,8), true, (38953/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,6,8), true, (38953/250000)⟩, ⟨areaIndex (5,1,6), true, (67303/200000)⟩, ⟨areaIndex (4,1,6), true, (348409/1000000)⟩, ⟨areaIndex (2,1,8), true, (22177/62500)⟩, ⟨areaIndex (2,1,7), true, (150237/500000)⟩, ⟨areaIndex (0,4,1), true, (384973/1000000)⟩, ⟨areaIndex (0,2,8), true, (57149/200000)⟩, ⟨areaIndex (0,2,4), true, (369509/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [158, 17, 192, 203, 196, 9, 164], ⟨areaIndex (5,6,7), true, (106459/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [155, 33, 16, 197, 8, 189, 188], ⟨areaIndex (2,4,7), true, (272403/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [156, 34, 17, 198, 8, 12, 5], ⟨areaIndex (2,7,8), true, (198831/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [157, 35, 18, 199, 16, 119, 5], ⟨areaIndex (4,6,7), true, (8869/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [155, 175, 8, 2, 155], ⟨areaIndex (2,4,7), false, (483021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [156, 176, 9, 3, 193, 155], ⟨areaIndex (2,5,7), false, (20373/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [157, 177, 10, 4, 157], ⟨areaIndex (2,1,7), false, (127773/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [158, 178, 11, 5, 192, 181], ⟨areaIndex (5,1,7), true, (14497/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,1,7), true, (14497/125000)⟩, ⟨areaIndex (2,1,7), false, (127773/250000)⟩, ⟨areaIndex (2,5,7), false, (20373/50000)⟩, ⟨areaIndex (2,4,7), false, (483021/1000000)⟩, ⟨areaIndex (4,6,7), true, (8869/62500)⟩, ⟨areaIndex (2,7,8), true, (198831/1000000)⟩, ⟨areaIndex (2,4,7), true, (272403/1000000)⟩, ⟨areaIndex (5,6,7), true, (106459/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [158, 9, 191, 35, 159, 182], ⟨areaIndex (4,1,6), false, (600459/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [159, 1, 13, 18, 32, 154], ⟨areaIndex (4,5,7), false, (387593/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [160, 2, 14, 19, 196, 183, 26], ⟨areaIndex (4,7,8), true, (99331/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 25, 192, 194, 198, 9], ⟨areaIndex (2,4,6), true, (175849/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 26, 193, 195, 197, 21], ⟨areaIndex (2,5,6), true, (158363/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [6, 27, 194, 196, 16, 10], ⟨areaIndex (2,6,8), true, (50373/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [7, 28, 195, 197, 200, 30, 3], ⟨areaIndex (4,6,8), true, (24909/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 29, 11, 186, 187, 182, 33], ⟨areaIndex (5,7,9), true, (64747/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,7,9), true, (64747/500000)⟩, ⟨areaIndex (4,6,8), true, (24909/250000)⟩, ⟨areaIndex (2,6,8), true, (50373/500000)⟩, ⟨areaIndex (2,5,6), true, (158363/1000000)⟩, ⟨areaIndex (2,4,6), true, (175849/1000000)⟩, ⟨areaIndex (4,7,8), true, (99331/1000000)⟩, ⟨areaIndex (4,5,7), false, (387593/1000000)⟩, ⟨areaIndex (4,1,6), false, (600459/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [36, 30, 15, 8, 189, 32, 1], ⟨areaIndex (4,7,8), true, (24941/250000)⟩⟩, ⟨.polynomial 24, [12, 7], ⟨areaIndex (2,4,5), false, (24443/40000)⟩⟩, ⟨.polynomial 36, [221, 31, 6], ⟨areaIndex (0,2,4), true, (73939/200000)⟩⟩, ⟨.polynomial 25, [222, 31, 6], ⟨areaIndex (0,2,5), true, (9083/25000)⟩⟩, ⟨.polynomial 26, [220, 212, 20], ⟨areaIndex (0,3,8), true, (85453/250000)⟩⟩, ⟨.polynomial 35, [171, 8, 204], ⟨areaIndex (5,1,6), false, (587967/1000000)⟩⟩, ⟨.polynomial 32, [205, 8, 30], ⟨areaIndex (2,1,8), true, (355833/1000000)⟩⟩, ⟨.polynomial 37, [194, 19, 37], ⟨areaIndex (4,1,6), true, (174689/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,1,6), true, (174689/500000)⟩, ⟨areaIndex (2,1,8), true, (355833/1000000)⟩, ⟨areaIndex (5,1,6), false, (587967/1000000)⟩, ⟨areaIndex (0,3,8), true, (85453/250000)⟩, ⟨areaIndex (0,2,5), true, (9083/25000)⟩, ⟨areaIndex (0,2,4), true, (73939/200000)⟩, ⟨areaIndex (2,4,5), false, (24443/40000)⟩, ⟨areaIndex (4,7,8), true, (24941/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 28, [23, 8, 185], ⟨areaIndex (5,6,9), true, (328953/1000000)⟩⟩, ⟨.polynomial 33, [208, 22, 2, 206, 18], ⟨areaIndex (2,6,8), true, (1577/15625)⟩⟩, ⟨.polynomial 38, [7, 9, 37, 212, 21], ⟨areaIndex (0,4,8), true, (2089/20000)⟩⟩, ⟨.polynomial 9, [214, 200, 213, 201, 9], ⟨areaIndex (4,1,8), true, (1944/15625)⟩⟩, ⟨.polynomial 11, [230, 20, 224, 32, 22], ⟨areaIndex (0,1,7), true, (147993/1000000)⟩⟩, ⟨.polynomial 29, [212, 40, 210, 34, 33, 42, 189], ⟨areaIndex (1,6,7), true, (115469/1000000)⟩⟩, ⟨.polynomial 12, [217, 222, 2, 233, 216, 225, 178], ⟨areaIndex (0,4,6), true, (100987/1000000)⟩⟩, ⟨.polynomial 13, [216, 223, 199, 234, 41, 226, 179], ⟨areaIndex (0,5,6), true, (56027/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,6), true, (56027/500000)⟩, ⟨areaIndex (0,4,6), true, (100987/1000000)⟩, ⟨areaIndex (1,6,7), true, (115469/1000000)⟩, ⟨areaIndex (0,1,7), true, (147993/1000000)⟩, ⟨areaIndex (4,1,8), true, (1944/15625)⟩, ⟨areaIndex (0,4,8), true, (2089/20000)⟩, ⟨areaIndex (2,6,8), true, (1577/15625)⟩, ⟨areaIndex (5,6,9), true, (328953/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 14, [220, 3, 206, 234, 219, 228, 182], ⟨areaIndex (0,4,7), true, (146281/1000000)⟩⟩, ⟨.polynomial 15, [218, 209, 201, 171, 10, 211, 180], ⟨areaIndex (2,5,8), true, (145039/1000000)⟩⟩, ⟨.polynomial 16, [14, 205, 230, 221, 236, 208, 189], ⟨areaIndex (2,5,7), true, (176349/1000000)⟩⟩, ⟨.polynomial 39, [211, 230, 8, 210, 14, 11, 192], ⟨areaIndex (1,6,8), true, (513/3125)⟩⟩, ⟨.polynomial 19, [239, 5, 24], ⟨areaIndex (0,2,4), true, (92459/250000)⟩⟩, ⟨.polynomial 34, [240, 229, 11], ⟨areaIndex (0,2,8), true, (17933/62500)⟩⟩, ⟨.polynomial 30, [5, 9, 209], ⟨areaIndex (0,4,1), true, (193637/500000)⟩⟩, ⟨.polynomial 31, [222, 220, 9], ⟨areaIndex (2,1,7), true, (301469/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,1,7), true, (301469/1000000)⟩, ⟨areaIndex (0,4,1), true, (193637/500000)⟩, ⟨areaIndex (0,2,8), true, (17933/62500)⟩, ⟨areaIndex (0,2,4), true, (92459/250000)⟩, ⟨areaIndex (1,6,8), true, (513/3125)⟩, ⟨areaIndex (2,5,7), true, (176349/1000000)⟩, ⟨areaIndex (2,5,8), true, (145039/1000000)⟩, ⟨areaIndex (0,4,7), true, (146281/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [223, 14, 4], ⟨areaIndex (2,1,8), true, (44761/125000)⟩⟩, ⟨.polynomial 22, [212, 37, 11], ⟨areaIndex (4,1,6), true, (350373/1000000)⟩⟩, ⟨.polynomial 23, [34, 41, 12], ⟨areaIndex (5,1,6), true, (21119/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [203, 31, 12, 246, 22, 232, 219], ⟨areaIndex (3,6,8), true, (15641/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [202, 18, 236, 247, 240, 9, 208], ⟨areaIndex (5,6,7), true, (106467/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [199, 37, 16, 241, 8, 233, 232], ⟨areaIndex (2,4,7), true, (136289/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [200, 38, 17, 242, 8, 12, 5], ⟨areaIndex (2,7,8), true, (199993/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [201, 39, 18, 243, 16, 163, 5], ⟨areaIndex (4,6,7), true, (142351/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,7), true, (142351/1000000)⟩, ⟨areaIndex (2,7,8), true, (199993/1000000)⟩, ⟨areaIndex (2,4,7), true, (136289/500000)⟩, ⟨areaIndex (5,6,7), true, (106467/1000000)⟩, ⟨areaIndex (3,6,8), true, (15641/100000)⟩, ⟨areaIndex (5,1,6), true, (21119/62500)⟩, ⟨areaIndex (4,1,6), true, (350373/1000000)⟩, ⟨areaIndex (2,1,8), true, (44761/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [199, 219, 8, 2, 199], ⟨areaIndex (2,4,7), false, (241013/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [200, 220, 9, 3, 237, 199], ⟨areaIndex (2,5,7), false, (16253/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [201, 221, 10, 4, 201], ⟨areaIndex (2,1,7), false, (510917/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [202, 222, 11, 5, 236, 225], ⟨areaIndex (5,1,7), true, (29029/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [202, 9, 235, 39, 203, 226], ⟨areaIndex (4,1,6), false, (600317/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [203, 1, 13, 18, 35, 198], ⟨areaIndex (4,5,7), false, (384133/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [3, 24, 235, 237, 241, 8], ⟨areaIndex (2,4,6), true, (175941/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [4, 25, 236, 238, 240, 20], ⟨areaIndex (2,5,6), true, (6337/40000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,6), true, (6337/40000)⟩, ⟨areaIndex (2,4,6), true, (175941/1000000)⟩, ⟨areaIndex (4,5,7), false, (384133/1000000)⟩, ⟨areaIndex (4,1,6), false, (600317/1000000)⟩, ⟨areaIndex (5,1,7), true, (29029/250000)⟩, ⟨areaIndex (2,1,7), false, (510917/1000000)⟩, ⟨areaIndex (2,5,7), false, (16253/40000)⟩, ⟨areaIndex (2,4,7), false, (241013/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [5, 26, 237, 239, 15, 9], ⟨areaIndex (2,6,8), true, (20317/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [6, 27, 238, 240, 243, 29, 40], ⟨areaIndex (4,6,8), true, (99949/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 28, 10, 229, 230, 225, 33], ⟨areaIndex (5,7,9), true, (129553/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [37, 29, 14, 7, 232, 31, 1], ⟨areaIndex (4,7,8), true, (100061/1000000)⟩⟩, ⟨.polynomial 24, [11, 6], ⟨areaIndex (2,4,5), false, (608377/1000000)⟩⟩, ⟨.polynomial 36, [264, 30, 6], ⟨areaIndex (0,2,4), true, (46241/125000)⟩⟩, ⟨.polynomial 25, [265, 30, 6], ⟨areaIndex (0,2,5), true, (363479/1000000)⟩⟩, ⟨.polynomial 26, [263, 255, 19], ⟨areaIndex (0,3,8), true, (34241/100000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,8), true, (34241/100000)⟩, ⟨areaIndex (0,2,5), true, (363479/1000000)⟩, ⟨areaIndex (0,2,4), true, (46241/125000)⟩, ⟨areaIndex (2,4,5), false, (608377/1000000)⟩, ⟨areaIndex (4,7,8), true, (100061/1000000)⟩, ⟨areaIndex (5,7,9), true, (129553/1000000)⟩, ⟨areaIndex (4,6,8), true, (99949/1000000)⟩, ⟨areaIndex (2,6,8), true, (20317/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [214, 8, 247], ⟨areaIndex (5,1,6), false, (117581/200000)⟩⟩, ⟨.polynomial 32, [248, 8, 29], ⟨areaIndex (2,1,8), true, (71749/200000)⟩⟩, ⟨.polynomial 37, [237, 18, 36], ⟨areaIndex (4,1,6), true, (17541/50000)⟩⟩, ⟨.polynomial 28, [22, 8, 228], ⟨areaIndex (5,6,9), true, (16451/50000)⟩⟩, ⟨.polynomial 33, [251, 21, 2, 249, 17], ⟨areaIndex (2,6,8), true, (12713/125000)⟩⟩, ⟨.polynomial 38, [7, 9, 36, 255, 20], ⟨areaIndex (0,4,8), true, (52507/500000)⟩⟩, ⟨.polynomial 9, [257, 243, 256, 244, 9], ⟨areaIndex (4,1,8), true, (15621/125000)⟩⟩, ⟨.polynomial 11, [273, 19, 267, 31, 21], ⟨areaIndex (0,1,7), true, (14873/100000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,1,7), true, (14873/100000)⟩, ⟨areaIndex (4,1,8), true, (15621/125000)⟩, ⟨areaIndex (0,4,8), true, (52507/500000)⟩, ⟨areaIndex (2,6,8), true, (12713/125000)⟩, ⟨areaIndex (5,6,9), true, (16451/50000)⟩, ⟨areaIndex (4,1,6), true, (17541/50000)⟩, ⟨areaIndex (2,1,8), true, (71749/200000)⟩, ⟨areaIndex (5,1,6), false, (117581/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [255, 39, 253, 33, 32, 41, 232], ⟨areaIndex (1,6,7), true, (29009/250000)⟩⟩, ⟨.polynomial 12, [260, 265, 2, 276, 259, 268, 221], ⟨areaIndex (0,4,6), true, (12631/125000)⟩⟩, ⟨.polynomial 13, [259, 266, 242, 277, 40, 269, 222], ⟨areaIndex (0,5,6), true, (112121/1000000)⟩⟩, ⟨.polynomial 14, [263, 3, 249, 277, 262, 271, 225], ⟨areaIndex (0,4,7), true, (73211/500000)⟩⟩, ⟨.polynomial 15, [261, 252, 244, 214, 10, 254, 223], ⟨areaIndex (2,5,8), true, (145449/1000000)⟩⟩, ⟨.polynomial 16, [14, 248, 273, 264, 279, 251, 232], ⟨areaIndex (2,5,7), true, (11023/62500)⟩⟩, ⟨.polynomial 39, [254, 273, 8, 253, 14, 11, 235], ⟨areaIndex (1,6,8), true, (165059/1000000)⟩⟩, ⟨.polynomial 19, [282, 5, 24], ⟨areaIndex (0,2,4), true, (369989/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,2,4), true, (369989/1000000)⟩, ⟨areaIndex (1,6,8), true, (165059/1000000)⟩, ⟨areaIndex (2,5,7), true, (11023/62500)⟩, ⟨areaIndex (2,5,8), true, (145449/1000000)⟩, ⟨areaIndex (0,4,7), true, (73211/500000)⟩, ⟨areaIndex (0,5,6), true, (112121/1000000)⟩, ⟨areaIndex (0,4,6), true, (12631/125000)⟩, ⟨areaIndex (1,6,7), true, (29009/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [283, 272, 11], ⟨areaIndex (0,2,8), true, (35963/125000)⟩⟩, ⟨.polynomial 30, [5, 9, 252], ⟨areaIndex (0,4,1), true, (48519/125000)⟩⟩, ⟨.polynomial 31, [265, 263, 9], ⟨areaIndex (2,1,7), true, (75509/250000)⟩⟩, ⟨.polynomial 21, [266, 14, 4], ⟨areaIndex (2,1,8), true, (359763/1000000)⟩⟩, ⟨.polynomial 22, [255, 36, 11], ⟨areaIndex (4,1,6), true, (351387/1000000)⟩⟩, ⟨.polynomial 23, [33, 40, 12], ⟨areaIndex (5,1,6), true, (338619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [246, 31, 12, 289, 22, 275, 262], ⟨areaIndex (3,6,8), true, (39149/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [245, 18, 279, 290, 283, 9, 251], ⟨areaIndex (5,6,7), true, (10647/100000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,6,7), true, (10647/100000)⟩, ⟨areaIndex (3,6,8), true, (39149/250000)⟩, ⟨areaIndex (5,1,6), true, (338619/1000000)⟩, ⟨areaIndex (4,1,6), true, (351387/1000000)⟩, ⟨areaIndex (2,1,8), true, (359763/1000000)⟩, ⟨areaIndex (2,1,7), true, (75509/250000)⟩, ⟨areaIndex (0,4,1), true, (48519/125000)⟩, ⟨areaIndex (0,2,8), true, (35963/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [242, 36, 16, 284, 8, 276, 275], ⟨areaIndex (2,4,7), true, (272649/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [243, 37, 17, 285, 8, 12, 5], ⟨areaIndex (2,7,8), true, (50169/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [244, 38, 18, 286, 16, 206, 5], ⟨areaIndex (4,6,7), true, (35641/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [242, 262, 8, 2, 242], ⟨areaIndex (2,4,7), false, (481459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [243, 263, 9, 3, 280, 242], ⟨areaIndex (2,5,7), false, (202839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [244, 264, 10, 4, 244], ⟨areaIndex (2,1,7), false, (255423/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [245, 265, 11, 5, 279, 268], ⟨areaIndex (5,1,7), true, (29049/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [245, 9, 278, 39, 246, 269], ⟨areaIndex (4,1,6), false, (150063/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,1,6), false, (150063/250000)⟩, ⟨areaIndex (5,1,7), true, (29049/250000)⟩, ⟨areaIndex (2,1,7), false, (255423/500000)⟩, ⟨areaIndex (2,5,7), false, (202839/500000)⟩, ⟨areaIndex (2,4,7), false, (481459/1000000)⟩, ⟨areaIndex (4,6,7), true, (35641/250000)⟩, ⟨areaIndex (2,7,8), true, (50169/250000)⟩, ⟨areaIndex (2,4,7), true, (272649/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [246, 1, 13, 18, 35, 241], ⟨areaIndex (4,5,7), false, (382559/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [3, 24, 278, 280, 284, 8], ⟨areaIndex (2,4,6), true, (175979/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [4, 25, 279, 281, 283, 20], ⟨areaIndex (2,5,6), true, (158451/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [5, 26, 280, 282, 15, 9], ⟨areaIndex (2,6,8), true, (25507/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [6, 27, 281, 283, 286, 29, 40], ⟨areaIndex (4,6,8), true, (20021/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 28, 10, 272, 273, 268, 33], ⟨areaIndex (5,7,9), true, (129567/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [37, 29, 14, 7, 275, 31, 1], ⟨areaIndex (4,7,8), true, (100193/1000000)⟩⟩, ⟨.polynomial 24, [11, 6], ⟨areaIndex (2,4,5), false, (607009/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,4,5), false, (607009/1000000)⟩, ⟨areaIndex (4,7,8), true, (100193/1000000)⟩, ⟨areaIndex (5,7,9), true, (129567/1000000)⟩, ⟨areaIndex (4,6,8), true, (20021/200000)⟩, ⟨areaIndex (2,6,8), true, (25507/250000)⟩, ⟨areaIndex (2,5,6), true, (158451/1000000)⟩, ⟨areaIndex (2,4,6), true, (175979/1000000)⟩, ⟨areaIndex (4,5,7), false, (382559/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [307, 30, 6], ⟨areaIndex (0,2,4), true, (370027/1000000)⟩⟩, ⟨.polynomial 25, [308, 30, 6], ⟨areaIndex (0,2,5), true, (90893/250000)⟩⟩, ⟨.polynomial 26, [306, 298, 19], ⟨areaIndex (0,3,8), true, (85649/250000)⟩⟩, ⟨.polynomial 32, [290, 7, 28], ⟨areaIndex (2,1,8), true, (360087/1000000)⟩⟩, ⟨.polynomial 37, [279, 17, 35], ⟨areaIndex (4,1,6), true, (879/2500)⟩⟩, ⟨.polynomial 28, [21, 7, 270], ⟨areaIndex (5,6,9), true, (329037/1000000)⟩⟩, ⟨.polynomial 33, [293, 20, 2, 291, 16], ⟨areaIndex (2,6,8), true, (102087/1000000)⟩⟩, ⟨.polynomial 38, [6, 8, 35, 297, 19], ⟨areaIndex (0,4,8), true, (52643/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,8), true, (52643/500000)⟩, ⟨areaIndex (2,6,8), true, (102087/1000000)⟩, ⟨areaIndex (5,6,9), true, (329037/1000000)⟩, ⟨areaIndex (4,1,6), true, (879/2500)⟩, ⟨areaIndex (2,1,8), true, (360087/1000000)⟩, ⟨areaIndex (0,3,8), true, (85649/250000)⟩, ⟨areaIndex (0,2,5), true, (90893/250000)⟩, ⟨areaIndex (0,2,4), true, (370027/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 9, [299, 285, 298, 286, 8], ⟨areaIndex (4,1,8), true, (501/4000)⟩⟩, ⟨.polynomial 11, [315, 18, 309, 30, 20], ⟨areaIndex (0,1,7), true, (4661/31250)⟩⟩, ⟨.polynomial 29, [297, 38, 295, 32, 31, 40, 274], ⟨areaIndex (1,6,7), true, (116283/1000000)⟩⟩, ⟨.polynomial 12, [302, 307, 2, 318, 301, 310, 263], ⟨areaIndex (0,4,6), true, (101079/1000000)⟩⟩, ⟨.polynomial 13, [301, 308, 284, 319, 39, 311, 264], ⟨areaIndex (0,5,6), true, (112167/1000000)⟩⟩, ⟨.polynomial 14, [305, 3, 291, 319, 304, 313, 267], ⟨areaIndex (0,4,7), true, (146503/1000000)⟩⟩, ⟨.polynomial 15, [303, 294, 286, 256, 10, 296, 265], ⟨areaIndex (2,5,8), true, (72819/500000)⟩⟩, ⟨.polynomial 16, [13, 290, 315, 306, 321, 293, 274], ⟨areaIndex (2,5,7), true, (8819/50000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,7), true, (8819/50000)⟩, ⟨areaIndex (2,5,8), true, (72819/500000)⟩, ⟨areaIndex (0,4,7), true, (146503/1000000)⟩, ⟨areaIndex (0,5,6), true, (112167/1000000)⟩, ⟨areaIndex (0,4,6), true, (101079/1000000)⟩, ⟨areaIndex (1,6,7), true, (116283/1000000)⟩, ⟨areaIndex (0,1,7), true, (4661/31250)⟩, ⟨areaIndex (4,1,8), true, (501/4000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 39, [296, 315, 8, 295, 13, 11, 277], ⟨areaIndex (1,6,8), true, (82743/500000)⟩⟩, ⟨.polynomial 19, [324, 5, 23], ⟨areaIndex (0,2,4), true, (185029/500000)⟩⟩, ⟨.polynomial 34, [325, 314, 11], ⟨areaIndex (0,2,8), true, (288087/1000000)⟩⟩, ⟨.polynomial 30, [5, 9, 294], ⟨areaIndex (0,4,1), true, (77731/200000)⟩⟩, ⟨.polynomial 31, [307, 305, 9], ⟨areaIndex (2,1,7), true, (302283/1000000)⟩⟩, ⟨.polynomial 21, [308, 14, 4], ⟨areaIndex (2,1,8), true, (360573/1000000)⟩⟩, ⟨.polynomial 22, [297, 35, 11], ⟨areaIndex (4,1,6), true, (351847/1000000)⟩⟩, ⟨.polynomial 23, [32, 39, 12], ⟨areaIndex (5,1,6), true, (338949/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (5,1,6), true, (338949/1000000)⟩, ⟨areaIndex (4,1,6), true, (351847/1000000)⟩, ⟨areaIndex (2,1,8), true, (360573/1000000)⟩, ⟨areaIndex (2,1,7), true, (302283/1000000)⟩, ⟨areaIndex (0,4,1), true, (77731/200000)⟩, ⟨areaIndex (0,2,8), true, (288087/1000000)⟩, ⟨areaIndex (0,2,4), true, (185029/500000)⟩, ⟨areaIndex (1,6,8), true, (82743/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [288, 30, 12, 331, 21, 317, 304], ⟨areaIndex (3,6,8), true, (156657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [287, 18, 321, 332, 325, 9, 293], ⟨areaIndex (5,6,7), true, (13309/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [284, 35, 16, 326, 8, 318, 317], ⟨areaIndex (2,4,7), true, (136343/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [285, 36, 17, 327, 8, 12, 5], ⟨areaIndex (2,7,8), true, (201003/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [286, 37, 18, 328, 16, 248, 5], ⟨areaIndex (4,6,7), true, (71333/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [284, 304, 8, 2, 284], ⟨areaIndex (2,4,7), false, (120303/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [285, 305, 9, 3, 322, 284], ⟨areaIndex (2,5,7), false, (101349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [286, 306, 10, 4, 286], ⟨areaIndex (2,1,7), false, (510809/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,1,7), false, (510809/1000000)⟩, ⟨areaIndex (2,5,7), false, (101349/250000)⟩, ⟨areaIndex (2,4,7), false, (120303/250000)⟩, ⟨areaIndex (4,6,7), true, (71333/500000)⟩, ⟨areaIndex (2,7,8), true, (201003/1000000)⟩, ⟨areaIndex (2,4,7), true, (136343/500000)⟩, ⟨areaIndex (5,6,7), true, (13309/125000)⟩, ⟨areaIndex (3,6,8), true, (156657/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [287, 307, 11, 5, 321, 310], ⟨areaIndex (5,1,7), true, (11623/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [287, 9, 320, 38, 288, 311], ⟨areaIndex (4,1,6), false, (24009/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [288, 1, 13, 18, 34, 283], ⟨areaIndex (4,5,7), false, (11931/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [3, 24, 320, 322, 326, 8], ⟨areaIndex (2,4,6), true, (87999/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [4, 25, 321, 323, 325, 20], ⟨areaIndex (2,5,6), true, (2476/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [5, 26, 322, 324, 15, 9], ⟨areaIndex (2,6,8), true, (51121/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 27, 9, 313, 314, 309, 32], ⟨areaIndex (5,7,9), true, (32393/250000)⟩⟩, ⟨.polynomial 24, [9, 4], ⟨areaIndex (2,4,5), false, (606381/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,4,5), false, (606381/1000000)⟩, ⟨areaIndex (5,7,9), true, (32393/250000)⟩, ⟨areaIndex (2,6,8), true, (51121/500000)⟩, ⟨areaIndex (2,5,6), true, (2476/15625)⟩, ⟨areaIndex (2,4,6), true, (87999/500000)⟩, ⟨areaIndex (4,5,7), false, (11931/31250)⟩, ⟨areaIndex (4,1,6), false, (24009/40000)⟩, ⟨areaIndex (5,1,7), true, (11623/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 25, [347, 27, 3], ⟨areaIndex (0,2,5), true, (363631/1000000)⟩⟩, ⟨.polynomial 26, [345, 337, 16], ⟨areaIndex (0,3,8), true, (342657/1000000)⟩⟩, ⟨.polynomial 32, [329, 4, 25], ⟨areaIndex (2,1,8), true, (45091/125000)⟩⟩, ⟨.polynomial 28, [17, 4, 308], ⟨areaIndex (5,6,9), true, (82261/250000)⟩⟩, ⟨.polynomial 33, [331, 16, 1, 329, 12], ⟨areaIndex (2,6,8), true, (102271/1000000)⟩⟩, ⟨.polynomial 9, [336, 322, 335, 323, 5], ⟨areaIndex (4,1,8), true, (6269/50000)⟩⟩, ⟨.polynomial 11, [352, 13, 346, 25, 15], ⟨areaIndex (0,1,7), true, (18667/125000)⟩⟩, ⟨.polynomial 29, [334, 33, 332, 27, 26, 35, 311], ⟨areaIndex (1,6,7), true, (116411/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,6,7), true, (116411/1000000)⟩, ⟨areaIndex (0,1,7), true, (18667/125000)⟩, ⟨areaIndex (4,1,8), true, (6269/50000)⟩, ⟨areaIndex (2,6,8), true, (102271/1000000)⟩, ⟨areaIndex (5,6,9), true, (82261/250000)⟩, ⟨areaIndex (2,1,8), true, (45091/125000)⟩, ⟨areaIndex (0,3,8), true, (342657/1000000)⟩, ⟨areaIndex (0,2,5), true, (363631/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 12, [339, 344, 2, 355, 338, 347, 300], ⟨areaIndex (0,4,6), true, (50547/500000)⟩⟩, ⟨.polynomial 13, [338, 345, 321, 356, 34, 348, 301], ⟨areaIndex (0,5,6), true, (28047/250000)⟩⟩, ⟨.polynomial 14, [342, 3, 328, 356, 341, 350, 304], ⟨areaIndex (0,4,7), true, (73269/500000)⟩⟩, ⟨.polynomial 15, [340, 331, 323, 293, 8, 333, 302], ⟨areaIndex (2,5,8), true, (145729/1000000)⟩⟩, ⟨.polynomial 16, [11, 327, 352, 343, 358, 330, 311], ⟨areaIndex (2,5,7), true, (176387/1000000)⟩⟩, ⟨.polynomial 19, [360, 4, 17], ⟨areaIndex (0,2,4), true, (92523/250000)⟩⟩, ⟨.polynomial 30, [3, 7, 329], ⟨areaIndex (0,4,1), true, (194437/500000)⟩⟩, ⟨.polynomial 31, [342, 340, 7], ⟨areaIndex (2,1,7), true, (302411/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,1,7), true, (302411/1000000)⟩, ⟨areaIndex (0,4,1), true, (194437/500000)⟩, ⟨areaIndex (0,2,4), true, (92523/250000)⟩, ⟨areaIndex (2,5,7), true, (176387/1000000)⟩, ⟨areaIndex (2,5,8), true, (145729/1000000)⟩, ⟨areaIndex (0,4,7), true, (73269/500000)⟩, ⟨areaIndex (0,5,6), true, (28047/250000)⟩, ⟨areaIndex (0,4,6), true, (50547/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 22, [331, 27, 8], ⟨areaIndex (4,1,6), true, (352077/1000000)⟩⟩, ⟨.polynomial 23, [24, 31, 9], ⟨areaIndex (5,1,6), true, (339113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [322, 22, 9, 365, 16, 351, 338], ⟨areaIndex (3,6,8), true, (156679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [321, 14, 355, 366, 359, 6, 327], ⟨areaIndex (5,6,7), true, (106473/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [318, 27, 13, 360, 6, 352, 351], ⟨areaIndex (2,4,7), true, (272703/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [319, 28, 14, 361, 12, 281, 4], ⟨areaIndex (4,6,7), true, (35679/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [317, 337, 6, 1, 317], ⟨areaIndex (2,4,7), false, (120271/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [318, 338, 7, 2, 355, 317], ⟨areaIndex (2,5,7), false, (1621/4000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,7), false, (1621/4000)⟩, ⟨areaIndex (2,4,7), false, (120271/250000)⟩, ⟨areaIndex (4,6,7), true, (35679/250000)⟩, ⟨areaIndex (2,4,7), true, (272703/1000000)⟩, ⟨areaIndex (5,6,7), true, (106473/1000000)⟩, ⟨areaIndex (3,6,8), true, (156679/1000000)⟩, ⟨areaIndex (5,1,6), true, (339113/1000000)⟩, ⟨areaIndex (4,1,6), true, (352077/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [319, 339, 8, 3, 319], ⟨areaIndex (2,1,7), false, (63849/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [320, 340, 9, 4, 354, 343], ⟨areaIndex (5,1,7), true, (116249/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [320, 8, 353, 29, 321, 344], ⟨areaIndex (4,1,6), false, (600211/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [321, 1, 11, 14, 27, 316], ⟨areaIndex (4,5,7), false, (38143/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [3, 20, 353, 355, 359, 7], ⟨areaIndex (2,4,6), true, (176007/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [4, 21, 354, 356, 358, 16], ⟨areaIndex (2,5,6), true, (158471/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 22, 8, 345, 346, 341, 26], ⟨areaIndex (5,7,9), true, (129573/1000000)⟩⟩, ⟨.polynomial 24, [8, 3], ⟨areaIndex (2,4,5), false, (60607/100000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,4,5), false, (60607/100000)⟩, ⟨areaIndex (5,7,9), true, (129573/1000000)⟩, ⟨areaIndex (2,5,6), true, (158471/1000000)⟩, ⟨areaIndex (2,4,6), true, (176007/1000000)⟩, ⟨areaIndex (4,5,7), false, (38143/100000)⟩, ⟨areaIndex (4,1,6), false, (600211/1000000)⟩, ⟨areaIndex (5,1,7), true, (116249/1000000)⟩, ⟨areaIndex (2,1,7), false, (63849/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [379, 22, 2], ⟨areaIndex (0,2,5), true, (363659/1000000)⟩⟩, ⟨.polynomial 26, [377, 369, 14], ⟨areaIndex (0,3,8), true, (342679/1000000)⟩⟩, ⟨.polynomial 28, [14, 3, 339], ⟨areaIndex (5,6,9), true, (164523/500000)⟩⟩, ⟨.polynomial 9, [366, 352, 365, 353, 3], ⟨areaIndex (4,1,8), true, (31361/250000)⟩⟩, ⟨.polynomial 11, [382, 10, 376, 20, 12], ⟨areaIndex (0,1,7), true, (18679/125000)⟩⟩, ⟨.polynomial 29, [364, 26, 362, 22, 21, 28, 341], ⟨areaIndex (1,6,7), true, (116471/1000000)⟩⟩, ⟨.polynomial 12, [369, 374, 2, 385, 368, 377, 330], ⟨areaIndex (0,4,6), true, (101101/1000000)⟩⟩, ⟨.polynomial 13, [368, 375, 351, 386, 27, 378, 331], ⟨areaIndex (0,5,6), true, (56099/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,5,6), true, (56099/500000)⟩, ⟨areaIndex (0,4,6), true, (101101/1000000)⟩, ⟨areaIndex (1,6,7), true, (116471/1000000)⟩, ⟨areaIndex (0,1,7), true, (18679/125000)⟩, ⟨areaIndex (4,1,8), true, (31361/250000)⟩, ⟨areaIndex (5,6,9), true, (164523/500000)⟩, ⟨areaIndex (0,3,8), true, (342679/1000000)⟩, ⟨areaIndex (0,2,5), true, (363659/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 14, [372, 3, 358, 386, 371, 380, 334], ⟨areaIndex (0,4,7), true, (36639/250000)⟩⟩, ⟨.polynomial 16, [8, 356, 381, 372, 387, 359, 340], ⟨areaIndex (2,5,7), true, (176391/1000000)⟩⟩, ⟨.polynomial 19, [389, 3, 13], ⟨areaIndex (0,2,4), true, (92527/250000)⟩⟩, ⟨.polynomial 30, [2, 6, 358], ⟨areaIndex (0,4,1), true, (97247/250000)⟩⟩, ⟨.polynomial 31, [371, 369, 6], ⟨areaIndex (2,1,7), true, (302471/1000000)⟩⟩, ⟨.polynomial 22, [360, 23, 7], ⟨areaIndex (4,1,6), true, (352187/1000000)⟩⟩, ⟨.polynomial 23, [20, 26, 8], ⟨areaIndex (5,1,6), true, (339193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [351, 18, 8, 394, 13, 380, 367], ⟨areaIndex (3,6,8), true, (9793/62500)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,6,8), true, (9793/62500)⟩, ⟨areaIndex (5,1,6), true, (339193/1000000)⟩, ⟨areaIndex (4,1,6), true, (352187/1000000)⟩, ⟨areaIndex (2,1,7), true, (302471/1000000)⟩, ⟨areaIndex (0,4,1), true, (97247/250000)⟩, ⟨areaIndex (0,2,4), true, (92527/250000)⟩, ⟨areaIndex (2,5,7), true, (176391/1000000)⟩, ⟨areaIndex (0,4,7), true, (36639/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [346, 22, 11, 388, 5, 380, 379], ⟨areaIndex (2,4,7), true, (34089/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [347, 23, 12, 389, 10, 309, 3], ⟨areaIndex (4,6,7), true, (7137/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [345, 365, 5, 1, 345], ⟨areaIndex (2,4,7), false, (7516/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [346, 366, 6, 2, 383, 345], ⟨areaIndex (2,5,7), false, (405181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [347, 367, 7, 3, 347], ⟨areaIndex (2,1,7), false, (510783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [348, 368, 8, 4, 382, 371], ⟨areaIndex (5,1,7), true, (116257/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [348, 7, 381, 24, 349, 372], ⟨areaIndex (4,1,6), false, (150051/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, true⟩, [349, 1, 10, 13, 23, 344], ⟨areaIndex (4,5,7), false, (95313/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,5,7), false, (95313/250000)⟩, ⟨areaIndex (4,1,6), false, (150051/250000)⟩, ⟨areaIndex (5,1,7), true, (116257/1000000)⟩, ⟨areaIndex (2,1,7), false, (510783/1000000)⟩, ⟨areaIndex (2,5,7), false, (405181/1000000)⟩, ⟨areaIndex (2,4,7), false, (7516/15625)⟩, ⟨areaIndex (4,6,7), true, (7137/50000)⟩, ⟨areaIndex (2,4,7), true, (34089/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [3, 18, 381, 383, 387, 7], ⟨areaIndex (2,4,6), true, (44003/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [4, 19, 382, 384, 386, 15], ⟨areaIndex (2,5,6), true, (6339/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 20, 8, 373, 374, 369, 23], ⟨areaIndex (5,7,9), true, (64787/500000)⟩⟩, ⟨.polynomial 24, [8, 3], ⟨areaIndex (2,4,5), false, (605921/1000000)⟩⟩, ⟨.polynomial 25, [407, 20, 2], ⟨areaIndex (0,2,5), true, (363673/1000000)⟩⟩, ⟨.polynomial 26, [405, 397, 13], ⟨areaIndex (0,3,8), true, (10709/31250)⟩⟩, ⟨.polynomial 28, [42, 3, 367], ⟨areaIndex (5,6,9), true, (329047/1000000)⟩⟩, ⟨.polynomial 9, [394, 380, 393, 381, 3], ⟨areaIndex (4,1,8), true, (5019/40000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (4,1,8), true, (5019/40000)⟩, ⟨areaIndex (5,6,9), true, (329047/1000000)⟩, ⟨areaIndex (0,3,8), true, (10709/31250)⟩, ⟨areaIndex (0,2,5), true, (363673/1000000)⟩, ⟨areaIndex (2,4,5), false, (605921/1000000)⟩, ⟨areaIndex (5,7,9), true, (64787/500000)⟩, ⟨areaIndex (2,5,6), true, (6339/40000)⟩, ⟨areaIndex (2,4,6), true, (44003/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 11, [410, 10, 404, 19, 12], ⟨areaIndex (0,1,7), true, (149477/1000000)⟩⟩, ⟨.polynomial 40, [411, 6, 405, 388, 13], ⟨areaIndex (0,7,9), true, (13821/125000)⟩⟩, ⟨.polynomial 29, [393, 25, 391, 22, 21, 27, 370], ⟨areaIndex (1,6,7), true, (116501/1000000)⟩⟩, ⟨.polynomial 12, [398, 403, 3, 414, 397, 406, 359], ⟨areaIndex (0,4,6), true, (6319/62500)⟩⟩, ⟨.polynomial 16, [7, 383, 408, 399, 414, 386, 367], ⟨areaIndex (2,5,7), true, (22049/125000)⟩⟩, ⟨.polynomial 41, [351, 2, 390, 394, 404, 19, 364], ⟨areaIndex (3,6,7), true, (52399/500000)⟩⟩, ⟨.polynomial 19, [417, 2, 13], ⟨areaIndex (0,2,4), true, (92529/250000)⟩⟩, ⟨.polynomial 42, [415, 408, 1], ⟨areaIndex (0,3,7), true, (145399/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,7), true, (145399/500000)⟩, ⟨areaIndex (0,2,4), true, (92529/250000)⟩, ⟨areaIndex (3,6,7), true, (52399/500000)⟩, ⟨areaIndex (2,5,7), true, (22049/125000)⟩, ⟨areaIndex (0,4,6), true, (6319/62500)⟩, ⟨areaIndex (1,6,7), true, (116501/1000000)⟩, ⟨areaIndex (0,7,9), true, (13821/125000)⟩, ⟨areaIndex (0,1,7), true, (149477/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 20, [412, 7, 18], ⟨areaIndex (0,5,1), true, (179367/500000)⟩⟩, ⟨.polynomial 43, [413, 7, 14], ⟨areaIndex (0,5,9), true, (166571/500000)⟩⟩, ⟨.polynomial 44, [5, 397, 15], ⟨areaIndex (2,5,9), true, (199483/500000)⟩⟩, ⟨.polynomial 31, [402, 400, 8], ⟨areaIndex (2,1,7), true, (302501/1000000)⟩⟩, ⟨.polynomial 22, [391, 26, 9], ⟨areaIndex (4,1,6), true, (352241/1000000)⟩⟩, ⟨.polynomial 23, [23, 57, 10], ⟨areaIndex (5,1,6), true, (339231/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨areaIndex (0,3,1), true, (179367/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [377, 25, 14, 419, 8, 411, 410], ⟨areaIndex (2,4,7), true, (68179/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,4,7), true, (68179/250000)⟩, ⟨areaIndex (0,3,1), true, (179367/500000)⟩, ⟨areaIndex (5,1,6), true, (339231/1000000)⟩, ⟨areaIndex (4,1,6), true, (352241/1000000)⟩, ⟨areaIndex (2,1,7), true, (302501/1000000)⟩, ⟨areaIndex (2,5,9), true, (199483/500000)⟩, ⟨areaIndex (0,5,9), true, (166571/500000)⟩, ⟨areaIndex (0,5,1), true, (179367/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [378, 26, 15, 420, 12, 340, 3], ⟨areaIndex (4,6,7), true, (142751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [376, 396, 5, 1, 376], ⟨areaIndex (2,1,7), false, (510779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,5, true⟩, [377, 397, 6, 2, 379, 404, 372], ⟨areaIndex (3,5,7), false, (64783/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [377, 5, 410, 25, 378, 401], ⟨areaIndex (4,1,6), false, (3001/5000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [2, 17, 409, 411, 413, 15], ⟨areaIndex (2,5,6), true, (39619/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [1, 18, 4, 400, 367, 420, 419], ⟨areaIndex (2,3,7), true, (8757/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 19, 5, 401, 402, 397, 23], ⟨areaIndex (5,7,9), true, (5183/40000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (5,7,9), true, (5183/40000)⟩, ⟨areaIndex (2,3,7), true, (8757/62500)⟩, ⟨areaIndex (2,5,6), true, (39619/250000)⟩, ⟨areaIndex (4,1,6), false, (3001/5000)⟩, ⟨areaIndex (3,5,7), false, (64783/125000)⟩, ⟨areaIndex (2,1,7), false, (510779/1000000)⟩, ⟨areaIndex (4,6,7), true, (142751/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-179367/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-166571/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-199483/500000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-329047/1000000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-39619/250000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-8757/62500),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-5183/40000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-149477/1000000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-22049/125000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-145399/500000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-302501/1000000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation23
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (323761/250000)
end CoordinateRelation23
def factor23 : Polynomial := [((-38839/50000),[2]), ((38839/50000),[1]), ((323761/250000),[2, 9]), ((-323761/250000),[1, 9])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-10709/31250),[])]
def factor25 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor26 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5]),(-1,[3])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
def factor38 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor40 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
namespace CoordinateRelation43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (179367/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((179367/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (166571/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((166571/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (199483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((199483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (329047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((329047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (39619/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((39619/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (8757/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((8757/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (5183/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((5183/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (149477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((149477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (22049/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((22049/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (145399/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((145399/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (302501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((302501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (64783/125000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((64783/125000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,3,8), true, (10709/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((10709/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have he := p.projected_budgets.2.t1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation43.terms (by simpa [CoordinateRelation43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((132533/1000000),(19679/50000)), ((126541/1000000),(103857/200000)), ((11251/15625),(206847/250000)), ((316673/500000),(206847/250000)), ((11251/15625),(206847/250000)), ((316673/500000),(867467/1000000)), ((22213/125000),(410853/1000000)), ((35589/200000),(94979/250000)), ((185061/500000),(507239/1000000)), ((77073/125000),(95777/125000)), ((115839/125000),1), ((37641/125000),(63461/125000)), ((126541/1000000),(22047/50000)), ((39243/50000),1)]

def box0 : Box := [((31/251),(116803/250000)), ((31/251),(558181/1000000)), ((476413/1000000),(220/251)), ((23343/55000),(220/251)), ((50359/100000),(220/251)), ((133197/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(477529/1000000)), ((78387/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(116803/250000)⟩, ⟨0,2,true,(476413/1000000)⟩, ⟨0,5,true,(133197/250000)⟩, ⟨1,4,true,(50359/100000)⟩, ⟨1,12,false,(49641/100000)⟩, ⟨1,13,true,(78387/125000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨3,12,false,(477529/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(116803/250000)), ((31/251),(558181/1000000)), ((476413/1000000),(220/251)), ((23343/55000),(220/251)), ((356569/500000),(220/251)), ((133197/250000),(220/251)), ((31/251),(14473/25000)), ((31/251),(140753/250000)), ((31/251),(220/251)), ((93037/500000),(17241/20000)), ((131259/200000),1), ((31/251),(31657/55000)), ((31/251),(477529/1000000)), ((352363/500000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(356569/500000)⟩, ⟨5,10,true,(131259/200000)⟩, ⟨6,13,true,(352363/500000)⟩, ⟨7,7,false,(140753/250000)⟩, ⟨8,6,false,(161721/250000)⟩, ⟨9,6,false,(14473/25000)⟩, ⟨10,9,true,(93037/500000)⟩, ⟨11,9,false,(17241/20000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(116803/250000)), ((31/251),(558181/1000000)), ((476413/1000000),(220/251)), ((23343/55000),(220/251)), ((356569/500000),(220/251)), ((133197/250000),(220/251)), ((4201/25000),(14473/25000)), ((31/251),(8739/20000)), ((152557/500000),(110777/200000)), ((5669/15625),(156699/200000)), ((131259/200000),1), ((31/251),(31657/55000)), ((31/251),(477529/1000000)), ((352363/500000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(198511/1000000)⟩, ⟨13,8,false,(656191/1000000)⟩, ⟨14,9,false,(156699/200000)⟩, ⟨15,7,false,(8739/20000)⟩, ⟨16,6,true,(4201/25000)⟩, ⟨17,9,true,(5669/15625)⟩, ⟨18,8,true,(152557/500000)⟩, ⟨19,8,false,(110777/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(116803/250000)), ((31/251),(558181/1000000)), ((356569/500000),(420363/500000)), ((447703/1000000),(220/251)), ((356569/500000),(220/251)), ((133197/250000),(220/251)), ((4201/25000),(14473/25000)), ((31/251),(8739/20000)), ((65601/200000),(110777/200000)), ((599809/1000000),(156699/200000)), ((131259/200000),1), ((292597/1000000),(552297/1000000)), ((31/251),(477529/1000000)), ((352363/500000),1)]
def cutGroup3 : List Cut := [⟨19,9,true,(133681/250000)⟩, ⟨20,2,true,(356569/500000)⟩, ⟨21,3,true,(447703/1000000)⟩, ⟨21,11,false,(552297/1000000)⟩, ⟨22,8,true,(65601/200000)⟩, ⟨23,9,true,(599809/1000000)⟩, ⟨24,11,true,(292597/1000000)⟩, ⟨5,2,false,(420363/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(116803/250000)), ((31/251),(558181/1000000)), ((356569/500000),(420363/500000)), ((308397/500000),(220/251)), ((356569/500000),(53669/62500)), ((133197/250000),(27297/31250)), ((4201/25000),(531019/1000000)), ((129667/1000000),(8739/20000)), ((65601/200000),(110777/200000)), ((599809/1000000),(156699/200000)), ((228751/250000),1), ((292597/1000000),(552297/1000000)), ((31/251),(477529/1000000)), ((715637/1000000),1)]
def cutGroup4 : List Cut := [⟨5,3,true,(308397/500000)⟩, ⟨5,10,true,(228751/250000)⟩, ⟨25,4,false,(53669/62500)⟩, ⟨6,5,false,(27297/31250)⟩, ⟨6,13,true,(708289/1000000)⟩, ⟨26,7,true,(129667/1000000)⟩, ⟨9,6,false,(531019/1000000)⟩, ⟨27,13,true,(715637/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(116803/250000)), ((31/251),(558181/1000000)), ((356569/500000),(420363/500000)), ((308397/500000),(27297/31250)), ((356569/500000),(53669/62500)), ((308397/500000),(27297/31250)), ((21473/125000),(109693/250000)), ((169667/1000000),(82309/200000)), ((65601/200000),(269591/500000)), ((599809/1000000),(782161/1000000)), ((228751/250000),1), ((292597/1000000),(552297/1000000)), ((31/251),(477529/1000000)), ((715637/1000000),1)]
def cutGroup5 : List Cut := [⟨28,6,false,(109693/250000)⟩, ⟨14,9,false,(782161/1000000)⟩, ⟨29,7,true,(169667/1000000)⟩, ⟨15,7,false,(82309/200000)⟩, ⟨16,6,true,(21473/125000)⟩, ⟨19,8,false,(269591/500000)⟩, ⟨30,3,false,(27297/31250)⟩, ⟨30,5,true,(308397/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129667/1000000),(116803/250000)), ((31/251),(558181/1000000)), ((356569/500000),(419953/500000)), ((308397/500000),(174037/200000)), ((356569/500000),(419953/500000)), ((308397/500000),(174037/200000)), ((21473/125000),(109693/250000)), ((169667/1000000),(82309/200000)), ((65601/200000),(269591/500000)), ((599809/1000000),(782161/1000000)), ((228751/250000),1), ((292597/1000000),(549307/1000000)), ((125587/1000000),(477529/1000000)), ((715637/1000000),1)]
def cutGroup6 : List Cut := [⟨20,4,false,(420363/500000)⟩, ⟨31,0,true,(129667/1000000)⟩, ⟨21,2,false,(419953/500000)⟩, ⟨21,11,false,(549307/1000000)⟩, ⟨32,4,false,(419953/500000)⟩, ⟨33,3,false,(174037/200000)⟩, ⟨34,5,false,(174037/200000)⟩, ⟨35,12,true,(125587/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((130193/1000000),(223003/500000)), ((125677/1000000),(278547/500000)), ((356569/500000),(419953/500000)), ((308397/500000),(419953/500000)), ((356569/500000),(419953/500000)), ((308397/500000),(174037/200000)), ((21473/125000),(109693/250000)), ((169667/1000000),(82309/200000)), ((353843/1000000),(269591/500000)), ((599809/1000000),(782161/1000000)), ((228751/250000),1), ((37641/125000),(549307/1000000)), ((125587/1000000),(477529/1000000)), ((715637/1000000),1)]
def cutGroup7 : List Cut := [⟨36,1,true,(125587/1000000)⟩, ⟨37,3,false,(419953/500000)⟩, ⟨38,1,false,(278547/500000)⟩, ⟨39,0,false,(223003/500000)⟩, ⟨22,8,true,(353843/1000000)⟩, ⟨40,0,true,(130193/1000000)⟩, ⟨41,1,true,(125677/1000000)⟩, ⟨24,11,true,(37641/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((130193/1000000),(443073/1000000)), ((125677/1000000),(103857/200000)), ((356569/500000),(206847/250000)), ((25013/40000),(419953/500000)), ((11251/15625),(419953/500000)), ((308397/500000),(174037/200000)), ((21473/125000),(109693/250000)), ((169667/1000000),(82309/200000)), ((353843/1000000),(269591/500000)), ((599809/1000000),(782161/1000000)), ((228751/250000),1), ((37641/125000),(549307/1000000)), ((125677/1000000),(22047/50000)), ((715637/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,false,(443073/1000000)⟩, ⟨1,12,false,(4569/10000)⟩, ⟨42,12,true,(125677/1000000)⟩, ⟨2,1,false,(103857/200000)⟩, ⟨3,12,false,(22047/50000)⟩, ⟨4,4,true,(11251/15625)⟩, ⟨5,2,false,(206847/250000)⟩, ⟨5,3,true,(25013/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((130193/1000000),(443073/1000000)), ((125677/1000000),(103857/200000)), ((356569/500000),(206847/250000)), ((25013/40000),(419953/500000)), ((11251/15625),(419953/500000)), ((308397/500000),(86979/100000)), ((21473/125000),(410853/1000000)), ((35589/200000),(94979/250000)), ((353843/1000000),(269591/500000)), ((599809/1000000),(95777/125000)), ((115839/125000),1), ((37641/125000),(515709/1000000)), ((125677/1000000),(22047/50000)), ((39243/50000),1)]
def cutGroup9 : List Cut := [⟨5,10,true,(115839/125000)⟩, ⟨5,11,false,(515709/1000000)⟩, ⟨6,5,false,(86979/100000)⟩, ⟨6,13,true,(39243/50000)⟩, ⟨28,6,false,(410853/1000000)⟩, ⟨14,9,false,(95777/125000)⟩, ⟨29,7,true,(35589/200000)⟩, ⟨15,7,false,(94979/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((130193/1000000),(19679/50000)), ((125677/1000000),(103857/200000)), ((11251/15625),(206847/250000)), ((25013/40000),(419953/500000)), ((11251/15625),(206847/250000)), ((25013/40000),(86979/100000)), ((22213/125000),(410853/1000000)), ((35589/200000),(94979/250000)), ((362751/1000000),(507239/1000000)), ((77073/125000),(95777/125000)), ((115839/125000),1), ((37641/125000),(515709/1000000)), ((125677/1000000),(22047/50000)), ((39243/50000),1)]
def cutGroup10 : List Cut := [⟨16,6,true,(22213/125000)⟩, ⟨18,8,true,(362751/1000000)⟩, ⟨19,0,false,(19679/50000)⟩, ⟨19,8,false,(507239/1000000)⟩, ⟨19,9,true,(77073/125000)⟩, ⟨30,5,true,(25013/40000)⟩, ⟨20,2,true,(11251/15625)⟩, ⟨20,4,false,(206847/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((132533/1000000),(19679/50000)), ((126541/1000000),(103857/200000)), ((11251/15625),(206847/250000)), ((316673/500000),(206847/250000)), ((11251/15625),(206847/250000)), ((25013/40000),(867467/1000000)), ((22213/125000),(410853/1000000)), ((35589/200000),(94979/250000)), ((185061/500000),(507239/1000000)), ((77073/125000),(95777/125000)), ((115839/125000),1), ((37641/125000),(63461/125000)), ((126541/1000000),(22047/50000)), ((39243/50000),1)]
def cutGroup11 : List Cut := [⟨31,0,true,(132533/1000000)⟩, ⟨21,3,true,(316673/500000)⟩, ⟨21,11,false,(63461/125000)⟩, ⟨34,5,false,(867467/1000000)⟩, ⟨35,12,true,(126541/1000000)⟩, ⟨36,1,true,(126541/1000000)⟩, ⟨37,3,false,(206847/250000)⟩, ⟨22,8,true,(185061/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨43,5,true,(316673/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hs hstate46

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-38281221127/125000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-184978993/62500000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((12632342459/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-37195113759/250000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((79808675301/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1746686619/7812500000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-190788842319/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1955362061/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-31855044657/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-309211/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-1074903837/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-25343/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3362392063/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((5174538397/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-33331800267/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19135912179/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-49181930103/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2331170413/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,5,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (3,5,8), false, (4374/15625)⟩, ⟨areaIndex (2,1,7), false, (213600345411/500000000000)⟩, ⟨areaIndex (2,5,7), false, (48154556031/125000000000)⟩, ⟨areaIndex (2,5,1), false, (786554185101/1000000000000)⟩, ⟨areaIndex (2,4,1), false, (862395363261/1000000000000)⟩, ⟨areaIndex (0,5,1), false, (76009446549/125000000000)⟩, ⟨areaIndex (0,4,1), false, (367467/500000)⟩, ⟨areaIndex (0,3,8), false, (30499474369/62500000000)⟩, ⟨areaIndex (0,3,5), false, (206847/250000)⟩, ⟨areaIndex (0,2,8), false, (22641728639/50000000000)⟩, ⟨areaIndex (0,2,7), false, (198143991521/500000000000)⟩, ⟨areaIndex (0,2,5), false, (32027408937/50000000000)⟩, ⟨areaIndex (0,2,4), false, (7735624841/12500000000)⟩, ⟨areaIndex (5,7,8), true, (19135912179/125000000000)⟩, ⟨areaIndex (5,1,8), true, (47735478419/125000000000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (1260878477/7812500000)⟩, ⟨areaIndex (3,6,8), true, (8117754273/62500000000)⟩, ⟨areaIndex (3,5,1), true, (11251/15625)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (316673/500000)⟩, ⟨areaIndex (3,4,5), true, (43153/250000)⟩, ⟨areaIndex (2,7,8), true, (31855044657/125000000000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,7), true, (1746686619/7812500000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (56448568759/250000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (15474639867/125000000000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (200779/1000000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (29222818821/62500000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (11251/15625)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,8) false (4374/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((4374/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (213600345411/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((213600345411/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,7) true (48154556031/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
              [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((48154556031/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (786554185101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((786554185101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (862395363261/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((862395363261/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (76009446549/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((76009446549/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (367467/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((367467/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (30499474369/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((30499474369/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (206847/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((206847/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (22641728639/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((22641728639/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (198143991521/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((198143991521/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (32027408937/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((32027408937/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (7735624841/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((7735624841/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (5,7,8) true (19135912179/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
              [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19135912179/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,8) true (47735478419/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-47735478419/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1260878477/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1260878477/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,8) false (8117754273/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-8117754273/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (11251/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-11251/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (316673/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-316673/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (43153/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-43153/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,7,8) false (31855044657/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-31855044657/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (1746686619/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1746686619/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (56448568759/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-56448568759/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (15474639867/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-15474639867/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (200779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-200779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (29222818821/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-29222818821/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (11251/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-11251/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,5,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 7 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [40, 36, 18], ⟨areaIndex (0,3,8), true, (78971/250000)⟩⟩, ⟨.polynomial 1, [45, 38, 44, 39, 12], ⟨areaIndex (0,7,8), true, (122081/500000)⟩⟩, ⟨.polynomial 2, [43, 39, 1, 41, 10], ⟨areaIndex (0,1,8), true, (264183/1000000)⟩⟩, ⟨.polynomial 3, [45, 39, 43, 40, 10], ⟨areaIndex (0,5,6), true, (113167/500000)⟩⟩, ⟨.polynomial 4, [34, 28, 33, 30, 5], ⟨areaIndex (2,4,6), true, (24969/125000)⟩⟩, ⟨.polynomial 5, [33, 29, 32, 31, 6], ⟨areaIndex (2,5,6), true, (85663/500000)⟩⟩, ⟨.polynomial 6, [34, 21, 31, 23, 10], ⟨areaIndex (5,1,7), true, (127053/1000000)⟩⟩, ⟨.polynomial 7, [51, 0, 45, 32, 9], ⟨areaIndex (0,1,7), true, (159369/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,7), true, (159369/1000000)⟩, ⟨areaIndex (5,1,7), true, (127053/1000000)⟩, ⟨areaIndex (2,5,6), true, (85663/500000)⟩, ⟨areaIndex (2,4,6), true, (24969/125000)⟩, ⟨areaIndex (0,5,6), true, (113167/500000)⟩, ⟨areaIndex (0,1,8), true, (264183/1000000)⟩, ⟨areaIndex (0,7,8), true, (122081/500000)⟩, ⟨areaIndex (0,3,8), true, (78971/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [30, 44, 24, 48, 28, 4, 8], ⟨areaIndex (0,4,6), true, (163433/1000000)⟩⟩, ⟨.polynomial 9, [44, 1, 28, 53, 43, 47, 12], ⟨areaIndex (0,3,7), true, (82271/250000)⟩⟩, ⟨.polynomial 10, [36, 8, 34, 7, 35, 46, 19], ⟨areaIndex (1,6,7), true, (161699/1000000)⟩⟩, ⟨.polynomial 11, [51, 34, 47, 44, 10, 35, 21], ⟨areaIndex (3,6,8), true, (40747/250000)⟩⟩, ⟨.polynomial 12, [54, 27, 50, 33, 2, 29, 18], ⟨areaIndex (3,5,7), true, (24353/100000)⟩⟩, ⟨.polynomial 13, [58, 4, 8], ⟨areaIndex (0,2,4), true, (91237/200000)⟩⟩, ⟨.polynomial 14, [59, 10, 8], ⟨areaIndex (0,2,5), true, (24533/50000)⟩⟩, ⟨.polynomial 15, [55, 51, 3], ⟨areaIndex (0,3,8), true, (87247/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,8), true, (87247/250000)⟩, ⟨areaIndex (0,2,5), true, (24533/50000)⟩, ⟨areaIndex (0,2,4), true, (91237/200000)⟩, ⟨areaIndex (3,5,7), true, (24353/100000)⟩, ⟨areaIndex (3,6,8), true, (40747/250000)⟩, ⟨areaIndex (1,6,7), true, (161699/1000000)⟩, ⟨areaIndex (0,3,7), true, (82271/250000)⟩, ⟨areaIndex (0,4,6), true, (163433/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 8, 9], ⟨areaIndex (0,5,1), true, (189711/500000)⟩⟩, ⟨.polynomial 17, [43, 41, 6], ⟨areaIndex (2,1,7), true, (347699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [30, 13, 9, 63, 2, 50, 38], ⟨areaIndex (3,6,8), true, (175627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [26, 0, 55, 59, 2, 38, 33], ⟨areaIndex (5,1,6), true, (444809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [27, 1, 56, 60, 58, 7, 33], ⟨areaIndex (5,6,7), true, (66569/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [26, 14, 13, 59, 7, 52, 51], ⟨areaIndex (2,4,7), true, (17277/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [27, 15, 14, 60, 7, 50], ⟨areaIndex (2,5,7), true, (208661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [27, 38, 5, 1, 27], ⟨areaIndex (2,1,7), false, (26491/62500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,1,7), false, (26491/62500)⟩, ⟨areaIndex (2,5,7), true, (208661/1000000)⟩, ⟨areaIndex (2,4,7), true, (17277/50000)⟩, ⟨areaIndex (5,6,7), true, (66569/500000)⟩, ⟨areaIndex (5,1,6), true, (444809/1000000)⟩, ⟨areaIndex (3,6,8), true, (175627/1000000)⟩, ⟨areaIndex (2,1,7), true, (347699/1000000)⟩, ⟨areaIndex (0,5,1), true, (189711/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [28, 39, 6, 2, 52, 41], ⟨areaIndex (5,1,7), true, (13991/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [28, 5, 51, 19, 28], ⟨areaIndex (2,5,6), false, (124373/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [29, 1, 8, 3, 29], ⟨areaIndex (5,1,7), false, (46039/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [3, 16, 51, 53, 30, 0], ⟨areaIndex (5,1,6), false, (491901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,6, false⟩, [0, 17, 7, 3, 2, 54], ⟨areaIndex (2,6,7), false, (85499/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,6,7), false, (85499/1000000)⟩, ⟨areaIndex (5,1,6), false, (491901/1000000)⟩, ⟨areaIndex (5,1,7), false, (46039/200000)⟩, ⟨areaIndex (2,5,6), false, (124373/500000)⟩, ⟨areaIndex (5,1,7), true, (13991/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 53) (u := 0) (low := (93/1000)) (high := (85499/1000000))
    hstate3 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmpm
