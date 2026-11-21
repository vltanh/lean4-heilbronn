module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmpp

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

def facts : List SFact := [Bracket.fact (8,0,7) false, Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,2) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf14 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb15 := (Bracket.fact (6,9,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb16 := (Bracket.fact (6,9,3) false) :: tb15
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
  have hf20 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb21 := (Bracket.fact (8,0,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,8,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,8,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.supportPent (2,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (0,1,9,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 71, 61], ⟨areaIndex (2,4,6), false, (63/125)⟩⟩, ⟨.polynomial 1, [75, 45, 72, 47, 17], ⟨areaIndex (2,4,6), true, (75469/500000)⟩⟩, ⟨.polynomial 2, [74, 47, 71, 48, 20], ⟨areaIndex (2,1,8), true, (3269/15625)⟩⟩, ⟨.polynomial 3, [55, 47, 53, 49, 2], ⟨areaIndex (2,3,1), true, (3819/40000)⟩⟩, ⟨.polynomial 4, [70, 42, 67, 43, 17], ⟨areaIndex (3,1,8), true, (85997/500000)⟩⟩, ⟨.polynomial 5, [71, 30, 61, 42, 13], ⟨areaIndex (3,1,9), true, (99119/1000000)⟩⟩, ⟨.polynomial 6, [2, 65, 50, 73, 56, 66, 23], ⟨areaIndex (3,1,6), true, (26919/250000)⟩⟩, ⟨.polynomial 7, [75, 51, 68, 3, 72, 53, 23], ⟨areaIndex (3,4,6), true, (6857/40000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6), true, (6857/40000)⟩, ⟨areaIndex (3,1,6), true, (26919/250000)⟩, ⟨areaIndex (3,1,9), true, (99119/1000000)⟩, ⟨areaIndex (3,1,8), true, (85997/500000)⟩, ⟨areaIndex (2,3,1), true, (3819/40000)⟩, ⟨areaIndex (2,1,8), true, (3269/15625)⟩, ⟨areaIndex (2,4,6), true, (75469/500000)⟩, ⟨areaIndex (2,4,6), false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 51, 63, 4, 72, 52, 24], ⟨areaIndex (3,6,7), true, (10031/100000)⟩⟩, ⟨.polynomial 9, [74, 6, 63, 5, 72, 53, 25], ⟨areaIndex (3,6,8), true, (125247/1000000)⟩⟩, ⟨.polynomial 10, [77, 54, 47, 81, 70, 60, 21], ⟨areaIndex (2,5,6), true, (39731/250000)⟩⟩, ⟨.polynomial 11, [84, 42, 69, 57, 81, 46, 20], ⟨areaIndex (2,5,7), true, (132639/1000000)⟩⟩, ⟨.polynomial 12, [79, 43, 70, 51, 76, 47, 21], ⟨areaIndex (3,5,7), true, (150599/1000000)⟩⟩, ⟨.polynomial 13, [84, 74, 11], ⟨areaIndex (0,2,4), true, (168469/500000)⟩⟩, ⟨.polynomial 14, [79, 75, 6], ⟨areaIndex (0,3,4), true, (14297/40000)⟩⟩, ⟨.polynomial 15, [80, 72, 8], ⟨areaIndex (0,3,1), true, (73419/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,1), true, (73419/250000)⟩, ⟨areaIndex (0,3,4), true, (14297/40000)⟩, ⟨areaIndex (0,2,4), true, (168469/500000)⟩, ⟨areaIndex (3,5,7), true, (150599/1000000)⟩, ⟨areaIndex (2,5,7), true, (132639/1000000)⟩, ⟨areaIndex (2,5,6), true, (39731/250000)⟩, ⟨areaIndex (3,6,8), true, (125247/1000000)⟩, ⟨areaIndex (3,6,7), true, (10031/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 71, 7], ⟨areaIndex (0,3,7), true, (28631/100000)⟩⟩, ⟨.polynomial 17, [82, 71, 7], ⟨areaIndex (0,3,8), true, (311247/1000000)⟩⟩, ⟨.polynomial 18, [6, 59, 40], ⟨areaIndex (2,5,9), true, (318639/1000000)⟩⟩, ⟨.polynomial 19, [89, 35], ⟨areaIndex (2,1,7), true, (80399/500000)⟩⟩, ⟨.polynomial 20, [92, 35], ⟨areaIndex (0,1,7), true, (47087/500000)⟩⟩, ⟨.polynomial 21, [88, 31], ⟨areaIndex (0,5,8), true, (185623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [38, 66, 79, 93, 8, 68], ⟨areaIndex (2,4,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [39, 67, 80, 94, 8, 75, 62], ⟨areaIndex (3,4,6), true, (44171/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,6), true, (44171/200000)⟩, ⟨areaIndex (2,4,6), true, (163371/1000000)⟩, ⟨areaIndex (0,5,8), true, (185623/1000000)⟩, ⟨areaIndex (0,1,7), true, (47087/500000)⟩, ⟨areaIndex (2,1,7), true, (80399/500000)⟩, ⟨areaIndex (2,5,9), true, (318639/1000000)⟩, ⟨areaIndex (0,3,8), true, (311247/1000000)⟩, ⟨areaIndex (0,3,7), true, (28631/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [40, 68, 81, 95, 91, 75, 61], ⟨areaIndex (3,5,6), true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [41, 69, 82, 96, 8, 74, 61], ⟨areaIndex (3,6,7), true, (1681/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [42, 70, 83, 97, 8, 74, 21], ⟨areaIndex (3,6,8), true, (156781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [43, 71, 84, 98, 89, 74, 62], ⟨areaIndex (4,5,6), true, (27891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, true⟩, [44, 72, 85, 99, 37, 34], ⟨areaIndex (4,1,6), false, (132383/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,9, true⟩, [43, 71, 82, 100, 36, 32], ⟨areaIndex (5,6,9), false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [40, 3, 84, 95, 97, 8], ⟨areaIndex (0,5,6), true, (98567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [41, 4, 85, 96, 49, 83, 76], ⟨areaIndex (2,4,6), false, (436973/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,4,6), false, (436973/1000000)⟩, ⟨areaIndex (0,5,6), true, (98567/1000000)⟩, ⟨areaIndex (5,6,9), false, (308149/500000)⟩, ⟨areaIndex (4,1,6), false, (132383/200000)⟩, ⟨areaIndex (4,5,6), true, (27891/200000)⟩, ⟨areaIndex (3,6,8), true, (156781/1000000)⟩, ⟨areaIndex (3,6,7), true, (1681/12500)⟩, ⟨areaIndex (3,5,6), true, (23523/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [42, 5, 86, 97, 90, 19, 55], ⟨areaIndex (5,6,7), true, (51153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [43, 6, 87, 98, 89, 27, 53], ⟨areaIndex (1,6,9), true, (23497/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [42, 60, 13, 92, 20, 81, 80], ⟨areaIndex (2,4,7), true, (222673/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 61, 14, 93, 20, 75, 74], ⟨areaIndex (3,4,7), true, (198869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 62, 15, 94, 97, 8, 68], ⟨areaIndex (4,6,7), true, (62919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 68, 17, 2, 18, 70, 62], ⟨areaIndex (5,7,9), true, (116941/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [41, 0, 79, 26, 110, 98, 94], ⟨areaIndex (0,1,7), true, (72429/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [42, 1, 80, 27, 83, 66, 5], ⟨areaIndex (1,6,7), true, (58073/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,6,7), true, (58073/500000)⟩, ⟨areaIndex (0,1,7), true, (72429/500000)⟩, ⟨areaIndex (5,7,9), true, (116941/1000000)⟩, ⟨areaIndex (4,6,7), true, (62919/500000)⟩, ⟨areaIndex (3,4,7), true, (198869/1000000)⟩, ⟨areaIndex (2,4,7), true, (222673/1000000)⟩, ⟨areaIndex (1,6,9), true, (23497/250000)⟩, ⟨areaIndex (5,6,7), true, (51153/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [41, 71, 76, 4, 90, 17, 84], ⟨areaIndex (2,6,7), true, (50233/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [12, 1, 4, 72, 93, 37, 91], ⟨areaIndex (2,3,7), true, (9347/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [13, 2, 5, 73, 75, 67, 66], ⟨areaIndex (5,7,9), true, (119133/1000000)⟩⟩, ⟨.polynomial 0, [114, 104, 20], ⟨areaIndex (0,2,4), true, (349371/1000000)⟩⟩, ⟨.polynomial 22, [115, 13, 33], ⟨areaIndex (0,2,5), true, (350491/1000000)⟩⟩, ⟨.polynomial 23, [116, 100, 4], ⟨areaIndex (0,2,7), true, (143233/500000)⟩⟩, ⟨.polynomial 24, [111, 107, 22], ⟨areaIndex (0,3,4), true, (81371/200000)⟩⟩, ⟨.polynomial 25, [112, 16, 22], ⟨areaIndex (0,3,5), true, (426797/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,5), true, (426797/1000000)⟩, ⟨areaIndex (0,3,4), true, (81371/200000)⟩, ⟨areaIndex (0,2,7), true, (143233/500000)⟩, ⟨areaIndex (0,2,5), true, (350491/1000000)⟩, ⟨areaIndex (0,2,4), true, (349371/1000000)⟩, ⟨areaIndex (5,7,9), true, (119133/1000000)⟩, ⟨areaIndex (2,3,7), true, (9347/100000)⟩, ⟨areaIndex (2,6,7), true, (50233/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [113, 103, 22], ⟨areaIndex (0,3,7), true, (2003/6250)⟩⟩, ⟨.polynomial 27, [114, 103, 22], ⟨areaIndex (0,3,8), true, (342781/1000000)⟩⟩, ⟨.polynomial 28, [108, 11, 76], ⟨areaIndex (0,5,1), true, (165429/500000)⟩⟩, ⟨.polynomial 29, [16, 31, 82], ⟨areaIndex (2,4,1), true, (476471/1000000)⟩⟩, ⟨.polynomial 30, [83, 15, 12], ⟨areaIndex (4,1,6), true, (41873/125000)⟩⟩, ⟨.polynomial 31, [79, 20, 13], ⟨areaIndex (5,1,6), true, (77863/250000)⟩⟩, ⟨.polynomial 32, [21, 11, 73], ⟨areaIndex (5,6,9), true, (314439/1000000)⟩⟩, ⟨.polynomial 33, [7, 109, 120, 33, 65], ⟨areaIndex (0,5,6), true, (12369/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,5,6), true, (12369/125000)⟩, ⟨areaIndex (5,6,9), true, (314439/1000000)⟩, ⟨areaIndex (5,1,6), true, (77863/250000)⟩, ⟨areaIndex (4,1,6), true, (41873/125000)⟩, ⟨areaIndex (2,4,1), true, (476471/1000000)⟩, ⟨areaIndex (0,5,1), true, (165429/500000)⟩, ⟨areaIndex (0,3,8), true, (342781/1000000)⟩, ⟨areaIndex (0,3,7), true, (2003/6250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [12, 100, 127, 4, 72], ⟨areaIndex (2,4,6), true, (22151/125000)⟩⟩, ⟨.polynomial 3, [109, 101, 107, 5, 25], ⟨areaIndex (2,3,1), true, (121199/1000000)⟩⟩, ⟨.polynomial 4, [42, 96, 8, 97, 71], ⟨areaIndex (3,1,8), true, (205871/1000000)⟩⟩, ⟨.polynomial 5, [43, 84, 115, 96, 67], ⟨areaIndex (3,1,9), true, (101187/1000000)⟩⟩, ⟨.polynomial 34, [107, 21, 95, 14, 8, 118, 64], ⟨areaIndex (0,4,7), true, (122677/1000000)⟩⟩, ⟨.polynomial 10, [13, 105, 98, 132, 10, 111, 72], ⟨areaIndex (2,5,6), true, (166567/1000000)⟩⟩, ⟨.polynomial 11, [17, 93, 120, 10, 16, 97, 71], ⟨areaIndex (2,5,7), true, (74561/500000)⟩⟩, ⟨.polynomial 12, [15, 94, 121, 102, 14, 98, 72], ⟨areaIndex (3,5,7), true, (157697/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,5,7), true, (157697/1000000)⟩, ⟨areaIndex (2,5,7), true, (74561/500000)⟩, ⟨areaIndex (2,5,6), true, (166567/1000000)⟩, ⟨areaIndex (0,4,7), true, (122677/1000000)⟩, ⟨areaIndex (3,1,9), true, (101187/1000000)⟩, ⟨areaIndex (3,1,8), true, (205871/1000000)⟩, ⟨areaIndex (2,3,1), true, (121199/1000000)⟩, ⟨areaIndex (2,4,6), true, (22151/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [19, 85, 13, 105, 136, 21, 68], ⟨areaIndex (0,7,9), true, (14387/125000)⟩⟩, ⟨.polynomial 13, [136, 126, 8], ⟨areaIndex (0,2,4), true, (45401/125000)⟩⟩, ⟨.polynomial 36, [131, 10, 41], ⟨areaIndex (0,3,5), true, (213591/500000)⟩⟩, ⟨.polynomial 37, [125, 2, 24], ⟨areaIndex (0,5,9), true, (327229/1000000)⟩⟩, ⟨.polynomial 19, [22, 84], ⟨areaIndex (2,1,7), true, (165101/1000000)⟩⟩, ⟨.polynomial 21, [2, 79], ⟨areaIndex (0,5,8), true, (186831/1000000)⟩⟩, ⟨.polynomial 38, [19], ⟨areaIndex (0,3,1), true, (165429/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [87, 115, 128, 142, 5, 19], ⟨areaIndex (2,4,6), true, (180177/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,6), true, (180177/1000000)⟩, ⟨areaIndex (0,3,1), true, (165429/500000)⟩, ⟨areaIndex (0,5,8), true, (186831/1000000)⟩, ⟨areaIndex (2,1,7), true, (165101/1000000)⟩, ⟨areaIndex (0,5,9), true, (327229/1000000)⟩, ⟨areaIndex (0,3,5), true, (213591/500000)⟩, ⟨areaIndex (0,2,4), true, (45401/125000)⟩, ⟨areaIndex (0,7,9), true, (14387/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [88, 116, 129, 143, 25, 124, 111], ⟨areaIndex (3,4,6), true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [89, 117, 130, 144, 6, 124, 110], ⟨areaIndex (3,5,6), true, (14739/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [90, 118, 131, 145, 25, 32, 110], ⟨areaIndex (3,6,7), true, (141913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [91, 119, 132, 146, 25, 123, 16], ⟨areaIndex (3,6,8), true, (170817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [92, 120, 133, 147, 11, 117, 97], ⟨areaIndex (6,7,9), true, (97741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [87, 1, 131, 142, 10, 7], ⟨areaIndex (0,5,6), true, (99209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [88, 2, 132, 143, 136, 14, 101], ⟨areaIndex (5,6,7), true, (103453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [89, 3, 133, 144, 135, 19, 99], ⟨areaIndex (1,6,9), true, (47161/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,6,9), true, (47161/500000)⟩, ⟨areaIndex (5,6,7), true, (103453/1000000)⟩, ⟨areaIndex (0,5,6), true, (99209/1000000)⟩, ⟨areaIndex (6,7,9), true, (97741/1000000)⟩, ⟨areaIndex (3,6,8), true, (170817/1000000)⟩, ⟨areaIndex (3,6,7), true, (141913/1000000)⟩, ⟨areaIndex (3,5,6), true, (14739/62500)⟩, ⟨areaIndex (3,4,6), true, (115731/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [89, 111, 41, 19, 12, 113, 105], ⟨areaIndex (5,7,9), true, (121929/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [89, 107, 42, 139, 15, 128, 29], ⟨areaIndex (2,4,7), true, (23371/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [90, 108, 43, 140, 35, 122, 121], ⟨areaIndex (3,4,7), true, (41167/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [91, 109, 44, 141, 144, 55, 30], ⟨areaIndex (4,6,7), true, (68647/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [87, 3, 125, 21, 156, 33, 140], ⟨areaIndex (0,1,7), true, (30499/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [88, 4, 126, 22, 129, 31, 5], ⟨areaIndex (1,6,7), true, (60121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [87, 117, 122, 3, 136, 14, 130], ⟨areaIndex (2,6,7), true, (102249/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [58, 1, 3, 118, 139, 29, 137], ⟨areaIndex (2,3,7), true, (98849/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,7), true, (98849/1000000)⟩, ⟨areaIndex (2,6,7), true, (102249/1000000)⟩, ⟨areaIndex (1,6,7), true, (60121/500000)⟩, ⟨areaIndex (0,1,7), true, (30499/200000)⟩, ⟨areaIndex (4,6,7), true, (68647/500000)⟩, ⟨areaIndex (3,4,7), true, (41167/200000)⟩, ⟨areaIndex (2,4,7), true, (23371/100000)⟩, ⟨areaIndex (5,7,9), true, (121929/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [59, 2, 4, 119, 121, 113, 33], ⟨areaIndex (5,7,9), true, (7757/62500)⟩⟩, ⟨.polynomial 0, [160, 150, 17], ⟨areaIndex (0,2,4), true, (366177/1000000)⟩⟩, ⟨.polynomial 22, [161, 12, 28], ⟨areaIndex (0,2,5), true, (44847/125000)⟩⟩, ⟨.polynomial 23, [162, 146, 4], ⟨areaIndex (0,2,7), true, (288249/1000000)⟩⟩, ⟨.polynomial 24, [157, 153, 19], ⟨areaIndex (0,3,4), true, (208731/500000)⟩⟩, ⟨.polynomial 25, [158, 15, 19], ⟨areaIndex (0,3,5), true, (428033/1000000)⟩⟩, ⟨.polynomial 26, [159, 149, 19], ⟨areaIndex (0,3,7), true, (327913/1000000)⟩⟩, ⟨.polynomial 27, [160, 149, 19], ⟨areaIndex (0,3,8), true, (356817/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,8), true, (356817/1000000)⟩, ⟨areaIndex (0,3,7), true, (327913/1000000)⟩, ⟨areaIndex (0,3,5), true, (428033/1000000)⟩, ⟨areaIndex (0,3,4), true, (208731/500000)⟩, ⟨areaIndex (0,2,7), true, (288249/1000000)⟩, ⟨areaIndex (0,2,5), true, (44847/125000)⟩, ⟨areaIndex (0,2,4), true, (366177/1000000)⟩, ⟨areaIndex (5,7,9), true, (7757/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [154, 11, 122], ⟨areaIndex (0,5,1), true, (67699/200000)⟩⟩, ⟨.polynomial 29, [15, 28, 128], ⟨areaIndex (2,4,1), true, (491811/1000000)⟩⟩, ⟨.polynomial 30, [129, 14, 12], ⟨areaIndex (4,1,6), true, (43817/125000)⟩⟩, ⟨.polynomial 31, [125, 20, 13], ⟨areaIndex (5,1,6), true, (63339/200000)⟩⟩, ⟨.polynomial 32, [21, 11, 23], ⟨areaIndex (5,6,9), true, (162653/500000)⟩⟩, ⟨.polynomial 33, [7, 155, 166, 31, 111], ⟨areaIndex (0,5,6), true, (99347/1000000)⟩⟩, ⟨.polynomial 1, [12, 146, 173, 4, 118], ⟨areaIndex (2,4,6), true, (92053/500000)⟩⟩, ⟨.polynomial 3, [155, 147, 153, 5, 71], ⟨areaIndex (2,3,1), true, (7779/62500)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,1), true, (7779/62500)⟩, ⟨areaIndex (2,4,6), true, (92053/500000)⟩, ⟨areaIndex (0,5,6), true, (99347/1000000)⟩, ⟨areaIndex (5,6,9), true, (162653/500000)⟩, ⟨areaIndex (5,1,6), true, (63339/200000)⟩, ⟨areaIndex (4,1,6), true, (43817/125000)⟩, ⟨areaIndex (2,4,1), true, (491811/1000000)⟩, ⟨areaIndex (0,5,1), true, (67699/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [33, 142, 8, 143, 117], ⟨areaIndex (3,1,8), true, (217089/1000000)⟩⟩, ⟨.polynomial 5, [34, 130, 161, 142, 113], ⟨areaIndex (3,1,9), true, (53213/500000)⟩⟩, ⟨.polynomial 39, [177, 7, 167, 150, 74], ⟨areaIndex (0,1,6), true, (23599/250000)⟩⟩, ⟨.polynomial 10, [13, 151, 144, 178, 10, 157, 118], ⟨areaIndex (2,5,6), true, (167817/1000000)⟩⟩, ⟨.polynomial 11, [17, 139, 166, 10, 16, 143, 117], ⟨areaIndex (2,5,7), true, (152333/1000000)⟩⟩, ⟨.polynomial 12, [15, 140, 167, 148, 14, 144, 118], ⟨areaIndex (3,5,7), true, (159069/1000000)⟩⟩, ⟨.polynomial 35, [19, 131, 13, 151, 182, 21, 114], ⟨areaIndex (0,7,9), true, (23703/200000)⟩⟩, ⟨.polynomial 13, [182, 172, 8], ⟨areaIndex (0,2,4), true, (185053/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,4), true, (185053/500000)⟩, ⟨areaIndex (0,7,9), true, (23703/200000)⟩, ⟨areaIndex (3,5,7), true, (159069/1000000)⟩, ⟨areaIndex (2,5,7), true, (152333/1000000)⟩, ⟨areaIndex (2,5,6), true, (167817/1000000)⟩, ⟨areaIndex (0,1,6), true, (23599/250000)⟩, ⟨areaIndex (3,1,9), true, (53213/500000)⟩, ⟨areaIndex (3,1,8), true, (217089/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [183, 5, 156], ⟨areaIndex (0,2,1), true, (70099/250000)⟩⟩, ⟨.polynomial 36, [178, 11, 39], ⟨areaIndex (0,3,5), true, (428171/1000000)⟩⟩, ⟨.polynomial 19, [22, 130], ⟨areaIndex (2,1,7), true, (10383/62500)⟩⟩, ⟨.polynomial 21, [1, 125], ⟨areaIndex (0,5,8), true, (2926/15625)⟩⟩, ⟨.polynomial 38, [19], ⟨areaIndex (0,3,1), true, (67699/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [133, 161, 10, 188, 5, 19], ⟨areaIndex (2,4,6), true, (184949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [134, 162, 11, 189, 25, 170, 157], ⟨areaIndex (3,4,6), true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [135, 163, 12, 190, 5, 170, 156], ⟨areaIndex (3,5,6), true, (59009/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,6), true, (59009/250000)⟩, ⟨areaIndex (3,4,6), true, (116869/500000)⟩, ⟨areaIndex (2,4,6), true, (184949/1000000)⟩, ⟨areaIndex (0,3,1), true, (67699/200000)⟩, ⟨areaIndex (0,5,8), true, (2926/15625)⟩, ⟨areaIndex (2,1,7), true, (10383/62500)⟩, ⟨areaIndex (0,3,5), true, (428171/1000000)⟩, ⟨areaIndex (0,2,1), true, (70099/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [136, 164, 13, 191, 25, 32, 156], ⟨areaIndex (3,6,7), true, (144681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [137, 165, 14, 192, 25, 169, 16], ⟨areaIndex (3,6,8), true, (44059/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [138, 166, 15, 193, 184, 169, 157], ⟨areaIndex (4,5,6), true, (5583/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [139, 167, 16, 194, 12, 164, 144], ⟨areaIndex (6,7,9), true, (49237/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [134, 2, 178, 189, 10, 8], ⟨areaIndex (0,5,6), true, (99439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [135, 3, 179, 190, 183, 15, 148], ⟨areaIndex (5,6,7), true, (4147/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [136, 4, 180, 191, 182, 20, 146], ⟨areaIndex (1,6,9), true, (95169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [135, 153, 42, 185, 15, 174, 29], ⟨areaIndex (2,4,7), true, (236843/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,7), true, (236843/1000000)⟩, ⟨areaIndex (1,6,9), true, (95169/1000000)⟩, ⟨areaIndex (5,6,7), true, (4147/40000)⟩, ⟨areaIndex (0,5,6), true, (99439/1000000)⟩, ⟨areaIndex (6,7,9), true, (49237/500000)⟩, ⟨areaIndex (4,5,6), true, (5583/40000)⟩, ⟨areaIndex (3,6,8), true, (44059/250000)⟩, ⟨areaIndex (3,6,7), true, (144681/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [136, 154, 43, 186, 35, 168, 167], ⟨areaIndex (3,4,7), true, (207329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [137, 155, 44, 187, 190, 6, 30], ⟨areaIndex (4,6,7), true, (140051/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [133, 41, 171, 21, 17, 33, 186], ⟨areaIndex (0,1,7), true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [134, 42, 172, 22, 175, 31, 4], ⟨areaIndex (1,6,7), true, (60533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [133, 163, 168, 3, 182, 14, 176], ⟨areaIndex (2,6,7), true, (25689/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [104, 1, 3, 164, 185, 29, 183], ⟨areaIndex (2,3,7), true, (99657/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [105, 2, 4, 165, 167, 159, 33], ⟨areaIndex (5,7,9), true, (125639/1000000)⟩⟩, ⟨.polynomial 0, [206, 196, 17], ⟨areaIndex (0,2,4), true, (370949/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,2,4), true, (370949/1000000)⟩, ⟨areaIndex (5,7,9), true, (125639/1000000)⟩, ⟨areaIndex (2,3,7), true, (99657/1000000)⟩, ⟨areaIndex (2,6,7), true, (25689/250000)⟩, ⟨areaIndex (1,6,7), true, (60533/500000)⟩, ⟨areaIndex (0,1,7), true, (4819/31250)⟩, ⟨areaIndex (4,6,7), true, (140051/1000000)⟩, ⟨areaIndex (3,4,7), true, (207329/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [207, 11, 28], ⟨areaIndex (0,2,5), true, (5629/15625)⟩⟩, ⟨.polynomial 23, [208, 192, 4], ⟨areaIndex (0,2,7), true, (72189/250000)⟩⟩, ⟨.polynomial 24, [203, 199, 19], ⟨areaIndex (0,3,4), true, (209869/500000)⟩⟩, ⟨.polynomial 25, [204, 14, 19], ⟨areaIndex (0,3,5), true, (17139/40000)⟩⟩, ⟨.polynomial 26, [205, 195, 19], ⟨areaIndex (0,3,7), true, (330681/1000000)⟩⟩, ⟨.polynomial 27, [206, 195, 19], ⟨areaIndex (0,3,8), true, (90559/250000)⟩⟩, ⟨.polynomial 28, [200, 11, 168], ⟨areaIndex (0,5,1), true, (21263/62500)⟩⟩, ⟨.polynomial 29, [15, 28, 174], ⟨areaIndex (2,4,1), true, (495971/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,1), true, (495971/1000000)⟩, ⟨areaIndex (0,5,1), true, (21263/62500)⟩, ⟨areaIndex (0,3,8), true, (90559/250000)⟩, ⟨areaIndex (0,3,7), true, (330681/1000000)⟩, ⟨areaIndex (0,3,5), true, (17139/40000)⟩, ⟨areaIndex (0,3,4), true, (209869/500000)⟩, ⟨areaIndex (0,2,7), true, (72189/250000)⟩, ⟨areaIndex (0,2,5), true, (5629/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [16, 185, 173], ⟨areaIndex (2,4,9), true, (422843/1000000)⟩⟩, ⟨.polynomial 30, [176, 15, 13], ⟨areaIndex (4,1,6), true, (354117/1000000)⟩⟩, ⟨.polynomial 32, [20, 11, 22], ⟨areaIndex (5,6,9), true, (81947/250000)⟩⟩, ⟨.polynomial 33, [7, 201, 212, 31, 157], ⟨areaIndex (0,5,6), true, (3109/31250)⟩⟩, ⟨.polynomial 1, [12, 192, 219, 4, 164], ⟨areaIndex (2,4,6), true, (186023/1000000)⟩⟩, ⟨.polynomial 3, [201, 193, 199, 5, 117], ⟨areaIndex (2,3,1), true, (125349/1000000)⟩⟩, ⟨.polynomial 4, [33, 188, 8, 189, 163], ⟨areaIndex (3,1,8), true, (8827/40000)⟩⟩, ⟨.polynomial 5, [34, 176, 207, 188, 159], ⟨areaIndex (3,1,9), true, (107503/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,1,9), true, (107503/1000000)⟩, ⟨areaIndex (3,1,8), true, (8827/40000)⟩, ⟨areaIndex (2,3,1), true, (125349/1000000)⟩, ⟨areaIndex (2,4,6), true, (186023/1000000)⟩, ⟨areaIndex (0,5,6), true, (3109/31250)⟩, ⟨areaIndex (5,6,9), true, (81947/250000)⟩, ⟨areaIndex (4,1,6), true, (354117/1000000)⟩, ⟨areaIndex (2,4,9), true, (422843/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [223, 6, 213, 196, 120], ⟨areaIndex (0,1,6), true, (47579/500000)⟩⟩, ⟨.polynomial 10, [13, 197, 190, 224, 10, 203, 164], ⟨areaIndex (2,5,6), true, (168121/1000000)⟩⟩, ⟨.polynomial 11, [17, 185, 212, 10, 16, 189, 163], ⟨areaIndex (2,5,7), true, (19139/125000)⟩⟩, ⟨.polynomial 12, [15, 186, 213, 194, 14, 190, 164], ⟨areaIndex (3,5,7), true, (159577/1000000)⟩⟩, ⟨.polynomial 35, [19, 177, 13, 197, 43, 21, 160], ⟨areaIndex (0,7,9), true, (23917/200000)⟩⟩, ⟨.polynomial 13, [228, 218, 8], ⟨areaIndex (0,2,4), true, (372023/1000000)⟩⟩, ⟨.polynomial 40, [229, 5, 202], ⟨areaIndex (0,2,1), true, (140579/500000)⟩⟩, ⟨.polynomial 36, [224, 11, 39], ⟨areaIndex (0,3,5), true, (107131/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,5), true, (107131/250000)⟩, ⟨areaIndex (0,2,1), true, (140579/500000)⟩, ⟨areaIndex (0,2,4), true, (372023/1000000)⟩, ⟨areaIndex (0,7,9), true, (23917/200000)⟩, ⟨areaIndex (3,5,7), true, (159577/1000000)⟩, ⟨areaIndex (2,5,7), true, (19139/125000)⟩, ⟨areaIndex (2,5,6), true, (168121/1000000)⟩, ⟨areaIndex (0,1,6), true, (47579/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 19, [22, 176], ⟨areaIndex (2,1,7), true, (166421/1000000)⟩⟩, ⟨.polynomial 21, [1, 171], ⟨areaIndex (0,5,8), true, (93709/500000)⟩⟩, ⟨.polynomial 38, [19], ⟨areaIndex (0,3,1), true, (21263/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [179, 207, 10, 234, 5, 19], ⟨areaIndex (2,4,6), true, (186253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [180, 208, 11, 235, 25, 216, 203], ⟨areaIndex (3,4,6), true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [181, 209, 12, 236, 5, 216, 202], ⟨areaIndex (3,5,6), true, (236111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [182, 210, 13, 237, 25, 32, 202], ⟨areaIndex (3,6,7), true, (145463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [183, 211, 14, 238, 25, 215, 16], ⟨areaIndex (3,6,8), true, (22271/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,6,8), true, (22271/125000)⟩, ⟨areaIndex (3,6,7), true, (145463/1000000)⟩, ⟨areaIndex (3,5,6), true, (236111/1000000)⟩, ⟨areaIndex (3,4,6), true, (117113/500000)⟩, ⟨areaIndex (2,4,6), true, (186253/1000000)⟩, ⟨areaIndex (0,3,1), true, (21263/62500)⟩, ⟨areaIndex (0,5,8), true, (93709/500000)⟩, ⟨areaIndex (2,1,7), true, (166421/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [184, 212, 15, 239, 230, 215, 203], ⟨areaIndex (4,5,6), true, (3491/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [185, 213, 16, 240, 12, 210, 190], ⟨areaIndex (6,7,9), true, (6169/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [180, 2, 224, 235, 10, 8], ⟨areaIndex (0,5,6), true, (99521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [181, 3, 225, 236, 229, 15, 194], ⟨areaIndex (5,6,7), true, (103757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [182, 4, 226, 237, 228, 20, 192], ⟨areaIndex (1,6,9), true, (95343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [181, 199, 42, 231, 34, 213, 212], ⟨areaIndex (3,4,7), true, (4153/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [182, 200, 43, 232, 235, 5, 28], ⟨areaIndex (4,6,7), true, (140691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [182, 40, 18, 233, 17, 222, 30], ⟨areaIndex (2,4,7), true, (237847/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,4,7), true, (237847/1000000)⟩, ⟨areaIndex (4,6,7), true, (140691/1000000)⟩, ⟨areaIndex (3,4,7), true, (4153/20000)⟩, ⟨areaIndex (1,6,9), true, (95343/1000000)⟩, ⟨areaIndex (5,6,7), true, (103757/1000000)⟩, ⟨areaIndex (0,5,6), true, (99521/1000000)⟩, ⟨areaIndex (6,7,9), true, (6169/62500)⟩, ⟨areaIndex (4,5,6), true, (3491/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [181, 205, 217, 0, 220, 30, 3], ⟨areaIndex (1,6,7), true, (121341/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [180, 42, 218, 22, 18, 34, 233], ⟨areaIndex (0,1,7), true, (154927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [179, 209, 214, 4, 228, 14, 222], ⟨areaIndex (2,6,7), true, (51447/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [150, 2, 4, 210, 231, 29, 229], ⟨areaIndex (2,3,7), true, (799/8000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [151, 3, 5, 211, 213, 205, 33], ⟨areaIndex (5,7,9), true, (31497/250000)⟩⟩, ⟨.polynomial 0, [252, 242, 17], ⟨areaIndex (0,2,4), true, (372253/1000000)⟩⟩, ⟨.polynomial 22, [253, 11, 28], ⟨areaIndex (0,2,5), true, (180321/500000)⟩⟩, ⟨.polynomial 23, [254, 238, 4], ⟨areaIndex (0,2,7), true, (144447/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,2,7), true, (144447/500000)⟩, ⟨areaIndex (0,2,5), true, (180321/500000)⟩, ⟨areaIndex (0,2,4), true, (372253/1000000)⟩, ⟨areaIndex (5,7,9), true, (31497/250000)⟩, ⟨areaIndex (2,3,7), true, (799/8000)⟩, ⟨areaIndex (2,6,7), true, (51447/500000)⟩, ⟨areaIndex (0,1,7), true, (154927/1000000)⟩, ⟨areaIndex (1,6,7), true, (121341/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 24, [249, 245, 19], ⟨areaIndex (0,3,4), true, (210113/500000)⟩⟩, ⟨.polynomial 25, [250, 14, 19], ⟨areaIndex (0,3,5), true, (53579/125000)⟩⟩, ⟨.polynomial 26, [251, 241, 19], ⟨areaIndex (0,3,7), true, (331463/1000000)⟩⟩, ⟨.polynomial 27, [252, 241, 19], ⟨areaIndex (0,3,8), true, (45521/125000)⟩⟩, ⟨.polynomial 28, [246, 10, 214], ⟨areaIndex (0,5,1), true, (340927/1000000)⟩⟩, ⟨.polynomial 29, [13, 28, 220], ⟨areaIndex (2,4,1), true, (124317/250000)⟩⟩, ⟨.polynomial 41, [14, 231, 219], ⟨areaIndex (2,4,9), true, (423847/1000000)⟩⟩, ⟨.polynomial 30, [222, 16, 14], ⟨areaIndex (4,1,6), true, (44379/125000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,1,6), true, (44379/125000)⟩, ⟨areaIndex (2,4,9), true, (423847/1000000)⟩, ⟨areaIndex (2,4,1), true, (124317/250000)⟩, ⟨areaIndex (0,5,1), true, (340927/1000000)⟩, ⟨areaIndex (0,3,8), true, (45521/125000)⟩, ⟨areaIndex (0,3,7), true, (331463/1000000)⟩, ⟨areaIndex (0,3,5), true, (53579/125000)⟩, ⟨areaIndex (0,3,4), true, (210113/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [20, 11, 22], ⟨areaIndex (5,6,9), true, (328449/1000000)⟩⟩, ⟨.polynomial 33, [7, 247, 258, 31, 203], ⟨areaIndex (0,5,6), true, (49769/500000)⟩⟩, ⟨.polynomial 1, [12, 238, 265, 4, 210], ⟨areaIndex (2,4,6), true, (186581/1000000)⟩⟩, ⟨.polynomial 3, [247, 239, 245, 5, 163], ⟨areaIndex (2,3,1), true, (201/1600)⟩⟩, ⟨.polynomial 4, [33, 234, 8, 235, 209], ⟨areaIndex (3,1,8), true, (110921/500000)⟩⟩, ⟨.polynomial 5, [34, 222, 253, 234, 205], ⟨areaIndex (3,1,9), true, (3367/31250)⟩⟩, ⟨.polynomial 39, [269, 6, 259, 242, 166], ⟨areaIndex (0,1,6), true, (95353/1000000)⟩⟩, ⟨.polynomial 10, [13, 243, 236, 270, 10, 249, 210], ⟨areaIndex (2,5,6), true, (42061/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,6), true, (42061/250000)⟩, ⟨areaIndex (0,1,6), true, (95353/1000000)⟩, ⟨areaIndex (3,1,9), true, (3367/31250)⟩, ⟨areaIndex (3,1,8), true, (110921/500000)⟩, ⟨areaIndex (2,3,1), true, (201/1600)⟩, ⟨areaIndex (2,4,6), true, (186581/1000000)⟩, ⟨areaIndex (0,5,6), true, (49769/500000)⟩, ⟨areaIndex (5,6,9), true, (328449/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 11, [17, 231, 258, 10, 16, 235, 209], ⟨areaIndex (2,5,7), true, (153343/1000000)⟩⟩, ⟨.polynomial 12, [15, 232, 259, 240, 14, 236, 210], ⟨areaIndex (3,5,7), true, (6389/40000)⟩⟩, ⟨.polynomial 35, [19, 223, 13, 243, 43, 21, 206], ⟨areaIndex (0,7,9), true, (119939/1000000)⟩⟩, ⟨.polynomial 13, [274, 264, 8], ⟨areaIndex (0,2,4), true, (372581/1000000)⟩⟩, ⟨.polynomial 40, [275, 5, 248], ⟨areaIndex (0,2,1), true, (281353/1000000)⟩⟩, ⟨.polynomial 36, [270, 11, 39], ⟨areaIndex (0,3,5), true, (428649/1000000)⟩⟩, ⟨.polynomial 19, [22, 222], ⟨areaIndex (2,1,7), true, (333/2000)⟩⟩, ⟨.polynomial 21, [1, 217], ⟨areaIndex (0,5,8), true, (187473/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,5,8), true, (187473/1000000)⟩, ⟨areaIndex (2,1,7), true, (333/2000)⟩, ⟨areaIndex (0,3,5), true, (428649/1000000)⟩, ⟨areaIndex (0,2,1), true, (281353/1000000)⟩, ⟨areaIndex (0,2,4), true, (372581/1000000)⟩, ⟨areaIndex (0,7,9), true, (119939/1000000)⟩, ⟨areaIndex (3,5,7), true, (6389/40000)⟩, ⟨areaIndex (2,5,7), true, (153343/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [19], ⟨areaIndex (0,3,1), true, (340927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [225, 253, 10, 280, 5, 19], ⟨areaIndex (2,4,6), true, (186651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [226, 254, 11, 281, 25, 262, 249], ⟨areaIndex (3,4,6), true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [227, 255, 12, 282, 5, 262, 248], ⟨areaIndex (3,5,6), true, (118069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [228, 256, 13, 283, 25, 32, 248], ⟨areaIndex (3,6,7), true, (145681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [229, 257, 14, 284, 25, 261, 16], ⟨areaIndex (3,6,8), true, (178833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [230, 258, 15, 285, 276, 261, 249], ⟨areaIndex (4,5,6), true, (139657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [231, 259, 16, 286, 12, 256, 236], ⟨areaIndex (6,7,9), true, (4939/50000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (6,7,9), true, (4939/50000)⟩, ⟨areaIndex (4,5,6), true, (139657/1000000)⟩, ⟨areaIndex (3,6,8), true, (178833/1000000)⟩, ⟨areaIndex (3,6,7), true, (145681/1000000)⟩, ⟨areaIndex (3,5,6), true, (118069/500000)⟩, ⟨areaIndex (3,4,6), true, (234331/1000000)⟩, ⟨areaIndex (2,4,6), true, (186651/1000000)⟩, ⟨areaIndex (0,3,1), true, (340927/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [226, 2, 270, 281, 10, 8], ⟨areaIndex (0,5,6), true, (1991/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [227, 3, 271, 282, 275, 15, 240], ⟨areaIndex (5,6,7), true, (103781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [228, 4, 272, 283, 274, 20, 238], ⟨areaIndex (1,6,9), true, (47691/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [227, 245, 41, 277, 34, 259, 258], ⟨areaIndex (3,4,7), true, (207719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [228, 246, 42, 278, 281, 5, 28], ⟨areaIndex (4,6,7), true, (1127/8000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [228, 40, 18, 279, 17, 268, 30], ⟨areaIndex (2,4,7), true, (238207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [227, 251, 263, 0, 266, 30, 3], ⟨areaIndex (1,6,7), true, (2429/20000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [226, 42, 264, 22, 18, 34, 279], ⟨areaIndex (0,1,7), true, (31027/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,1,7), true, (31027/200000)⟩, ⟨areaIndex (1,6,7), true, (2429/20000)⟩, ⟨areaIndex (2,4,7), true, (238207/1000000)⟩, ⟨areaIndex (4,6,7), true, (1127/8000)⟩, ⟨areaIndex (3,4,7), true, (207719/1000000)⟩, ⟨areaIndex (1,6,9), true, (47691/500000)⟩, ⟨areaIndex (5,6,7), true, (103781/1000000)⟩, ⟨areaIndex (0,5,6), true, (1991/20000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [225, 255, 260, 4, 274, 14, 268], ⟨areaIndex (2,6,7), true, (12867/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [196, 2, 4, 256, 277, 29, 275], ⟨areaIndex (2,3,7), true, (99943/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [197, 3, 5, 257, 259, 251, 33], ⟨areaIndex (5,7,9), true, (394/3125)⟩⟩, ⟨.polynomial 0, [298, 288, 17], ⟨areaIndex (0,2,4), true, (372651/1000000)⟩⟩, ⟨.polynomial 22, [299, 11, 28], ⟨areaIndex (0,2,5), true, (180397/500000)⟩⟩, ⟨.polynomial 23, [300, 284, 4], ⟨areaIndex (0,2,7), true, (36117/125000)⟩⟩, ⟨.polynomial 24, [295, 291, 19], ⟨areaIndex (0,3,4), true, (420331/1000000)⟩⟩, ⟨.polynomial 25, [296, 14, 19], ⟨areaIndex (0,3,5), true, (26793/62500)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,5), true, (26793/62500)⟩, ⟨areaIndex (0,3,4), true, (420331/1000000)⟩, ⟨areaIndex (0,2,7), true, (36117/125000)⟩, ⟨areaIndex (0,2,5), true, (180397/500000)⟩, ⟨areaIndex (0,2,4), true, (372651/1000000)⟩, ⟨areaIndex (5,7,9), true, (394/3125)⟩, ⟨areaIndex (2,3,7), true, (99943/1000000)⟩, ⟨areaIndex (2,6,7), true, (12867/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [297, 287, 19], ⟨areaIndex (0,3,7), true, (331681/1000000)⟩⟩, ⟨.polynomial 27, [298, 287, 19], ⟨areaIndex (0,3,8), true, (364833/1000000)⟩⟩, ⟨.polynomial 28, [292, 10, 260], ⟨areaIndex (0,5,1), true, (68227/200000)⟩⟩, ⟨.polynomial 29, [13, 28, 266], ⟨areaIndex (2,4,1), true, (497707/1000000)⟩⟩, ⟨.polynomial 41, [14, 277, 265], ⟨areaIndex (2,4,9), true, (424207/1000000)⟩⟩, ⟨.polynomial 30, [268, 16, 14], ⟨areaIndex (4,1,6), true, (14213/40000)⟩⟩, ⟨.polynomial 32, [20, 11, 22], ⟨areaIndex (5,6,9), true, (328641/1000000)⟩⟩, ⟨.polynomial 33, [7, 293, 304, 31, 249], ⟨areaIndex (0,5,6), true, (24889/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,6), true, (24889/250000)⟩, ⟨areaIndex (5,6,9), true, (328641/1000000)⟩, ⟨areaIndex (4,1,6), true, (14213/40000)⟩, ⟨areaIndex (2,4,9), true, (424207/1000000)⟩, ⟨areaIndex (2,4,1), true, (497707/1000000)⟩, ⟨areaIndex (0,5,1), true, (68227/200000)⟩, ⟨areaIndex (0,3,8), true, (364833/1000000)⟩, ⟨areaIndex (0,3,7), true, (331681/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 1, [12, 284, 311, 4, 256], ⟨areaIndex (2,4,6), true, (4669/25000)⟩⟩, ⟨.polynomial 3, [293, 285, 291, 5, 209], ⟨areaIndex (2,3,1), true, (62859/500000)⟩⟩, ⟨.polynomial 4, [33, 280, 8, 281, 255], ⟨areaIndex (3,1,8), true, (111129/500000)⟩⟩, ⟨.polynomial 5, [34, 268, 299, 280, 251], ⟨areaIndex (3,1,9), true, (21569/200000)⟩⟩, ⟨.polynomial 39, [315, 6, 305, 288, 212], ⟨areaIndex (0,1,6), true, (11927/125000)⟩⟩, ⟨.polynomial 10, [13, 289, 282, 316, 10, 295, 256], ⟨areaIndex (2,5,6), true, (84141/500000)⟩⟩, ⟨.polynomial 11, [17, 277, 304, 10, 16, 281, 255], ⟨areaIndex (2,5,7), true, (153423/1000000)⟩⟩, ⟨.polynomial 12, [15, 278, 305, 286, 14, 282, 256], ⟨areaIndex (3,5,7), true, (19971/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,5,7), true, (19971/125000)⟩, ⟨areaIndex (2,5,7), true, (153423/1000000)⟩, ⟨areaIndex (2,5,6), true, (84141/500000)⟩, ⟨areaIndex (0,1,6), true, (11927/125000)⟩, ⟨areaIndex (3,1,9), true, (21569/200000)⟩, ⟨areaIndex (3,1,8), true, (111129/500000)⟩, ⟨areaIndex (2,3,1), true, (62859/500000)⟩, ⟨areaIndex (2,4,6), true, (4669/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [19, 269, 13, 289, 43, 21, 252], ⟨areaIndex (0,7,9), true, (120039/1000000)⟩⟩, ⟨.polynomial 13, [320, 310, 8], ⟨areaIndex (0,2,4), true, (9319/25000)⟩⟩, ⟨.polynomial 40, [321, 5, 294], ⟨areaIndex (0,2,1), true, (35177/125000)⟩⟩, ⟨.polynomial 36, [316, 11, 39], ⟨areaIndex (0,3,5), true, (214347/500000)⟩⟩, ⟨.polynomial 19, [22, 268], ⟨areaIndex (2,1,7), true, (41631/250000)⟩⟩, ⟨.polynomial 21, [1, 263], ⟨areaIndex (0,5,8), true, (187493/1000000)⟩⟩, ⟨.polynomial 38, [19], ⟨areaIndex (0,3,1), true, (68227/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [271, 299, 10, 326, 5, 19], ⟨areaIndex (2,4,6), true, (5837/31250)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,6), true, (5837/31250)⟩, ⟨areaIndex (0,3,1), true, (68227/200000)⟩, ⟨areaIndex (0,5,8), true, (187493/1000000)⟩, ⟨areaIndex (2,1,7), true, (41631/250000)⟩, ⟨areaIndex (0,3,5), true, (214347/500000)⟩, ⟨areaIndex (0,2,1), true, (35177/125000)⟩, ⟨areaIndex (0,2,4), true, (9319/25000)⟩, ⟨areaIndex (0,7,9), true, (120039/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [272, 300, 11, 327, 25, 308, 295], ⟨areaIndex (3,4,6), true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [273, 301, 12, 328, 5, 308, 294], ⟨areaIndex (3,5,6), true, (59037/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [274, 302, 13, 329, 25, 32, 294], ⟨areaIndex (3,6,7), true, (9109/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [275, 303, 14, 330, 25, 307, 16], ⟨areaIndex (3,6,8), true, (35813/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [276, 304, 15, 331, 322, 307, 295], ⟨areaIndex (4,5,6), true, (69831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [277, 305, 16, 332, 12, 302, 282], ⟨areaIndex (6,7,9), true, (49401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [272, 2, 316, 327, 10, 8], ⟨areaIndex (0,5,6), true, (2489/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [273, 3, 317, 328, 321, 15, 286], ⟨areaIndex (5,6,7), true, (25947/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (5,6,7), true, (25947/250000)⟩, ⟨areaIndex (0,5,6), true, (2489/25000)⟩, ⟨areaIndex (6,7,9), true, (49401/500000)⟩, ⟨areaIndex (4,5,6), true, (69831/500000)⟩, ⟨areaIndex (3,6,8), true, (35813/200000)⟩, ⟨areaIndex (3,6,7), true, (9109/62500)⟩, ⟨areaIndex (3,5,6), true, (59037/250000)⟩, ⟨areaIndex (3,4,6), true, (234353/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [274, 4, 318, 329, 320, 20, 284], ⟨areaIndex (1,6,9), true, (47699/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [273, 291, 41, 323, 34, 305, 304], ⟨areaIndex (3,4,7), true, (207733/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [274, 292, 42, 324, 327, 5, 28], ⟨areaIndex (4,6,7), true, (35233/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [274, 40, 18, 325, 17, 314, 30], ⟨areaIndex (2,4,7), true, (238321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [273, 297, 309, 0, 312, 30, 3], ⟨areaIndex (1,6,7), true, (24297/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [272, 42, 310, 22, 18, 34, 325], ⟨areaIndex (0,1,7), true, (77597/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [271, 301, 306, 4, 320, 14, 314], ⟨areaIndex (2,6,7), true, (2059/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [242, 2, 4, 302, 323, 29, 321], ⟨areaIndex (2,3,7), true, (49983/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,7), true, (49983/500000)⟩, ⟨areaIndex (2,6,7), true, (2059/20000)⟩, ⟨areaIndex (0,1,7), true, (77597/500000)⟩, ⟨areaIndex (1,6,7), true, (24297/200000)⟩, ⟨areaIndex (2,4,7), true, (238321/1000000)⟩, ⟨areaIndex (4,6,7), true, (35233/250000)⟩, ⟨areaIndex (3,4,7), true, (207733/1000000)⟩, ⟨areaIndex (1,6,9), true, (47699/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [243, 3, 5, 303, 305, 297, 33], ⟨areaIndex (5,7,9), true, (126107/1000000)⟩⟩, ⟨.polynomial 0, [344, 334, 17], ⟨areaIndex (0,2,4), true, (23299/62500)⟩⟩, ⟨.polynomial 22, [345, 11, 28], ⟨areaIndex (0,2,5), true, (180421/500000)⟩⟩, ⟨.polynomial 23, [346, 330, 4], ⟨areaIndex (0,2,7), true, (5779/20000)⟩⟩, ⟨.polynomial 24, [341, 337, 19], ⟨areaIndex (0,3,4), true, (420353/1000000)⟩⟩, ⟨.polynomial 25, [342, 14, 19], ⟨areaIndex (0,3,5), true, (107177/250000)⟩⟩, ⟨.polynomial 26, [343, 333, 19], ⟨areaIndex (0,3,7), true, (10367/31250)⟩⟩, ⟨.polynomial 27, [344, 333, 19], ⟨areaIndex (0,3,8), true, (73013/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,8), true, (73013/200000)⟩, ⟨areaIndex (0,3,7), true, (10367/31250)⟩, ⟨areaIndex (0,3,5), true, (107177/250000)⟩, ⟨areaIndex (0,3,4), true, (420353/1000000)⟩, ⟨areaIndex (0,2,7), true, (5779/20000)⟩, ⟨areaIndex (0,2,5), true, (180421/500000)⟩, ⟨areaIndex (0,2,4), true, (23299/62500)⟩, ⟨areaIndex (5,7,9), true, (126107/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 28, [338, 10, 306], ⟨areaIndex (0,5,1), true, (170597/500000)⟩⟩, ⟨.polynomial 29, [13, 28, 312], ⟨areaIndex (2,4,1), true, (99569/200000)⟩⟩, ⟨.polynomial 41, [14, 323, 311], ⟨areaIndex (2,4,9), true, (424321/1000000)⟩⟩, ⟨.polynomial 30, [314, 16, 14], ⟨areaIndex (4,1,6), true, (355417/1000000)⟩⟩, ⟨.polynomial 32, [20, 11, 22], ⟨areaIndex (5,6,9), true, (328697/1000000)⟩⟩, ⟨.polynomial 33, [7, 339, 350, 31, 295], ⟨areaIndex (0,5,6), true, (99563/1000000)⟩⟩, ⟨.polynomial 1, [12, 330, 357, 4, 302], ⟨areaIndex (2,4,6), true, (93409/500000)⟩⟩, ⟨.polynomial 3, [339, 331, 337, 5, 255], ⟨areaIndex (2,3,1), true, (31437/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,1), true, (31437/250000)⟩, ⟨areaIndex (2,4,6), true, (93409/500000)⟩, ⟨areaIndex (0,5,6), true, (99563/1000000)⟩, ⟨areaIndex (5,6,9), true, (328697/1000000)⟩, ⟨areaIndex (4,1,6), true, (355417/1000000)⟩, ⟨areaIndex (2,4,9), true, (424321/1000000)⟩, ⟨areaIndex (2,4,1), true, (99569/200000)⟩, ⟨areaIndex (0,5,1), true, (170597/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [33, 326, 8, 327, 301], ⟨areaIndex (3,1,8), true, (111199/500000)⟩⟩, ⟨.polynomial 5, [34, 314, 345, 326, 297], ⟨areaIndex (3,1,9), true, (863/8000)⟩⟩, ⟨.polynomial 39, [361, 6, 351, 334, 258], ⟨areaIndex (0,1,6), true, (19087/200000)⟩⟩, ⟨.polynomial 10, [13, 335, 328, 362, 10, 341, 302], ⟨areaIndex (2,5,6), true, (168293/1000000)⟩⟩, ⟨.polynomial 11, [17, 323, 350, 10, 16, 327, 301], ⟨areaIndex (2,5,7), true, (19181/125000)⟩⟩, ⟨.polynomial 12, [15, 324, 351, 332, 14, 328, 302], ⟨areaIndex (3,5,7), true, (7989/50000)⟩⟩, ⟨.polynomial 35, [19, 315, 13, 335, 43, 21, 298], ⟨areaIndex (0,7,9), true, (120069/1000000)⟩⟩, ⟨.polynomial 13, [366, 356, 8], ⟨areaIndex (0,2,4), true, (186409/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,2,4), true, (186409/500000)⟩, ⟨areaIndex (0,7,9), true, (120069/1000000)⟩, ⟨areaIndex (3,5,7), true, (7989/50000)⟩, ⟨areaIndex (2,5,7), true, (19181/125000)⟩, ⟨areaIndex (2,5,6), true, (168293/1000000)⟩, ⟨areaIndex (0,1,6), true, (19087/200000)⟩, ⟨areaIndex (3,1,9), true, (863/8000)⟩, ⟨areaIndex (3,1,8), true, (111199/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [367, 5, 340], ⟨areaIndex (0,2,1), true, (56287/200000)⟩⟩, ⟨.polynomial 36, [362, 11, 39], ⟨areaIndex (0,3,5), true, (428711/1000000)⟩⟩, ⟨.polynomial 19, [22, 314], ⟨areaIndex (2,1,7), true, (41633/250000)⟩⟩, ⟨.polynomial 21, [1, 309], ⟨areaIndex (0,5,8), true, (3/16)⟩⟩, ⟨.polynomial 38, [19], ⟨areaIndex (0,3,1), true, (170597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [317, 345, 10, 372, 5, 19], ⟨areaIndex (2,4,6), true, (93413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [318, 346, 11, 373, 25, 354, 341], ⟨areaIndex (3,4,6), true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [319, 347, 12, 374, 5, 354, 340], ⟨areaIndex (3,5,6), true, (29519/125000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,5,6), true, (29519/125000)⟩, ⟨areaIndex (3,4,6), true, (117179/500000)⟩, ⟨areaIndex (2,4,6), true, (93413/500000)⟩, ⟨areaIndex (0,3,1), true, (170597/500000)⟩, ⟨areaIndex (0,5,8), true, (3/16)⟩, ⟨areaIndex (2,1,7), true, (41633/250000)⟩, ⟨areaIndex (0,3,5), true, (428711/1000000)⟩, ⟨areaIndex (0,2,1), true, (56287/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [320, 348, 13, 375, 25, 32, 340], ⟨areaIndex (3,6,7), true, (145763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [321, 349, 14, 376, 25, 353, 16], ⟨areaIndex (3,6,8), true, (35829/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [322, 350, 15, 377, 368, 353, 341], ⟨areaIndex (4,5,6), true, (8729/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [323, 351, 16, 378, 12, 348, 328], ⟨areaIndex (6,7,9), true, (12351/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [318, 2, 362, 373, 10, 8], ⟨areaIndex (0,5,6), true, (24891/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [319, 3, 363, 374, 367, 15, 332], ⟨areaIndex (5,6,7), true, (10379/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [320, 4, 364, 375, 366, 20, 330], ⟨areaIndex (1,6,9), true, (95403/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [319, 337, 41, 369, 34, 351, 350], ⟨areaIndex (3,4,7), true, (207737/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,7), true, (207737/1000000)⟩, ⟨areaIndex (1,6,9), true, (95403/1000000)⟩, ⟨areaIndex (5,6,7), true, (10379/100000)⟩, ⟨areaIndex (0,5,6), true, (24891/250000)⟩, ⟨areaIndex (6,7,9), true, (12351/125000)⟩, ⟨areaIndex (4,5,6), true, (8729/62500)⟩, ⟨areaIndex (3,6,8), true, (35829/200000)⟩, ⟨areaIndex (3,6,7), true, (145763/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [320, 338, 42, 370, 373, 5, 28], ⟨areaIndex (4,6,7), true, (2819/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [320, 40, 18, 371, 17, 360, 30], ⟨areaIndex (2,4,7), true, (238357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [319, 343, 355, 0, 358, 30, 3], ⟨areaIndex (1,6,7), true, (121497/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [318, 42, 356, 22, 18, 34, 371], ⟨areaIndex (0,1,7), true, (38803/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [317, 347, 352, 4, 366, 14, 360], ⟨areaIndex (2,6,7), true, (20591/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [288, 2, 4, 348, 369, 29, 367], ⟨areaIndex (2,3,7), true, (99973/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [289, 3, 5, 349, 351, 343, 33], ⟨areaIndex (5,7,9), true, (25223/200000)⟩⟩, ⟨.polynomial 0, [390, 380, 17], ⟨areaIndex (0,2,4), true, (186413/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,4), true, (186413/500000)⟩, ⟨areaIndex (5,7,9), true, (25223/200000)⟩, ⟨areaIndex (2,3,7), true, (99973/1000000)⟩, ⟨areaIndex (2,6,7), true, (20591/200000)⟩, ⟨areaIndex (0,1,7), true, (38803/250000)⟩, ⟨areaIndex (1,6,7), true, (121497/1000000)⟩, ⟨areaIndex (2,4,7), true, (238357/1000000)⟩, ⟨areaIndex (4,6,7), true, (2819/20000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [391, 11, 28], ⟨areaIndex (0,2,5), true, (360857/1000000)⟩⟩, ⟨.polynomial 23, [392, 376, 4], ⟨areaIndex (0,2,7), true, (57791/200000)⟩⟩, ⟨.polynomial 24, [387, 383, 19], ⟨areaIndex (0,3,4), true, (210179/500000)⟩⟩, ⟨.polynomial 25, [388, 14, 19], ⟨areaIndex (0,3,5), true, (107179/250000)⟩⟩, ⟨.polynomial 26, [389, 379, 19], ⟨areaIndex (0,3,7), true, (331763/1000000)⟩⟩, ⟨.polynomial 27, [390, 379, 19], ⟨areaIndex (0,3,8), true, (73029/200000)⟩⟩, ⟨.polynomial 28, [384, 10, 352], ⟨areaIndex (0,5,1), true, (85303/250000)⟩⟩, ⟨.polynomial 29, [13, 28, 358], ⟨areaIndex (2,4,1), true, (497889/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,4,1), true, (497889/1000000)⟩, ⟨areaIndex (0,5,1), true, (85303/250000)⟩, ⟨areaIndex (0,3,8), true, (73029/200000)⟩, ⟨areaIndex (0,3,7), true, (331763/1000000)⟩, ⟨areaIndex (0,3,5), true, (107179/250000)⟩, ⟨areaIndex (0,3,4), true, (210179/500000)⟩, ⟨areaIndex (0,2,7), true, (57791/200000)⟩, ⟨areaIndex (0,2,5), true, (360857/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [14, 369, 357], ⟨areaIndex (2,4,9), true, (424357/1000000)⟩⟩, ⟨.polynomial 30, [360, 16, 14], ⟨areaIndex (4,1,6), true, (355447/1000000)⟩⟩, ⟨.polynomial 32, [20, 11, 22], ⟨areaIndex (5,6,9), true, (328713/1000000)⟩⟩, ⟨.polynomial 33, [7, 385, 396, 31, 341], ⟨areaIndex (0,5,6), true, (19913/200000)⟩⟩, ⟨.polynomial 1, [12, 376, 403, 4, 348], ⟨areaIndex (2,4,6), true, (186837/1000000)⟩⟩, ⟨.polynomial 3, [385, 377, 383, 5, 301], ⟨areaIndex (2,3,1), true, (125757/1000000)⟩⟩, ⟨.polynomial 4, [33, 372, 8, 373, 347], ⟨areaIndex (3,1,8), true, (44489/200000)⟩⟩, ⟨.polynomial 42, [12, 369, 397, 373, 337], ⟨areaIndex (0,4,8), true, (2347/25000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,8), true, (2347/25000)⟩, ⟨areaIndex (3,1,8), true, (44489/200000)⟩, ⟨areaIndex (2,3,1), true, (125757/1000000)⟩, ⟨areaIndex (2,4,6), true, (186837/1000000)⟩, ⟨areaIndex (0,5,6), true, (19913/200000)⟩, ⟨areaIndex (5,6,9), true, (328713/1000000)⟩, ⟨areaIndex (4,1,6), true, (355447/1000000)⟩, ⟨areaIndex (2,4,9), true, (424357/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 5, [35, 361, 392, 373, 344], ⟨areaIndex (3,1,9), true, (107883/1000000)⟩⟩, ⟨.polynomial 39, [408, 7, 398, 381, 305], ⟨areaIndex (0,1,6), true, (95441/1000000)⟩⟩, ⟨.polynomial 10, [14, 382, 375, 409, 11, 388, 349], ⟨areaIndex (2,5,6), true, (21037/125000)⟩⟩, ⟨.polynomial 11, [18, 370, 397, 11, 17, 374, 348], ⟨areaIndex (2,5,7), true, (9591/62500)⟩⟩, ⟨.polynomial 35, [19, 361, 13, 381, 43, 21, 344], ⟨areaIndex (0,7,9), true, (60039/500000)⟩⟩, ⟨.polynomial 13, [412, 402, 8], ⟨areaIndex (0,2,4), true, (372837/1000000)⟩⟩, ⟨.polynomial 40, [413, 4, 386], ⟨areaIndex (0,2,1), true, (281441/1000000)⟩⟩, ⟨.polynomial 36, [408, 11, 39], ⟨areaIndex (0,3,5), true, (428717/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,3,5), true, (428717/1000000)⟩, ⟨areaIndex (0,2,1), true, (281441/1000000)⟩, ⟨areaIndex (0,2,4), true, (372837/1000000)⟩, ⟨areaIndex (0,7,9), true, (60039/500000)⟩, ⟨areaIndex (2,5,7), true, (9591/62500)⟩, ⟨areaIndex (2,5,6), true, (21037/125000)⟩, ⟨areaIndex (0,1,6), true, (95441/1000000)⟩, ⟨areaIndex (3,1,9), true, (107883/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [22, 360], ⟨areaIndex (2,1,7), true, (33307/200000)⟩⟩, ⟨.polynomial 21, [1, 355], ⟨areaIndex (0,5,8), true, (187503/1000000)⟩⟩, ⟨.polynomial 38, [19], ⟨areaIndex (0,3,1), true, (85303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [363, 391, 9, 418, 5, 19], ⟨areaIndex (2,4,6), true, (186839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [364, 392, 10, 419, 25, 400, 387], ⟨areaIndex (3,4,6), true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [365, 393, 11, 420, 5, 400, 386], ⟨areaIndex (3,5,6), true, (236153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [366, 394, 12, 421, 25, 32, 386], ⟨areaIndex (3,6,7), true, (145769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [367, 395, 13, 422, 25, 399, 16], ⟨areaIndex (3,6,8), true, (44793/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,6,8), true, (44793/250000)⟩, ⟨areaIndex (3,6,7), true, (145769/1000000)⟩, ⟨areaIndex (3,5,6), true, (236153/1000000)⟩, ⟨areaIndex (3,4,6), true, (234359/1000000)⟩, ⟨areaIndex (2,4,6), true, (186839/1000000)⟩, ⟨areaIndex (0,3,1), true, (85303/250000)⟩, ⟨areaIndex (0,5,8), true, (187503/1000000)⟩, ⟨areaIndex (2,1,7), true, (33307/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [364, 2, 20, 417, 16, 390, 386], ⟨areaIndex (4,6,8), true, (93237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [363, 1, 407, 418, 9, 7], ⟨areaIndex (0,5,6), true, (49783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [364, 2, 408, 419, 410, 17, 374], ⟨areaIndex (1,6,9), true, (23851/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [363, 381, 39, 413, 416, 48, 25], ⟨areaIndex (4,6,7), true, (28191/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [363, 37, 15, 414, 14, 403, 27], ⟨areaIndex (2,4,7), true, (7449/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [364, 38, 16, 415, 21, 391, 385], ⟨areaIndex (4,7,8), true, (5823/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [363, 387, 399, 1, 402, 28, 3], ⟨areaIndex (1,6,7), true, (243/2000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [362, 40, 400, 19, 16, 32, 415], ⟨areaIndex (0,1,7), true, (155217/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,1,7), true, (155217/1000000)⟩, ⟨areaIndex (1,6,7), true, (243/2000)⟩, ⟨areaIndex (4,7,8), true, (5823/62500)⟩, ⟨areaIndex (2,4,7), true, (7449/31250)⟩, ⟨areaIndex (4,6,7), true, (28191/200000)⟩, ⟨areaIndex (1,6,9), true, (23851/250000)⟩, ⟨areaIndex (0,5,6), true, (49783/500000)⟩, ⟨areaIndex (4,6,8), true, (93237/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [361, 391, 396, 48, 410, 12, 404], ⟨areaIndex (2,6,7), true, (25739/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [332, 2, 5, 392, 413, 27, 411], ⟨areaIndex (2,3,7), true, (3999/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [333, 3, 6, 393, 395, 387, 31], ⟨areaIndex (5,7,9), true, (63059/500000)⟩⟩, ⟨.polynomial 0, [434, 424, 15], ⟨areaIndex (0,2,4), true, (372839/1000000)⟩⟩, ⟨.polynomial 22, [435, 10, 25], ⟨areaIndex (0,2,5), true, (180431/500000)⟩⟩, ⟨.polynomial 23, [436, 420, 4], ⟨areaIndex (0,2,7), true, (72239/250000)⟩⟩, ⟨.polynomial 24, [431, 427, 17], ⟨areaIndex (0,3,4), true, (420359/1000000)⟩⟩, ⟨.polynomial 25, [432, 13, 17], ⟨areaIndex (0,3,5), true, (428719/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,5), true, (428719/1000000)⟩, ⟨areaIndex (0,3,4), true, (420359/1000000)⟩, ⟨areaIndex (0,2,7), true, (72239/250000)⟩, ⟨areaIndex (0,2,5), true, (180431/500000)⟩, ⟨areaIndex (0,2,4), true, (372839/1000000)⟩, ⟨areaIndex (5,7,9), true, (63059/500000)⟩, ⟨areaIndex (2,3,7), true, (3999/40000)⟩, ⟨areaIndex (2,6,7), true, (25739/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 26, [433, 423, 17], ⟨areaIndex (0,3,7), true, (331769/1000000)⟩⟩, ⟨.polynomial 27, [434, 423, 17], ⟨areaIndex (0,3,8), true, (91293/250000)⟩⟩, ⟨.polynomial 28, [428, 10, 396], ⟨areaIndex (0,5,1), true, (341217/1000000)⟩⟩, ⟨.polynomial 29, [14, 26, 402], ⟨areaIndex (2,4,1), true, (497903/1000000)⟩⟩, ⟨.polynomial 41, [15, 413, 401], ⟨areaIndex (2,4,9), true, (26523/62500)⟩⟩, ⟨.polynomial 30, [404, 17, 14], ⟨areaIndex (4,1,6), true, (71091/200000)⟩⟩, ⟨.polynomial 1, [10, 418, 445, 2, 390], ⟨areaIndex (2,4,6), true, (186843/1000000)⟩⟩, ⟨.polynomial 43, [7, 413, 5, 415, 388], ⟨areaIndex (3,5,8), true, (101237/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,8), true, (101237/1000000)⟩, ⟨areaIndex (2,4,6), true, (186843/1000000)⟩, ⟨areaIndex (4,1,6), true, (71091/200000)⟩, ⟨areaIndex (2,4,9), true, (26523/62500)⟩, ⟨areaIndex (2,4,1), true, (497903/1000000)⟩, ⟨areaIndex (0,5,1), true, (341217/1000000)⟩, ⟨areaIndex (0,3,8), true, (91293/250000)⟩, ⟨areaIndex (0,3,7), true, (331769/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 4, [29, 414, 6, 415, 389], ⟨areaIndex (3,1,8), true, (222461/1000000)⟩⟩, ⟨.polynomial 5, [30, 402, 433, 414, 385], ⟨areaIndex (3,1,9), true, (21577/200000)⟩⟩, ⟨.polynomial 39, [449, 4, 439, 422, 346], ⟨areaIndex (0,1,6), true, (95443/1000000)⟩⟩, ⟨.polynomial 10, [11, 423, 416, 450, 8, 429, 390], ⟨areaIndex (2,5,6), true, (84149/500000)⟩⟩, ⟨.polynomial 11, [15, 411, 438, 8, 14, 415, 389], ⟨areaIndex (2,5,7), true, (153459/1000000)⟩⟩, ⟨.polynomial 35, [16, 402, 10, 422, 38, 18, 385], ⟨areaIndex (0,7,9), true, (120081/1000000)⟩⟩, ⟨.polynomial 13, [453, 443, 7], ⟨areaIndex (0,2,4), true, (372843/1000000)⟩⟩, ⟨.polynomial 44, [454, 29, 3], ⟨areaIndex (0,2,5), true, (11277/31250)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,2,5), true, (11277/31250)⟩, ⟨areaIndex (0,2,4), true, (372843/1000000)⟩, ⟨areaIndex (0,7,9), true, (120081/1000000)⟩, ⟨areaIndex (2,5,7), true, (153459/1000000)⟩, ⟨areaIndex (2,5,6), true, (84149/500000)⟩, ⟨areaIndex (0,1,6), true, (95443/1000000)⟩, ⟨areaIndex (3,1,9), true, (21577/200000)⟩, ⟨areaIndex (3,1,8), true, (222461/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [455, 5, 428], ⟨areaIndex (0,2,1), true, (281443/1000000)⟩⟩, ⟨.polynomial 19, [19, 401], ⟨areaIndex (2,1,7), true, (20817/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [402, 430, 7, 457, 3, 14], ⟨areaIndex (2,4,6), true, (46711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [403, 431, 8, 458, 18, 25, 423], ⟨areaIndex (3,6,7), true, (14577/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [404, 432, 9, 459, 18, 436, 11], ⟨areaIndex (3,6,8), true, (89591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [405, 433, 10, 460, 7, 430, 410], ⟨areaIndex (6,7,9), true, (98811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [400, 1, 444, 455, 402, 14], ⟨areaIndex (3,5,6), false, (576897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [401, 2, 445, 456, 447, 13, 411], ⟨areaIndex (1,6,9), true, (19081/200000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (1,6,9), true, (19081/200000)⟩, ⟨areaIndex (3,5,6), false, (576897/1000000)⟩, ⟨areaIndex (6,7,9), true, (98811/1000000)⟩, ⟨areaIndex (3,6,8), true, (89591/500000)⟩, ⟨areaIndex (3,6,7), true, (14577/100000)⟩, ⟨areaIndex (2,4,6), true, (46711/250000)⟩, ⟨areaIndex (2,1,7), true, (20817/125000)⟩, ⟨areaIndex (0,2,1), true, (281443/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [400, 418, 32, 450, 453, 85, 18], ⟨areaIndex (4,6,7), true, (140957/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [400, 30, 11, 451, 10, 440, 20], ⟨areaIndex (2,4,7), true, (59593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [399, 423, 435, 0, 438, 20, 2], ⟨areaIndex (1,6,7), true, (121501/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [398, 32, 436, 14, 10, 24, 451], ⟨areaIndex (0,1,7), true, (155219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [397, 427, 432, 84, 446, 9, 440], ⟨areaIndex (2,6,7), true, (102957/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, true⟩, [367, 7, 34, 87, 6, 397], ⟨areaIndex (3,5,7), false, (596227/1000000)⟩⟩, ⟨.polynomial 23, [469, 453, 1], ⟨areaIndex (0,2,7), true, (288957/1000000)⟩⟩, ⟨.polynomial 26, [464, 454, 11], ⟨areaIndex (0,3,7), true, (33177/100000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,7), true, (33177/100000)⟩, ⟨areaIndex (0,2,7), true, (288957/1000000)⟩, ⟨areaIndex (3,5,7), false, (596227/1000000)⟩, ⟨areaIndex (2,6,7), true, (102957/1000000)⟩, ⟨areaIndex (0,1,7), true, (155219/1000000)⟩, ⟨areaIndex (1,6,7), true, (121501/1000000)⟩, ⟨areaIndex (2,4,7), true, (59593/250000)⟩, ⟨areaIndex (4,6,7), true, (140957/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [465, 454, 11], ⟨areaIndex (0,3,8), true, (182591/500000)⟩⟩, ⟨.polynomial 28, [459, 5, 427], ⟨areaIndex (0,5,1), true, (341219/1000000)⟩⟩, ⟨.polynomial 29, [8, 16, 433], ⟨areaIndex (2,4,1), true, (124477/250000)⟩⟩, ⟨.polynomial 30, [434, 10, 8], ⟨areaIndex (4,1,6), true, (177729/500000)⟩⟩, ⟨.polynomial 32, [94, 41, 14], ⟨areaIndex (5,6,9), true, (328719/1000000)⟩⟩, ⟨.polynomial 39, [476, 1, 466, 449, 373], ⟨areaIndex (0,1,6), true, (23861/250000)⟩⟩, ⟨.polynomial 45, [456, 2, 450, 57, 374], ⟨areaIndex (3,1,6), true, (125529/1000000)⟩⟩, ⟨.polynomial 11, [23, 438, 465, 4, 8, 442, 416], ⟨areaIndex (2,5,7), true, (7673/50000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,5,7), true, (7673/50000)⟩, ⟨areaIndex (3,1,6), true, (125529/1000000)⟩, ⟨areaIndex (0,1,6), true, (23861/250000)⟩, ⟨areaIndex (5,6,9), true, (328719/1000000)⟩, ⟨areaIndex (4,1,6), true, (177729/500000)⟩, ⟨areaIndex (2,4,1), true, (124477/250000)⟩, ⟨areaIndex (0,5,1), true, (341219/1000000)⟩, ⟨areaIndex (0,3,8), true, (182591/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 35, [24, 429, 6, 449, 23, 45, 412], ⟨areaIndex (0,7,9), true, (60041/500000)⟩⟩, ⟨.polynomial 40, [480, 3, 453], ⟨areaIndex (0,2,1), true, (70361/250000)⟩⟩, ⟨.polynomial 37, [468, 1, 47], ⟨areaIndex (0,5,9), true, (212/625)⟩⟩, ⟨.polynomial 38, [9], ⟨areaIndex (0,3,1), true, (341219/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,1), true, (341219/1000000)⟩, ⟨areaIndex (0,5,9), true, (212/625)⟩, ⟨areaIndex (0,2,1), true, (70361/250000)⟩, ⟨areaIndex (0,7,9), true, (60041/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-70361/250000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-182591/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-420359/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-341219/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-2347/25000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-212/625),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93237/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-328719/1000000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-23861/250000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-125529/1000000),[])]
def factor16 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-288957/1000000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-5823/62500),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-63059/500000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-155219/1000000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-7673/50000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-10379/100000),[])]
def factor22 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-33177/100000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,7) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 9]), (1,[0, 8]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (131629729/100000000)
end CoordinateRelation40
def factor40 : Polynomial := [((-72007029/100000000),[2]), ((72007029/100000000),[1]), ((131629729/100000000),[2, 9]), ((-131629729/100000000),[1, 9])]
def factor41 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-98811/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,1), true, (70361/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((70361/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,8), true, (182591/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((182591/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,4), true, (420359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((420359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (341219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((341219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (2347/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((2347/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (212/625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((212/625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨areaIndex (2,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (93237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93237/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (328719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((328719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (23861/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((23861/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (125529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((125529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (288957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((288957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (5823/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((5823/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (63059/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((63059/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (155219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((155219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (7673/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((7673/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (10379/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((10379/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (33177/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((33177/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,3,7) [6] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (43/80) (3049/10000) (131629729/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (43/80) (288957/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (288957/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (596227/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((596227/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (98811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((98811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124253/500000),(5184/15625)), ((461219/1000000),(252709/500000)), ((368449/500000),(781097/1000000)), ((133699/200000),(798459/1000000)), ((20679/31250),(798459/1000000)), ((775453/1000000),(17121/20000)), ((45823/250000),(8899/31250)), ((58147/200000),(84337/250000)), ((302089/1000000),(28521/62500)), ((595851/1000000),(745653/1000000)), ((474333/500000),1), ((186807/500000),(251789/500000)), ((38101/250000),(66999/200000)), ((934787/1000000),1)]

def box0 : Box := [((31/251),(387521/1000000)), ((373769/1000000),(31657/55000)), ((453153/1000000),(220/251)), ((214383/500000),(220/251)), ((255251/500000),(220/251)), ((612479/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((167443/500000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(387521/1000000)⟩, ⟨0,1,true,(373769/1000000)⟩, ⟨0,5,true,(612479/1000000)⟩, ⟨1,11,true,(167443/500000)⟩, ⟨2,3,true,(212493/500000)⟩, ⟨3,2,true,(453153/1000000)⟩, ⟨4,3,true,(214383/500000)⟩, ⟨5,4,true,(255251/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(387521/1000000)), ((373769/1000000),(31657/55000)), ((33459/62500),(82829/100000)), ((267517/500000),(220/251)), ((255251/500000),(220/251)), ((612479/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((818981/1000000),1), ((167443/500000),(31657/55000)), ((31/251),(244749/500000)), ((79251/125000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(244749/500000)⟩, ⟨5,13,true,(79251/125000)⟩, ⟨6,2,true,(33459/62500)⟩, ⟨7,3,true,(483393/1000000)⟩, ⟨7,10,true,(35957/50000)⟩, ⟨8,2,false,(82829/100000)⟩, ⟨8,3,true,(267517/500000)⟩, ⟨8,10,true,(818981/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(387521/1000000)), ((373769/1000000),(31657/55000)), ((33459/62500),(82829/100000)), ((267517/500000),(220/251)), ((255251/500000),(220/251)), ((612479/1000000),(220/251)), ((126753/1000000),(98343/200000)), ((204611/1000000),(70431/125000)), ((31/251),(220/251)), ((31/251),(220/251)), ((818981/1000000),1), ((167443/500000),(31657/55000)), ((31/251),(231607/500000)), ((193297/250000),1)]
def cutGroup2 : List Cut := [⟨9,13,true,(667569/1000000)⟩, ⟨10,13,true,(193297/250000)⟩, ⟨11,7,true,(204611/1000000)⟩, ⟨12,6,false,(168597/200000)⟩, ⟨13,7,false,(70431/125000)⟩, ⟨13,12,false,(231607/500000)⟩, ⟨14,6,true,(126753/1000000)⟩, ⟨15,6,false,(98343/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(387521/1000000)), ((373769/1000000),(31657/55000)), ((33459/62500),(82829/100000)), ((267517/500000),(220/251)), ((255251/500000),(220/251)), ((612479/1000000),(220/251)), ((126753/1000000),(98343/200000)), ((204611/1000000),(534957/1000000)), ((206137/1000000),(682717/1000000)), ((62967/250000),(156699/200000)), ((818981/1000000),1), ((167443/500000),(31657/55000)), ((31/251),(231607/500000)), ((193297/250000),1)]
def cutGroup3 : List Cut := [⟨16,9,true,(62967/250000)⟩, ⟨17,8,false,(84333/100000)⟩, ⟨18,9,false,(108647/125000)⟩, ⟨19,8,true,(206137/1000000)⟩, ⟨20,8,false,(170917/250000)⟩, ⟨21,8,false,(682717/1000000)⟩, ⟨22,9,false,(156699/200000)⟩, ⟨23,7,false,(534957/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((204611/1000000),(387521/1000000)), ((373769/1000000),(31657/55000)), ((33459/62500),(82829/100000)), ((267517/500000),(220/251)), ((255251/500000),(82829/100000)), ((612479/1000000),(220/251)), ((126753/1000000),(41889/125000)), ((204611/1000000),(193497/500000)), ((743/3125),(110777/200000)), ((435747/1000000),(156699/200000)), ((818981/1000000),1), ((167443/500000),(31657/55000)), ((31/251),(231607/500000)), ((193297/250000),1)]
def cutGroup4 : List Cut := [⟨24,7,false,(193497/500000)⟩, ⟨25,6,false,(41889/125000)⟩, ⟨26,9,true,(211127/500000)⟩, ⟨27,8,false,(110777/200000)⟩, ⟨27,9,true,(435747/1000000)⟩, ⟨28,8,true,(743/3125)⟩, ⟨29,4,false,(82829/100000)⟩, ⟨30,0,true,(204611/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((204611/1000000),(387521/1000000)), ((373769/1000000),(275441/500000)), ((122751/200000),(82829/100000)), ((115133/200000),(82829/100000)), ((115133/200000),(82829/100000)), ((612479/1000000),(173609/200000)), ((126753/1000000),(41889/125000)), ((204611/1000000),(193497/500000)), ((743/3125),(110777/200000)), ((435747/1000000),(156699/200000)), ((818981/1000000),1), ((167443/500000),(31657/55000)), ((140179/1000000),(231607/500000)), ((193297/250000),1)]
def cutGroup5 : List Cut := [⟨30,2,true,(122751/200000)⟩, ⟨31,3,true,(115133/200000)⟩, ⟨32,3,false,(173609/200000)⟩, ⟨33,5,false,(173609/200000)⟩, ⟨34,12,true,(140179/1000000)⟩, ⟨35,3,false,(82829/100000)⟩, ⟨35,4,true,(115133/200000)⟩, ⟨36,1,false,(275441/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((204611/1000000),(89287/250000)), ((424223/1000000),(275441/500000)), ((122751/200000),(82829/100000)), ((594029/1000000),(82829/100000)), ((587759/1000000),(82829/100000)), ((178877/250000),(173609/200000)), ((126753/1000000),(41889/125000)), ((204611/1000000),(193497/500000)), ((743/3125),(110777/200000)), ((273521/500000),(156699/200000)), ((818981/1000000),1), ((167443/500000),(31657/55000)), ((140179/1000000),(231607/500000)), ((193297/250000),1)]
def cutGroup6 : List Cut := [⟨36,3,true,(594029/1000000)⟩, ⟨37,5,true,(158603/250000)⟩, ⟨38,9,true,(114453/250000)⟩, ⟨39,4,true,(587759/1000000)⟩, ⟨40,9,true,(273521/500000)⟩, ⟨0,0,false,(89287/250000)⟩, ⟨0,1,true,(424223/1000000)⟩, ⟨0,5,true,(178877/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((204611/1000000),(89287/250000)), ((424223/1000000),(275441/500000)), ((122751/200000),(798459/1000000)), ((303813/500000),(82829/100000)), ((587759/1000000),(82829/100000)), ((178877/250000),(54053/62500)), ((126753/1000000),(41889/125000)), ((124481/500000),(193497/500000)), ((743/3125),(110777/200000)), ((273521/500000),(156699/200000)), ((897101/1000000),1), ((366847/1000000),(31657/55000)), ((140179/1000000),(401833/1000000)), ((437967/500000),1)]
def cutGroup7 : List Cut := [⟨1,11,true,(366847/1000000)⟩, ⟨5,12,false,(401833/1000000)⟩, ⟨8,2,false,(798459/1000000)⟩, ⟨8,3,true,(303813/500000)⟩, ⟨8,10,true,(897101/1000000)⟩, ⟨10,5,false,(54053/62500)⟩, ⟨10,13,true,(437967/500000)⟩, ⟨41,7,true,(124481/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((219683/1000000),(89287/250000)), ((424223/1000000),(275441/500000)), ((83067/125000),(798459/1000000)), ((303813/500000),(82829/100000)), ((587759/1000000),(82829/100000)), ((178877/250000),(54053/62500)), ((1807/12500),(41889/125000)), ((124481/500000),(84337/250000)), ((273007/1000000),(21917/40000)), ((273521/500000),(190467/250000)), ((897101/1000000),1), ((366847/1000000),(31657/55000)), ((140179/1000000),(97651/250000)), ((437967/500000),1)]
def cutGroup8 : List Cut := [⟨11,2,true,(83067/125000)⟩, ⟨13,12,false,(97651/250000)⟩, ⟨14,6,true,(1807/12500)⟩, ⟨21,8,false,(21917/40000)⟩, ⟨42,8,true,(273007/1000000)⟩, ⟨22,9,false,(190467/250000)⟩, ⟨24,0,true,(219683/1000000)⟩, ⟨24,7,false,(84337/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124253/500000),(89287/250000)), ((424223/1000000),(538063/1000000)), ((83067/125000),(798459/1000000)), ((303813/500000),(82829/100000)), ((587759/1000000),(798459/1000000)), ((178877/250000),(54053/62500)), ((1807/12500),(8899/31250)), ((124481/500000),(84337/250000)), ((14167/50000),(28521/62500)), ((589157/1000000),(190467/250000)), ((897101/1000000),1), ((366847/1000000),(31657/55000)), ((140179/1000000),(68861/200000)), ((437967/500000),1)]
def cutGroup9 : List Cut := [⟨25,6,false,(8899/31250)⟩, ⟨27,8,false,(28521/62500)⟩, ⟨27,9,true,(589157/1000000)⟩, ⟨28,8,true,(14167/50000)⟩, ⟨28,12,false,(68861/200000)⟩, ⟨29,4,false,(798459/1000000)⟩, ⟨30,0,true,(124253/500000)⟩, ⟨30,1,false,(538063/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124253/500000),(89287/250000)), ((424223/1000000),(534103/1000000)), ((684619/1000000),(798459/1000000)), ((20679/31250),(798459/1000000)), ((20679/31250),(798459/1000000)), ((178877/250000),(858723/1000000)), ((1807/12500),(8899/31250)), ((124481/500000),(84337/250000)), ((14167/50000),(28521/62500)), ((589157/1000000),(190467/250000)), ((897101/1000000),1), ((366847/1000000),(533409/1000000)), ((38101/250000),(68861/200000)), ((437967/500000),1)]
def cutGroup10 : List Cut := [⟨30,2,true,(684619/1000000)⟩, ⟨31,3,true,(20679/31250)⟩, ⟨31,11,false,(533409/1000000)⟩, ⟨33,5,false,(858723/1000000)⟩, ⟨34,12,true,(38101/250000)⟩, ⟨35,3,false,(798459/1000000)⟩, ⟨35,4,true,(20679/31250)⟩, ⟨36,1,false,(534103/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((124253/500000),(5184/15625)), ((461219/1000000),(534103/1000000)), ((684619/1000000),(781097/1000000)), ((133699/200000),(798459/1000000)), ((20679/31250),(798459/1000000)), ((775453/1000000),(858723/1000000)), ((1807/12500),(8899/31250)), ((124481/500000),(84337/250000)), ((14167/50000),(28521/62500)), ((589157/1000000),(190467/250000)), ((474333/500000),1), ((186807/500000),(251789/500000)), ((38101/250000),(68861/200000)), ((437967/500000),1)]
def cutGroup11 : List Cut := [⟨0,0,false,(5184/15625)⟩, ⟨0,1,true,(461219/1000000)⟩, ⟨0,5,true,(775453/1000000)⟩, ⟨1,11,true,(186807/500000)⟩, ⟨8,2,false,(781097/1000000)⟩, ⟨8,3,true,(133699/200000)⟩, ⟨8,10,true,(474333/500000)⟩, ⟨8,11,false,(251789/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((124253/500000),(5184/15625)), ((461219/1000000),(252709/500000)), ((368449/500000),(781097/1000000)), ((133699/200000),(798459/1000000)), ((20679/31250),(798459/1000000)), ((775453/1000000),(17121/20000)), ((45823/250000),(8899/31250)), ((58147/200000),(84337/250000)), ((14167/50000),(28521/62500)), ((589157/1000000),(190467/250000)), ((474333/500000),1), ((186807/500000),(251789/500000)), ((38101/250000),(66999/200000)), ((934787/1000000),1)]
def cutGroup12 : List Cut := [⟨10,5,false,(17121/20000)⟩, ⟨10,13,true,(934787/1000000)⟩, ⟨41,6,true,(45823/250000)⟩, ⟨41,7,true,(290133/1000000)⟩, ⟨11,1,false,(252709/500000)⟩, ⟨11,2,true,(368449/500000)⟩, ⟨11,7,true,(58147/200000)⟩, ⟨13,12,false,(66999/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨16,9,true,(595851/1000000)⟩, ⟨42,8,true,(302089/1000000)⟩, ⟨22,9,false,(745653/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor24.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor24 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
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
  exact coordinate_false p hs hstate51

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmpp
