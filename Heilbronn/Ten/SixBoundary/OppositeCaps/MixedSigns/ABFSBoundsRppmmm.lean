module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route BoundsRppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.BoundsRppmmm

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,2) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf8 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,8,5) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,1) true) :: tb9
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
  have hf19 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht19
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb19 = some (Bracket.fact (0,7,8) false))
  let tb20 := (Bracket.fact (0,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (5,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 37, 25], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 0, [5, 40, 26], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [48, 42, 47, 45, 7], ⟨areaIndex (2,3,5), true, (6239/50000)⟩⟩, ⟨.polynomial 2, [46, 40, 45, 42, 7], ⟨areaIndex (2,4,7), true, (26061/200000)⟩⟩, ⟨.polynomial 3, [46, 40, 0, 42, 2], ⟨areaIndex (2,4,6), true, (117337/1000000)⟩⟩, ⟨.polynomial 4, [45, 41, 44, 43, 3], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 5, [51, 38, 50, 39, 14], ⟨areaIndex (3,1,8), true, (99119/1000000)⟩⟩, ⟨.polynomial 6, [49, 35, 48, 37, 13], ⟨areaIndex (4,1,8), true, (22037/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,8), true, (22037/200000)⟩, ⟨areaIndex (3,1,8), true, (99119/1000000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩, ⟨areaIndex (2,4,6), true, (117337/1000000)⟩, ⟨areaIndex (2,4,7), true, (26061/200000)⟩, ⟨areaIndex (2,3,5), true, (6239/50000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [48, 34, 45, 38, 13], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 8, [67, 0, 60, 46, 8], ⟨areaIndex (0,1,7), true, (122953/1000000)⟩⟩, ⟨.polynomial 9, [53, 60, 40, 69, 50, 63, 15], ⟨areaIndex (0,5,6), true, (25947/250000)⟩⟩, ⟨.polynomial 10, [54, 1, 41, 69, 53, 62, 15], ⟨areaIndex (0,4,7), true, (8843/62500)⟩⟩, ⟨.polynomial 11, [65, 5, 59, 45, 64, 43, 24], ⟨areaIndex (4,6,8), true, (56543/500000)⟩⟩, ⟨.polynomial 12, [74, 39, 64, 55, 71, 43, 24], ⟨areaIndex (2,5,7), true, (33187/200000)⟩⟩, ⟨.polynomial 13, [71, 40, 65, 47, 69, 44, 25], ⟨areaIndex (3,5,7), true, (150599/1000000)⟩⟩, ⟨.polynomial 14, [58, 36, 45, 51, 57, 38, 19], ⟨areaIndex (4,6,7), true, (3387/31250)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,6,7), true, (3387/31250)⟩, ⟨areaIndex (3,5,7), true, (150599/1000000)⟩, ⟨areaIndex (2,5,7), true, (33187/200000)⟩, ⟨areaIndex (4,6,8), true, (56543/500000)⟩, ⟨areaIndex (0,4,7), true, (8843/62500)⟩, ⟨areaIndex (0,5,6), true, (25947/250000)⟩, ⟨areaIndex (0,1,7), true, (122953/1000000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [75, 69, 11], ⟨areaIndex (0,2,4), true, (303337/1000000)⟩⟩, ⟨.polynomial 16, [70, 64, 4], ⟨areaIndex (0,4,8), true, (149543/500000)⟩⟩, ⟨.polynomial 17, [69, 8, 9], ⟨areaIndex (0,5,1), true, (328903/1000000)⟩⟩, ⟨.polynomial 18, [45, 3, 40], ⟨areaIndex (4,1,6), true, (18399/62500)⟩⟩, ⟨.polynomial 19, [11, 43, 41], ⟨areaIndex (5,1,6), true, (5979/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [38, 16, 74, 80, 72, 7, 50], ⟨areaIndex (5,6,7), true, (10283/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [36, 58, 70, 81, 79, 19, 7], ⟨areaIndex (3,5,6), true, (84721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [36, 0, 12, 79, 5, 55, 51], ⟨areaIndex (4,6,8), true, (3321/25000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,6,8), true, (3321/25000)⟩, ⟨areaIndex (3,5,6), true, (84721/500000)⟩, ⟨areaIndex (5,6,7), true, (10283/100000)⟩, ⟨areaIndex (5,1,6), true, (5979/20000)⟩, ⟨areaIndex (4,1,6), true, (18399/62500)⟩, ⟨areaIndex (0,5,1), true, (328903/1000000)⟩, ⟨areaIndex (0,4,8), true, (149543/500000)⟩, ⟨areaIndex (0,2,4), true, (303337/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [36, 55, 74, 80, 78, 58, 54], ⟨areaIndex (4,5,6), true, (64371/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [35, 16, 15, 76, 41, 40], ⟨areaIndex (0,2,7), false, (267879/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [36, 17, 16, 77, 9, 69, 68], ⟨areaIndex (2,4,7), true, (130119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 18, 17, 78, 80, 2, 7], ⟨areaIndex (4,6,7), true, (25607/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [38, 19, 18, 79, 10, 56, 20], ⟨areaIndex (4,7,8), true, (13069/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 49, 76, 79, 91, 74, 73], ⟨areaIndex (2,3,6), true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [35, 56, 67, 3, 73, 34], ⟨areaIndex (2,5,7), false, (10799/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [36, 57, 68, 4, 36], ⟨areaIndex (2,1,7), false, (523257/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,7), false, (523257/1000000)⟩, ⟨areaIndex (2,5,7), false, (10799/25000)⟩, ⟨areaIndex (2,3,6), true, (28993/250000)⟩, ⟨areaIndex (4,7,8), true, (13069/100000)⟩, ⟨areaIndex (4,6,7), true, (25607/200000)⟩, ⟨areaIndex (2,4,7), true, (130119/500000)⟩, ⟨areaIndex (0,2,7), false, (267879/500000)⟩, ⟨areaIndex (4,5,6), true, (64371/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [37, 58, 69, 5, 37], ⟨areaIndex (4,1,7), false, (337257/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, true⟩, [37, 12, 71, 27, 36, 33], ⟨areaIndex (5,6,9), false, (6269/10000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 55, 70, 72, 76, 7], ⟨areaIndex (2,4,6), true, (169599/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 56, 71, 73, 75, 21], ⟨areaIndex (2,5,6), true, (76419/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [4, 57, 72, 74, 41, 3], ⟨areaIndex (4,1,6), false, (78109/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 58, 9, 63, 64, 61, 59], ⟨areaIndex (5,7,9), true, (60341/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 56, 0, 16, 19, 88, 87], ⟨areaIndex (0,1,7), true, (25599/200000)⟩⟩, ⟨.polynomial 20, [21, 48], ⟨areaIndex (4,1,8), true, (34541/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,8), true, (34541/250000)⟩, ⟨areaIndex (0,1,7), true, (25599/200000)⟩, ⟨areaIndex (5,7,9), true, (60341/500000)⟩, ⟨areaIndex (4,1,6), false, (78109/125000)⟩, ⟨areaIndex (2,5,6), true, (76419/500000)⟩, ⟨areaIndex (2,4,6), true, (169599/1000000)⟩, ⟨areaIndex (5,6,9), false, (6269/10000)⟩, ⟨areaIndex (4,1,7), false, (337257/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 21, [99, 93, 5], ⟨areaIndex (0,2,4), true, (355599/1000000)⟩⟩, ⟨.polynomial 22, [100, 30, 5], ⟨areaIndex (0,2,5), true, (174813/500000)⟩⟩, ⟨.polynomial 23, [30, 3, 68], ⟨areaIndex (0,4,1), true, (362483/1000000)⟩⟩, ⟨.polynomial 24, [96, 90, 19], ⟨areaIndex (0,4,8), true, (7971/25000)⟩⟩, ⟨.polynomial 25, [14, 82, 75], ⟨areaIndex (2,3,1), true, (75493/250000)⟩⟩, ⟨.polynomial 26, [23, 7, 63], ⟨areaIndex (5,6,9), true, (9891/31250)⟩⟩, ⟨.polynomial 8, [104, 37, 97, 83, 15], ⟨areaIndex (0,1,7), true, (133021/1000000)⟩⟩, ⟨.polynomial 27, [85, 35, 83, 4, 84, 100, 64], ⟨areaIndex (1,6,7), true, (10553/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,7), true, (10553/100000)⟩, ⟨areaIndex (0,1,7), true, (133021/1000000)⟩, ⟨areaIndex (5,6,9), true, (9891/31250)⟩, ⟨areaIndex (2,3,1), true, (75493/250000)⟩, ⟨areaIndex (0,4,8), true, (7971/25000)⟩, ⟨areaIndex (0,4,1), true, (362483/1000000)⟩, ⟨areaIndex (0,2,5), true, (174813/500000)⟩, ⟨areaIndex (0,2,4), true, (355599/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 10, [91, 1, 78, 106, 90, 99, 52], ⟨areaIndex (0,4,7), true, (28683/200000)⟩⟩, ⟨.polynomial 28, [103, 87, 24, 109, 102, 89, 54], ⟨areaIndex (0,5,6), true, (13043/125000)⟩⟩, ⟨.polynomial 12, [8, 76, 101, 92, 108, 80, 61], ⟨areaIndex (2,5,7), true, (174657/1000000)⟩⟩, ⟨.polynomial 29, [2, 4, 77], ⟨areaIndex (0,4,1), true, (92359/250000)⟩⟩, ⟨.polynomial 30, [90, 88, 4], ⟨areaIndex (2,1,7), true, (29153/100000)⟩⟩, ⟨.polynomial 18, [79, 25, 5], ⟨areaIndex (4,1,6), true, (65313/200000)⟩⟩, ⟨.polynomial 19, [45, 32, 6], ⟨areaIndex (5,1,6), true, (32131/100000)⟩⟩, ⟨.polynomial 31, [11, 72], ⟨areaIndex (2,4,8), true, (51893/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,8), true, (51893/500000)⟩, ⟨areaIndex (5,1,6), true, (32131/100000)⟩, ⟨areaIndex (4,1,6), true, (65313/200000)⟩, ⟨areaIndex (2,1,7), true, (29153/100000)⟩, ⟨areaIndex (0,4,1), true, (92359/250000)⟩, ⟨areaIndex (2,5,7), true, (174657/1000000)⟩, ⟨areaIndex (0,5,6), true, (13043/125000)⟩, ⟨areaIndex (0,4,7), true, (28683/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [73, 21, 109, 115, 107, 5, 85], ⟨areaIndex (5,6,7), true, (20801/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [31, 93, 105, 116, 13, 1, 28], ⟨areaIndex (4,6,8), true, (72893/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 49, 11, 109, 17, 101, 100], ⟨areaIndex (2,4,7), true, (134591/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 50, 12, 110, 112, 34, 5], ⟨areaIndex (4,6,7), true, (26623/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [70, 51, 13, 111, 16, 88, 20], ⟨areaIndex (4,7,8), true, (69007/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 81, 108, 111, 123, 16, 105], ⟨areaIndex (2,3,6), true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [67, 88, 9, 3, 105, 66], ⟨areaIndex (2,5,7), false, (6526/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [68, 89, 10, 4, 68], ⟨areaIndex (2,1,7), false, (514313/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,1,7), false, (514313/1000000)⟩, ⟨areaIndex (2,5,7), false, (6526/15625)⟩, ⟨areaIndex (2,3,6), true, (118809/1000000)⟩, ⟨areaIndex (4,7,8), true, (69007/500000)⟩, ⟨areaIndex (4,6,7), true, (26623/200000)⟩, ⟨areaIndex (2,4,7), true, (134591/500000)⟩, ⟨areaIndex (4,6,8), true, (72893/500000)⟩, ⟨areaIndex (5,6,7), true, (20801/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [69, 90, 11, 5, 104, 94], ⟨areaIndex (5,1,7), true, (22943/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [69, 10, 103, 29, 70, 95], ⟨areaIndex (4,1,6), false, (303043/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 18, 102, 104, 108, 7], ⟨areaIndex (2,4,6), true, (87083/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 19, 103, 105, 107, 16], ⟨areaIndex (2,5,6), true, (157073/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 20, 8, 94, 95, 92, 22], ⟨areaIndex (5,7,9), true, (1989/15625)⟩⟩, ⟨.polynomial 20, [25, 78], ⟨areaIndex (4,1,8), true, (147289/1000000)⟩⟩, ⟨.polynomial 21, [129, 123, 3], ⟨areaIndex (0,2,4), true, (180083/500000)⟩⟩, ⟨.polynomial 22, [130, 21, 3], ⟨areaIndex (0,2,5), true, (354417/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,5), true, (354417/1000000)⟩, ⟨areaIndex (0,2,4), true, (180083/500000)⟩, ⟨areaIndex (4,1,8), true, (147289/1000000)⟩, ⟨areaIndex (5,7,9), true, (1989/15625)⟩, ⟨areaIndex (2,5,6), true, (157073/1000000)⟩, ⟨areaIndex (2,4,6), true, (87083/500000)⟩, ⟨areaIndex (4,1,6), false, (303043/500000)⟩, ⟨areaIndex (5,1,7), true, (22943/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [125, 119, 14], ⟨areaIndex (0,4,8), true, (165893/500000)⟩⟩, ⟨.polynomial 25, [11, 111, 104], ⟨areaIndex (2,3,1), true, (304809/1000000)⟩⟩, ⟨.polynomial 26, [17, 5, 92], ⟨areaIndex (5,6,9), true, (324301/1000000)⟩⟩, ⟨.polynomial 8, [133, 10, 126, 22, 12], ⟨areaIndex (0,1,7), true, (141543/1000000)⟩⟩, ⟨.polynomial 27, [114, 27, 112, 24, 23, 129, 93], ⟨areaIndex (1,6,7), true, (1694/15625)⟩⟩, ⟨.polynomial 10, [120, 1, 107, 135, 119, 128, 81], ⟨areaIndex (0,4,7), true, (72523/500000)⟩⟩, ⟨.polynomial 12, [6, 104, 129, 120, 136, 108, 89], ⟨areaIndex (2,5,7), true, (175249/1000000)⟩⟩, ⟨.polynomial 29, [1, 3, 105], ⟨areaIndex (0,4,1), true, (379589/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,1), true, (379589/1000000)⟩, ⟨areaIndex (2,5,7), true, (175249/1000000)⟩, ⟨areaIndex (0,4,7), true, (72523/500000)⟩, ⟨areaIndex (1,6,7), true, (1694/15625)⟩, ⟨areaIndex (0,1,7), true, (141543/1000000)⟩, ⟨areaIndex (5,6,9), true, (324301/1000000)⟩, ⟨areaIndex (2,3,1), true, (304809/1000000)⟩, ⟨areaIndex (0,4,8), true, (165893/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [118, 116, 3], ⟨areaIndex (2,1,7), true, (18401/62500)⟩⟩, ⟨.polynomial 18, [107, 21, 4], ⟨areaIndex (4,1,6), true, (334531/1000000)⟩⟩, ⟨.polynomial 19, [17, 25, 5], ⟨areaIndex (5,1,6), true, (10223/31250)⟩⟩, ⟨.polynomial 31, [10, 100], ⟨areaIndex (2,4,8), true, (27/250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [101, 17, 137, 143, 135, 5, 113], ⟨areaIndex (5,6,7), true, (20817/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [59, 121, 133, 144, 12, 1, 24], ⟨areaIndex (4,6,8), true, (19007/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [96, 21, 10, 137, 102, 101], ⟨areaIndex (0,2,7), false, (66739/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [97, 22, 11, 138, 16, 130, 129], ⟨areaIndex (2,4,7), true, (270497/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,7), true, (270497/1000000)⟩, ⟨areaIndex (0,2,7), false, (66739/125000)⟩, ⟨areaIndex (4,6,8), true, (19007/125000)⟩, ⟨areaIndex (5,6,7), true, (20817/200000)⟩, ⟨areaIndex (2,4,8), true, (27/250)⟩, ⟨areaIndex (5,1,6), true, (10223/31250)⟩, ⟨areaIndex (4,1,6), true, (334531/1000000)⟩, ⟨areaIndex (2,1,7), true, (18401/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [98, 23, 12, 139, 141, 63, 6], ⟨areaIndex (4,6,7), true, (134699/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [99, 24, 13, 140, 16, 117, 19], ⟨areaIndex (4,7,8), true, (71077/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [99, 110, 137, 140, 152, 16, 134], ⟨areaIndex (2,3,6), true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [96, 117, 10, 3, 134, 95], ⟨areaIndex (2,5,7), false, (414371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [97, 118, 11, 4, 97], ⟨areaIndex (2,1,7), false, (256499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [98, 119, 12, 5, 133, 123], ⟨areaIndex (5,1,7), true, (57561/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [98, 11, 132, 26, 99, 124], ⟨areaIndex (4,1,6), false, (9401/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 18, 131, 133, 137, 7], ⟨areaIndex (2,4,6), true, (174851/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,6), true, (174851/1000000)⟩, ⟨areaIndex (4,1,6), false, (9401/15625)⟩, ⟨areaIndex (5,1,7), true, (57561/500000)⟩, ⟨areaIndex (2,1,7), false, (256499/500000)⟩, ⟨areaIndex (2,5,7), false, (414371/1000000)⟩, ⟨areaIndex (2,3,6), true, (2979/25000)⟩, ⟨areaIndex (4,7,8), true, (71077/500000)⟩, ⟨areaIndex (4,6,7), true, (134699/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 19, 132, 134, 136, 17], ⟨areaIndex (2,5,6), true, (157583/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 20, 8, 123, 124, 121, 22], ⟨areaIndex (5,7,9), true, (8047/62500)⟩⟩, ⟨.polynomial 20, [25, 107], ⟨areaIndex (4,1,8), true, (15327/100000)⟩⟩, ⟨.polynomial 21, [158, 152, 3], ⟨areaIndex (0,2,4), true, (360851/1000000)⟩⟩, ⟨.polynomial 22, [159, 50, 3], ⟨areaIndex (0,2,5), true, (354927/1000000)⟩⟩, ⟨.polynomial 24, [154, 148, 15], ⟨areaIndex (0,4,8), true, (42257/125000)⟩⟩, ⟨.polynomial 25, [11, 140, 133], ⟨areaIndex (2,3,1), true, (7629/25000)⟩⟩, ⟨.polynomial 26, [18, 5, 121], ⟨areaIndex (5,6,9), true, (325837/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,6,9), true, (325837/1000000)⟩, ⟨areaIndex (2,3,1), true, (7629/25000)⟩, ⟨areaIndex (0,4,8), true, (42257/125000)⟩, ⟨areaIndex (0,2,5), true, (354927/1000000)⟩, ⟨areaIndex (0,2,4), true, (360851/1000000)⟩, ⟨areaIndex (4,1,8), true, (15327/100000)⟩, ⟨areaIndex (5,7,9), true, (8047/62500)⟩, ⟨areaIndex (2,5,6), true, (157583/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [162, 10, 155, 23, 12], ⟨areaIndex (0,1,7), true, (14359/100000)⟩⟩, ⟨.polynomial 27, [143, 27, 141, 25, 24, 158, 122], ⟨areaIndex (1,6,7), true, (110393/1000000)⟩⟩, ⟨.polynomial 10, [149, 1, 136, 164, 148, 157, 110], ⟨areaIndex (0,4,7), true, (72719/500000)⟩⟩, ⟨.polynomial 12, [6, 133, 158, 149, 165, 137, 118], ⟨areaIndex (2,5,7), true, (10957/62500)⟩⟩, ⟨.polynomial 29, [1, 3, 134], ⟨areaIndex (0,4,1), true, (95507/250000)⟩⟩, ⟨.polynomial 30, [147, 145, 3], ⟨areaIndex (2,1,7), true, (296393/1000000)⟩⟩, ⟨.polynomial 18, [136, 21, 4], ⟨areaIndex (4,1,6), true, (84523/250000)⟩⟩, ⟨.polynomial 19, [17, 26, 5], ⟨areaIndex (5,1,6), true, (206/625)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,1,6), true, (206/625)⟩, ⟨areaIndex (4,1,6), true, (84523/250000)⟩, ⟨areaIndex (2,1,7), true, (296393/1000000)⟩, ⟨areaIndex (0,4,1), true, (95507/250000)⟩, ⟨areaIndex (2,5,7), true, (10957/62500)⟩, ⟨areaIndex (0,4,7), true, (72719/500000)⟩, ⟨areaIndex (1,6,7), true, (110393/1000000)⟩, ⟨areaIndex (0,1,7), true, (14359/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [10, 129], ⟨areaIndex (2,4,8), true, (110041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [130, 17, 166, 172, 164, 5, 142], ⟨areaIndex (5,6,7), true, (52047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [27, 150, 162, 173, 12, 1, 24], ⟨areaIndex (4,6,8), true, (155351/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [125, 21, 10, 166, 131, 130], ⟨areaIndex (0,2,7), false, (533487/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [126, 22, 11, 167, 16, 159, 158], ⟨areaIndex (2,4,7), true, (13537/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [127, 23, 12, 168, 170, 92, 6], ⟨areaIndex (4,6,7), true, (8457/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [128, 24, 13, 169, 16, 146, 19], ⟨areaIndex (4,7,8), true, (144237/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [128, 139, 166, 169, 181, 16, 163], ⟨areaIndex (2,3,6), true, (119203/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,6), true, (119203/1000000)⟩, ⟨areaIndex (4,7,8), true, (144237/1000000)⟩, ⟨areaIndex (4,6,7), true, (8457/62500)⟩, ⟨areaIndex (2,4,7), true, (13537/50000)⟩, ⟨areaIndex (0,2,7), false, (533487/1000000)⟩, ⟨areaIndex (4,6,8), true, (155351/1000000)⟩, ⟨areaIndex (5,6,7), true, (52047/500000)⟩, ⟨areaIndex (2,4,8), true, (110041/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [125, 146, 10, 3, 163, 124], ⟨areaIndex (2,5,7), false, (103029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [126, 147, 11, 4, 126], ⟨areaIndex (2,1,7), false, (102551/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [127, 148, 12, 5, 162, 152], ⟨areaIndex (5,1,7), true, (115401/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [127, 11, 161, 26, 128, 153], ⟨areaIndex (4,1,6), false, (601131/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 18, 160, 162, 166, 7], ⟨areaIndex (2,4,6), true, (174977/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 19, 161, 163, 165, 17], ⟨areaIndex (2,5,6), true, (157669/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 20, 8, 152, 153, 150, 22], ⟨areaIndex (5,7,9), true, (129021/1000000)⟩⟩, ⟨.polynomial 20, [25, 136], ⟨areaIndex (4,1,8), true, (78083/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,1,8), true, (78083/500000)⟩, ⟨areaIndex (5,7,9), true, (129021/1000000)⟩, ⟨areaIndex (2,5,6), true, (157669/1000000)⟩, ⟨areaIndex (2,4,6), true, (174977/1000000)⟩, ⟨areaIndex (4,1,6), false, (601131/1000000)⟩, ⟨areaIndex (5,1,7), true, (115401/1000000)⟩, ⟨areaIndex (2,1,7), false, (102551/200000)⟩, ⟨areaIndex (2,5,7), false, (103029/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [187, 181, 3], ⟨areaIndex (0,2,4), true, (360977/1000000)⟩⟩, ⟨.polynomial 22, [188, 79, 3], ⟨areaIndex (0,2,5), true, (355013/1000000)⟩⟩, ⟨.polynomial 24, [183, 177, 15], ⟨areaIndex (0,4,8), true, (341351/1000000)⟩⟩, ⟨.polynomial 25, [11, 169, 162], ⟨areaIndex (2,3,1), true, (305203/1000000)⟩⟩, ⟨.polynomial 26, [18, 5, 150], ⟨areaIndex (5,6,9), true, (65223/200000)⟩⟩, ⟨.polynomial 8, [191, 10, 184, 23, 12], ⟨areaIndex (0,1,7), true, (145011/1000000)⟩⟩, ⟨.polynomial 27, [172, 27, 170, 25, 24, 187, 151], ⟨areaIndex (1,6,7), true, (111041/1000000)⟩⟩, ⟨.polynomial 10, [178, 1, 165, 193, 177, 186, 139], ⟨areaIndex (0,4,7), true, (14571/100000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,7), true, (14571/100000)⟩, ⟨areaIndex (1,6,7), true, (111041/1000000)⟩, ⟨areaIndex (0,1,7), true, (145011/1000000)⟩, ⟨areaIndex (5,6,9), true, (65223/200000)⟩, ⟨areaIndex (2,3,1), true, (305203/1000000)⟩, ⟨areaIndex (0,4,8), true, (341351/1000000)⟩, ⟨areaIndex (0,2,5), true, (355013/1000000)⟩, ⟨areaIndex (0,2,4), true, (360977/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 12, [6, 162, 187, 178, 194, 166, 147], ⟨areaIndex (2,5,7), true, (175323/1000000)⟩⟩, ⟨.polynomial 29, [1, 3, 163], ⟨areaIndex (0,4,1), true, (383721/1000000)⟩⟩, ⟨.polynomial 30, [176, 174, 3], ⟨areaIndex (2,1,7), true, (297041/1000000)⟩⟩, ⟨.polynomial 18, [165, 21, 4], ⟨areaIndex (4,1,6), true, (339353/1000000)⟩⟩, ⟨.polynomial 19, [17, 26, 5], ⟨areaIndex (5,1,6), true, (41317/125000)⟩⟩, ⟨.polynomial 31, [10, 158], ⟨areaIndex (2,4,8), true, (55557/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [159, 17, 195, 201, 193, 5, 171], ⟨areaIndex (5,6,7), true, (20819/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [27, 179, 191, 202, 12, 1, 24], ⟨areaIndex (4,6,8), true, (4907/31250)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,8), true, (4907/31250)⟩, ⟨areaIndex (5,6,7), true, (20819/200000)⟩, ⟨areaIndex (2,4,8), true, (55557/500000)⟩, ⟨areaIndex (5,1,6), true, (41317/125000)⟩, ⟨areaIndex (4,1,6), true, (339353/1000000)⟩, ⟨areaIndex (2,1,7), true, (297041/1000000)⟩, ⟨areaIndex (0,4,1), true, (383721/1000000)⟩, ⟨areaIndex (2,5,7), true, (175323/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [154, 21, 10, 195, 160, 159], ⟨areaIndex (0,2,7), false, (106639/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [155, 22, 11, 196, 16, 188, 187], ⟨areaIndex (2,4,7), true, (135423/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [156, 23, 12, 197, 199, 121, 6], ⟨areaIndex (4,6,7), true, (135567/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [157, 24, 13, 198, 16, 175, 19], ⟨areaIndex (4,7,8), true, (5813/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [157, 168, 195, 198, 210, 16, 192], ⟨areaIndex (2,3,6), true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [154, 175, 10, 3, 192, 153], ⟨areaIndex (2,5,7), false, (411377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [155, 176, 11, 4, 155], ⟨areaIndex (2,1,7), false, (512649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [156, 177, 12, 5, 191, 181], ⟨areaIndex (5,1,7), true, (28873/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,1,7), true, (28873/250000)⟩, ⟨areaIndex (2,1,7), false, (512649/1000000)⟩, ⟨areaIndex (2,5,7), false, (411377/1000000)⟩, ⟨areaIndex (2,3,6), true, (14901/125000)⟩, ⟨areaIndex (4,7,8), true, (5813/40000)⟩, ⟨areaIndex (4,6,7), true, (135567/1000000)⟩, ⟨areaIndex (2,4,7), true, (135423/500000)⟩, ⟨areaIndex (0,2,7), false, (106639/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [156, 11, 190, 26, 157, 182], ⟨areaIndex (4,1,6), false, (601041/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 18, 189, 191, 195, 7], ⟨areaIndex (2,4,6), true, (175033/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 19, 190, 192, 194, 17], ⟨areaIndex (2,5,6), true, (19713/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 20, 8, 181, 182, 179, 22], ⟨areaIndex (5,7,9), true, (12907/100000)⟩⟩, ⟨.polynomial 20, [25, 165], ⟨areaIndex (4,1,8), true, (19711/125000)⟩⟩, ⟨.polynomial 21, [216, 210, 3], ⟨areaIndex (0,2,4), true, (361033/1000000)⟩⟩, ⟨.polynomial 22, [217, 108, 3], ⟨areaIndex (0,2,5), true, (44381/125000)⟩⟩, ⟨.polynomial 24, [212, 206, 15], ⟨areaIndex (0,4,8), true, (21439/62500)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,8), true, (21439/62500)⟩, ⟨areaIndex (0,2,5), true, (44381/125000)⟩, ⟨areaIndex (0,2,4), true, (361033/1000000)⟩, ⟨areaIndex (4,1,8), true, (19711/125000)⟩, ⟨areaIndex (5,7,9), true, (12907/100000)⟩, ⟨areaIndex (2,5,6), true, (19713/125000)⟩, ⟨areaIndex (2,4,6), true, (175033/1000000)⟩, ⟨areaIndex (4,1,6), false, (601041/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [11, 198, 191], ⟨areaIndex (2,3,1), true, (38151/125000)⟩⟩, ⟨.polynomial 26, [18, 5, 179], ⟨areaIndex (5,6,9), true, (65233/200000)⟩⟩, ⟨.polynomial 8, [220, 10, 213, 23, 12], ⟨areaIndex (0,1,7), true, (145479/1000000)⟩⟩, ⟨.polynomial 27, [201, 27, 199, 25, 24, 216, 180], ⟨areaIndex (1,6,7), true, (55697/500000)⟩⟩, ⟨.polynomial 10, [207, 1, 194, 222, 206, 215, 168], ⟨areaIndex (0,4,7), true, (729/5000)⟩⟩, ⟨.polynomial 12, [6, 191, 216, 207, 223, 195, 176], ⟨areaIndex (2,5,7), true, (175327/1000000)⟩⟩, ⟨.polynomial 29, [1, 3, 192], ⟨areaIndex (0,4,1), true, (384279/1000000)⟩⟩, ⟨.polynomial 30, [205, 203, 3], ⟨areaIndex (2,1,7), true, (148697/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,1,7), true, (148697/500000)⟩, ⟨areaIndex (0,4,1), true, (384279/1000000)⟩, ⟨areaIndex (2,5,7), true, (175327/1000000)⟩, ⟨areaIndex (0,4,7), true, (729/5000)⟩, ⟨areaIndex (1,6,7), true, (55697/500000)⟩, ⟨areaIndex (0,1,7), true, (145479/1000000)⟩, ⟨areaIndex (5,6,9), true, (65233/200000)⟩, ⟨areaIndex (2,3,1), true, (38151/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [194, 21, 4], ⟨areaIndex (4,1,6), true, (339961/1000000)⟩⟩, ⟨.polynomial 19, [17, 26, 5], ⟨areaIndex (5,1,6), true, (330981/1000000)⟩⟩, ⟨.polynomial 31, [10, 187], ⟨areaIndex (2,4,8), true, (55829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [188, 17, 224, 230, 222, 5, 200], ⟨areaIndex (5,6,7), true, (3253/31250)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [27, 208, 220, 231, 12, 1, 24], ⟨areaIndex (4,6,8), true, (31577/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [183, 21, 10, 224, 189, 188], ⟨areaIndex (0,2,7), false, (5331/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [184, 22, 11, 225, 16, 217, 216], ⟨areaIndex (2,4,7), true, (67721/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [185, 23, 12, 226, 228, 150, 6], ⟨areaIndex (4,6,7), true, (67839/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,6,7), true, (67839/500000)⟩, ⟨areaIndex (2,4,7), true, (67721/250000)⟩, ⟨areaIndex (0,2,7), false, (5331/10000)⟩, ⟨areaIndex (4,6,8), true, (31577/200000)⟩, ⟨areaIndex (5,6,7), true, (3253/31250)⟩, ⟨areaIndex (2,4,8), true, (55829/500000)⟩, ⟨areaIndex (5,1,6), true, (330981/1000000)⟩, ⟨areaIndex (4,1,6), true, (339961/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [186, 24, 13, 227, 16, 204, 19], ⟨areaIndex (4,7,8), true, (145867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [186, 197, 224, 227, 239, 16, 221], ⟨areaIndex (2,3,6), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [183, 204, 10, 3, 221, 182], ⟨areaIndex (2,5,7), false, (205487/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [184, 205, 11, 4, 184], ⟨areaIndex (2,1,7), false, (512611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [185, 206, 12, 5, 220, 210], ⟨areaIndex (5,1,7), true, (57771/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [185, 11, 219, 26, 186, 211], ⟨areaIndex (4,1,6), false, (120201/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 18, 218, 220, 224, 7], ⟨areaIndex (2,4,6), true, (175053/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 19, 219, 221, 223, 17], ⟨areaIndex (2,5,6), true, (39429/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,6), true, (39429/250000)⟩, ⟨areaIndex (2,4,6), true, (175053/1000000)⟩, ⟨areaIndex (4,1,6), false, (120201/200000)⟩, ⟨areaIndex (5,1,7), true, (57771/500000)⟩, ⟨areaIndex (2,1,7), false, (512611/1000000)⟩, ⟨areaIndex (2,5,7), false, (205487/500000)⟩, ⟨areaIndex (2,3,6), true, (119209/1000000)⟩, ⟨areaIndex (4,7,8), true, (145867/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 20, 8, 210, 211, 208, 22], ⟨areaIndex (5,7,9), true, (3227/25000)⟩⟩, ⟨.polynomial 20, [25, 194], ⟨areaIndex (4,1,8), true, (158461/1000000)⟩⟩, ⟨.polynomial 21, [245, 239, 3], ⟨areaIndex (0,2,4), true, (361053/1000000)⟩⟩, ⟨.polynomial 22, [246, 137, 3], ⟨areaIndex (0,2,5), true, (17753/50000)⟩⟩, ⟨.polynomial 24, [241, 235, 15], ⟨areaIndex (0,4,8), true, (68777/200000)⟩⟩, ⟨.polynomial 25, [11, 227, 220], ⟨areaIndex (2,3,1), true, (305209/1000000)⟩⟩, ⟨.polynomial 26, [18, 5, 208], ⟨areaIndex (5,6,9), true, (10193/31250)⟩⟩, ⟨.polynomial 8, [249, 10, 242, 23, 12], ⟨areaIndex (0,1,7), true, (18217/125000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,1,7), true, (18217/125000)⟩, ⟨areaIndex (5,6,9), true, (10193/31250)⟩, ⟨areaIndex (2,3,1), true, (305209/1000000)⟩, ⟨areaIndex (0,4,8), true, (68777/200000)⟩, ⟨areaIndex (0,2,5), true, (17753/50000)⟩, ⟨areaIndex (0,2,4), true, (361053/1000000)⟩, ⟨areaIndex (4,1,8), true, (158461/1000000)⟩, ⟨areaIndex (5,7,9), true, (3227/25000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [230, 27, 228, 25, 24, 245, 209], ⟨areaIndex (1,6,7), true, (13941/125000)⟩⟩, ⟨.polynomial 10, [236, 1, 223, 251, 235, 244, 197], ⟨areaIndex (0,4,7), true, (145849/1000000)⟩⟩, ⟨.polynomial 12, [6, 220, 245, 236, 252, 224, 205], ⟨areaIndex (2,5,7), true, (175329/1000000)⟩⟩, ⟨.polynomial 29, [1, 3, 221], ⟨areaIndex (0,4,1), true, (76917/200000)⟩⟩, ⟨.polynomial 30, [234, 232, 3], ⟨areaIndex (2,1,7), true, (37191/125000)⟩⟩, ⟨.polynomial 18, [223, 21, 4], ⟨areaIndex (4,1,6), true, (170103/500000)⟩⟩, ⟨.polynomial 19, [17, 26, 5], ⟨areaIndex (5,1,6), true, (165583/500000)⟩⟩, ⟨.polynomial 31, [10, 216], ⟨areaIndex (2,4,8), true, (111939/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,8), true, (111939/1000000)⟩, ⟨areaIndex (5,1,6), true, (165583/500000)⟩, ⟨areaIndex (4,1,6), true, (170103/500000)⟩, ⟨areaIndex (2,1,7), true, (37191/125000)⟩, ⟨areaIndex (0,4,1), true, (76917/200000)⟩, ⟨areaIndex (2,5,7), true, (175329/1000000)⟩, ⟨areaIndex (0,4,7), true, (145849/1000000)⟩, ⟨areaIndex (1,6,7), true, (13941/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [26, 236, 248, 259, 11, 0, 23], ⟨areaIndex (4,6,8), true, (158321/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [211, 20, 9, 252, 217, 216], ⟨areaIndex (0,2,7), false, (66631/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [212, 21, 10, 253, 15, 245, 244], ⟨areaIndex (2,4,7), true, (135451/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [213, 22, 11, 254, 256, 178, 5], ⟨areaIndex (4,6,7), true, (67863/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [214, 23, 12, 255, 15, 232, 18], ⟨areaIndex (4,7,8), true, (29229/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [210, 231, 8, 2, 248, 209], ⟨areaIndex (2,5,7), false, (410821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [211, 232, 9, 3, 211], ⟨areaIndex (2,1,7), false, (512593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [212, 233, 10, 4, 247, 237], ⟨areaIndex (5,1,7), true, (2889/25000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (5,1,7), true, (2889/25000)⟩, ⟨areaIndex (2,1,7), false, (512593/1000000)⟩, ⟨areaIndex (2,5,7), false, (410821/1000000)⟩, ⟨areaIndex (4,7,8), true, (29229/200000)⟩, ⟨areaIndex (4,6,7), true, (67863/500000)⟩, ⟨areaIndex (2,4,7), true, (135451/500000)⟩, ⟨areaIndex (0,2,7), false, (66631/125000)⟩, ⟨areaIndex (4,6,8), true, (158321/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [212, 9, 246, 24, 213, 238], ⟨areaIndex (4,1,6), false, (18781/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 16, 245, 247, 251, 6], ⟨areaIndex (2,4,6), true, (87531/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 17, 246, 248, 250, 15], ⟨areaIndex (2,5,6), true, (78861/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 18, 7, 237, 238, 235, 20], ⟨areaIndex (5,7,9), true, (64541/500000)⟩⟩, ⟨.polynomial 20, [23, 221], ⟨areaIndex (4,1,8), true, (158859/1000000)⟩⟩, ⟨.polynomial 21, [272, 266, 3], ⟨areaIndex (0,2,4), true, (180531/500000)⟩⟩, ⟨.polynomial 24, [267, 261, 13], ⟨areaIndex (0,4,8), true, (344321/1000000)⟩⟩, ⟨.polynomial 26, [43, 3, 233], ⟨areaIndex (5,6,9), true, (163089/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (5,6,9), true, (163089/500000)⟩, ⟨areaIndex (0,4,8), true, (344321/1000000)⟩, ⟨areaIndex (0,2,4), true, (180531/500000)⟩, ⟨areaIndex (4,1,8), true, (158859/1000000)⟩, ⟨areaIndex (5,7,9), true, (64541/500000)⟩, ⟨areaIndex (2,5,6), true, (78861/500000)⟩, ⟨areaIndex (2,4,6), true, (87531/500000)⟩, ⟨areaIndex (4,1,6), false, (18781/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [274, 8, 267, 19, 10], ⟨areaIndex (0,1,7), true, (145833/1000000)⟩⟩, ⟨.polynomial 27, [255, 23, 253, 21, 20, 270, 234], ⟨areaIndex (1,6,7), true, (55797/500000)⟩⟩, ⟨.polynomial 10, [261, 1, 248, 276, 260, 269, 222], ⟨areaIndex (0,4,7), true, (145867/1000000)⟩⟩, ⟨.polynomial 29, [0, 2, 245], ⟨areaIndex (0,4,1), true, (3847/10000)⟩⟩, ⟨.polynomial 30, [258, 256, 2], ⟨areaIndex (2,1,7), true, (148797/500000)⟩⟩, ⟨.polynomial 18, [247, 17, 3], ⟨areaIndex (4,1,6), true, (2127/6250)⟩⟩, ⟨.polynomial 19, [14, 50, 4], ⟨areaIndex (5,1,6), true, (53/160)⟩⟩, ⟨.polynomial 31, [8, 240], ⟨areaIndex (2,4,8), true, (112081/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,8), true, (112081/1000000)⟩, ⟨areaIndex (5,1,6), true, (53/160)⟩, ⟨areaIndex (4,1,6), true, (2127/6250)⟩, ⟨areaIndex (2,1,7), true, (148797/500000)⟩, ⟨areaIndex (0,4,1), true, (3847/10000)⟩, ⟨areaIndex (0,4,7), true, (145867/1000000)⟩, ⟨areaIndex (1,6,7), true, (55797/500000)⟩, ⟨areaIndex (0,1,7), true, (145833/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [22, 260, 272, 283, 9, 0, 19], ⟨areaIndex (4,6,8), true, (79271/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [235, 17, 8, 276, 241, 240], ⟨areaIndex (0,2,7), false, (533029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [236, 18, 9, 277, 12, 269, 268], ⟨areaIndex (2,4,7), true, (270909/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [237, 19, 10, 278, 280, 202, 5], ⟨areaIndex (4,6,7), true, (135747/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [238, 20, 11, 279, 13, 256, 15], ⟨areaIndex (4,7,8), true, (36571/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [234, 255, 8, 2, 272, 233], ⟨areaIndex (2,5,7), false, (205373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [235, 256, 9, 3, 235], ⟨areaIndex (2,1,7), false, (256293/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [236, 257, 10, 4, 271, 261], ⟨areaIndex (5,1,7), true, (11557/100000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,1,7), true, (11557/100000)⟩, ⟨areaIndex (2,1,7), false, (256293/500000)⟩, ⟨areaIndex (2,5,7), false, (205373/500000)⟩, ⟨areaIndex (4,7,8), true, (36571/250000)⟩, ⟨areaIndex (4,6,7), true, (135747/1000000)⟩, ⟨areaIndex (2,4,7), true, (270909/1000000)⟩, ⟨areaIndex (0,2,7), false, (533029/1000000)⟩, ⟨areaIndex (4,6,8), true, (79271/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [236, 9, 270, 21, 237, 262], ⟨areaIndex (4,1,6), false, (300493/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 15, 269, 271, 275, 6], ⟨areaIndex (2,4,6), true, (87533/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 16, 270, 272, 274, 39], ⟨areaIndex (2,5,6), true, (39431/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 17, 7, 261, 262, 259, 19], ⟨areaIndex (5,7,9), true, (129083/1000000)⟩⟩, ⟨.polynomial 21, [295, 289, 2], ⟨areaIndex (0,2,4), true, (180533/500000)⟩⟩, ⟨.polynomial 22, [296, 187, 2], ⟨areaIndex (0,2,5), true, (88767/250000)⟩⟩, ⟨.polynomial 24, [291, 285, 13], ⟨areaIndex (0,4,8), true, (172271/500000)⟩⟩, ⟨.polynomial 26, [67, 3, 257], ⟨areaIndex (5,6,9), true, (326179/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (5,6,9), true, (326179/1000000)⟩, ⟨areaIndex (0,4,8), true, (172271/500000)⟩, ⟨areaIndex (0,2,5), true, (88767/250000)⟩, ⟨areaIndex (0,2,4), true, (180533/500000)⟩, ⟨areaIndex (5,7,9), true, (129083/1000000)⟩, ⟨areaIndex (2,5,6), true, (39431/250000)⟩, ⟨areaIndex (2,4,6), true, (87533/500000)⟩, ⟨areaIndex (4,1,6), false, (300493/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [298, 8, 291, 19, 10], ⟨areaIndex (0,1,7), true, (145881/1000000)⟩⟩, ⟨.polynomial 27, [279, 22, 277, 21, 20, 294, 258], ⟨areaIndex (1,6,7), true, (111621/1000000)⟩⟩, ⟨.polynomial 10, [285, 1, 272, 300, 284, 293, 246], ⟨areaIndex (0,4,7), true, (145877/1000000)⟩⟩, ⟨.polynomial 12, [5, 269, 294, 285, 301, 273, 254], ⟨areaIndex (2,5,7), true, (17533/100000)⟩⟩, ⟨.polynomial 29, [1, 3, 270], ⟨areaIndex (0,4,1), true, (192379/500000)⟩⟩, ⟨.polynomial 32, [1, 280, 9], ⟨areaIndex (2,5,9), true, (397413/1000000)⟩⟩, ⟨.polynomial 30, [284, 282, 4], ⟨areaIndex (2,1,7), true, (297621/1000000)⟩⟩, ⟨.polynomial 18, [273, 19, 5], ⟨areaIndex (4,1,6), true, (21273/62500)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,6), true, (21273/62500)⟩, ⟨areaIndex (2,1,7), true, (297621/1000000)⟩, ⟨areaIndex (2,5,9), true, (397413/1000000)⟩, ⟨areaIndex (0,4,1), true, (192379/500000)⟩, ⟨areaIndex (2,5,7), true, (17533/100000)⟩, ⟨areaIndex (0,4,7), true, (145877/1000000)⟩, ⟨areaIndex (1,6,7), true, (111621/1000000)⟩, ⟨areaIndex (0,1,7), true, (145881/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [9, 265], ⟨areaIndex (2,4,8), true, (14019/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [23, 285, 297, 308, 10, 0, 20], ⟨areaIndex (4,6,8), true, (158653/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [260, 18, 9, 301, 13, 293, 292], ⟨areaIndex (2,4,7), true, (270913/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [261, 19, 10, 302, 304, 226, 3], ⟨areaIndex (4,6,7), true, (135757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [257, 278, 5, 1, 295, 256], ⟨areaIndex (2,5,7), false, (82143/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [258, 279, 6, 2, 258], ⟨areaIndex (2,1,7), false, (256291/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [259, 280, 7, 3, 294, 284], ⟨areaIndex (5,1,7), true, (57787/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [1, 13, 291, 293, 297, 4], ⟨areaIndex (2,4,6), true, (43767/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,6), true, (43767/250000)⟩, ⟨areaIndex (5,1,7), true, (57787/500000)⟩, ⟨areaIndex (2,1,7), false, (256291/500000)⟩, ⟨areaIndex (2,5,7), false, (82143/200000)⟩, ⟨areaIndex (4,6,7), true, (135757/1000000)⟩, ⟨areaIndex (2,4,7), true, (270913/1000000)⟩, ⟨areaIndex (4,6,8), true, (158653/1000000)⟩, ⟨areaIndex (2,4,8), true, (14019/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [2, 14, 292, 294, 296, 12], ⟨areaIndex (2,5,6), true, (78863/500000)⟩⟩, ⟨.polynomial 21, [316, 310, 1], ⟨areaIndex (0,2,4), true, (90267/250000)⟩⟩, ⟨.polynomial 24, [311, 305, 8], ⟨areaIndex (0,4,8), true, (344653/1000000)⟩⟩, ⟨.polynomial 33, [69, 10, 303, 301, 261], ⟨areaIndex (2,3,4), true, (117679/1000000)⟩⟩, ⟨.polynomial 8, [318, 5, 311, 13, 7], ⟨areaIndex (0,1,7), true, (145901/1000000)⟩⟩, ⟨.polynomial 34, [319, 25, 312, 296, 8], ⟨areaIndex (0,7,9), true, (13593/125000)⟩⟩, ⟨.polynomial 27, [300, 19, 298, 17, 15, 315, 279], ⟨areaIndex (1,6,7), true, (55817/500000)⟩⟩, ⟨.polynomial 35, [3, 0, 296, 299, 73, 11, 268], ⟨areaIndex (3,6,7), true, (107293/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,6,7), true, (107293/1000000)⟩, ⟨areaIndex (1,6,7), true, (55817/500000)⟩, ⟨areaIndex (0,7,9), true, (13593/125000)⟩, ⟨areaIndex (0,1,7), true, (145901/1000000)⟩, ⟨areaIndex (2,3,4), true, (117679/1000000)⟩, ⟨areaIndex (0,4,8), true, (344653/1000000)⟩, ⟨areaIndex (0,2,4), true, (90267/250000)⟩, ⟨areaIndex (2,5,6), true, (78863/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 36, [320, 312, 0], ⟨areaIndex (0,3,7), true, (293293/1000000)⟩⟩, ⟨.polynomial 17, [316, 4, 10], ⟨areaIndex (0,5,1), true, (14179/40000)⟩⟩, ⟨.polynomial 37, [317, 4, 30], ⟨areaIndex (0,5,9), true, (330827/1000000)⟩⟩, ⟨.polynomial 30, [305, 303, 4], ⟨areaIndex (2,1,7), true, (148817/500000)⟩⟩, ⟨.polynomial 18, [294, 16, 5], ⟨areaIndex (4,1,6), true, (340391/1000000)⟩⟩, ⟨.polynomial 19, [14, 97, 6], ⟨areaIndex (5,1,6), true, (41413/125000)⟩⟩, ⟨.polynomial 38, [4], ⟨areaIndex (0,3,1), true, (14179/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [281, 16, 10, 322, 13, 314, 313], ⟨areaIndex (2,4,7), true, (54183/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,7), true, (54183/200000)⟩, ⟨areaIndex (0,3,1), true, (14179/40000)⟩, ⟨areaIndex (5,1,6), true, (41413/125000)⟩, ⟨areaIndex (4,1,6), true, (340391/1000000)⟩, ⟨areaIndex (2,1,7), true, (148817/500000)⟩, ⟨areaIndex (0,5,9), true, (330827/1000000)⟩, ⟨areaIndex (0,5,1), true, (14179/40000)⟩, ⟨areaIndex (0,3,7), true, (293293/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [282, 17, 11, 323, 325, 247, 3], ⟨areaIndex (4,6,7), true, (135761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,5, true⟩, [278, 299, 5, 1, 280, 307, 274], ⟨areaIndex (3,5,7), false, (523817/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [278, 4, 312, 17, 279, 304], ⟨areaIndex (4,1,6), false, (300491/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [0, 12, 2, 301, 15, 85, 97], ⟨areaIndex (2,3,7), true, (80139/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,7), true, (80139/500000)⟩, ⟨areaIndex (4,1,6), false, (300491/500000)⟩, ⟨areaIndex (3,5,7), false, (523817/1000000)⟩, ⟨areaIndex (4,6,7), true, (135761/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-14179/40000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-344653/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-330827/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-397413/1000000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-326179/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-78863/500000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-80139/500000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-129083/1000000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-145901/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-17533/100000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-340391/1000000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-293293/1000000),[])]
def factor21 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-148817/500000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (323761/250000)
end CoordinateRelation27
def factor27 : Polynomial := [((-771227/1000000),[2]), ((771227/1000000),[1]), ((323761/250000),[2, 9]), ((-323761/250000),[1, 9])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (14179/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((14179/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (344653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((344653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (330827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((330827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (397413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((397413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (326179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((326179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (78863/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((78863/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (80139/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((80139/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (129083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((129083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (145901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((145901/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (17533/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((17533/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (340391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((340391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (293293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((293293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (148817/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((148817/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (523817/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((523817/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (1,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(233359/500000)), ((31/251),(528279/1000000)), ((717351/1000000),(220/251)), ((93563/200000),(220/251)), ((717351/1000000),(220/251)), ((529671/1000000),(220/251)), ((38517/250000),(427101/1000000)), ((43301/200000),(67013/125000)), ((173129/500000),(110777/200000)), ((595521/1000000),(156699/200000)), ((863283/1000000),1), ((31/251),(265921/500000)), ((31/251),(230091/500000)), ((712259/1000000),1)]

def box0 : Box := [((31/251),(472071/1000000)), ((31/251),(31657/55000)), ((470757/1000000),(220/251)), ((464697/1000000),(220/251)), ((500949/1000000),(220/251)), ((527929/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(265921/500000)), ((31/251),(499051/1000000)), ((124891/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(472071/1000000)⟩, ⟨0,2,true,(470757/1000000)⟩, ⟨0,5,true,(527929/1000000)⟩, ⟨1,3,true,(464697/1000000)⟩, ⟨1,11,false,(265921/500000)⟩, ⟨2,4,true,(500949/1000000)⟩, ⟨2,12,false,(499051/1000000)⟩, ⟨2,13,true,(124891/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(472071/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((464697/1000000),(220/251)), ((717351/1000000),(220/251)), ((527929/1000000),(220/251)), ((31/251),(220/251)), ((79157/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((81533/125000),1), ((31/251),(265921/500000)), ((31/251),(239541/500000)), ((87569/125000),1)]
def cutGroup1 : List Cut := [⟨3,1,false,(528279/1000000)⟩, ⟨3,2,true,(471721/1000000)⟩, ⟨4,4,true,(129123/250000)⟩, ⟨4,12,false,(239541/500000)⟩, ⟨5,4,true,(717351/1000000)⟩, ⟨6,10,true,(81533/125000)⟩, ⟨7,13,true,(87569/125000)⟩, ⟨8,7,true,(79157/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(472071/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((464697/1000000),(220/251)), ((717351/1000000),(220/251)), ((527929/1000000),(220/251)), ((31/251),(567929/1000000)), ((79157/500000),(566821/1000000)), ((96881/500000),(326709/500000)), ((42571/200000),(156699/200000)), ((81533/125000),1), ((31/251),(265921/500000)), ((31/251),(239541/500000)), ((87569/125000),1)]
def cutGroup2 : List Cut := [⟨9,7,false,(566821/1000000)⟩, ⟨10,6,false,(153019/250000)⟩, ⟨11,6,false,(567929/1000000)⟩, ⟨12,9,true,(42571/200000)⟩, ⟨13,9,false,(862881/1000000)⟩, ⟨14,8,true,(96881/500000)⟩, ⟨15,8,false,(326709/500000)⟩, ⟨16,9,false,(156699/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(472071/1000000)), ((31/251),(528279/1000000)), ((717351/1000000),(220/251)), ((464697/1000000),(220/251)), ((717351/1000000),(220/251)), ((527929/1000000),(220/251)), ((68621/500000),(567929/1000000)), ((43301/200000),(67013/125000)), ((308041/1000000),(110777/200000)), ((537651/1000000),(156699/200000)), ((81533/125000),1), ((31/251),(265921/500000)), ((31/251),(239541/500000)), ((87569/125000),1)]
def cutGroup3 : List Cut := [⟨17,7,true,(43301/200000)⟩, ⟨18,6,true,(68621/500000)⟩, ⟨19,7,false,(67013/125000)⟩, ⟨20,9,true,(183027/500000)⟩, ⟨21,8,true,(308041/1000000)⟩, ⟨22,8,false,(110777/200000)⟩, ⟨22,9,true,(537651/1000000)⟩, ⟨23,2,true,(717351/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(470329/1000000)), ((31/251),(528279/1000000)), ((717351/1000000),(220/251)), ((233501/500000),(220/251)), ((717351/1000000),(220/251)), ((529671/1000000),(220/251)), ((68621/500000),(567929/1000000)), ((43301/200000),(67013/125000)), ((65703/200000),(110777/200000)), ((595521/1000000),(156699/200000)), ((863283/1000000),1), ((31/251),(265921/500000)), ((31/251),(230091/500000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨24,5,true,(529671/1000000)⟩, ⟨25,0,false,(470329/1000000)⟩, ⟨26,8,true,(65703/200000)⟩, ⟨27,9,true,(595521/1000000)⟩, ⟨1,3,true,(233501/500000)⟩, ⟨6,10,true,(863283/1000000)⟩, ⟨7,13,true,(702049/1000000)⟩, ⟨9,12,false,(230091/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨10,6,false,(110777/200000)⟩, ⟨28,13,true,(712259/1000000)⟩, ⟨29,6,false,(427101/1000000)⟩, ⟨18,6,true,(38517/250000)⟩, ⟨26,8,true,(173129/500000)⟩, ⟨1,3,true,(93563/200000)⟩, ⟨22,0,false,(233359/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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
  exact coordinate_bounds p hs hstate34


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-254001802097/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-75122233509/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((60113889/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-113989249/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-38920290828109/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((326089195877/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-11617723177/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1161/4000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((1026617483/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2812266730079/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-50209078195877/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-13515365411/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1525476815218147/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,1) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb15 := (Bracket.fact (5,6,0) false) :: tb14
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
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 0 2 true
            [(-1,[0, 1]), (1,[0]), (1,[1, 3])] ((85740855550589/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 4) (W 0) (W 2) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb20 := (Bracket.fact (4,0,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (5,7,9), false, (76446531/251000000)⟩, ⟨areaIndex (5,1,9), false, (88892181/251000000)⟩, ⟨areaIndex (4,1,7), false, (70524229/251000000)⟩, ⟨areaIndex (3,1,8), false, (78971822513021/125500000000000)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (26269131301/31500500000)⟩, ⟨areaIndex (2,1,7), false, (5972380859/12600200000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,7), false, (22833255653729/50200000000000)⟩, ⟨areaIndex (2,5,1), false, (52510538899/63001000000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,7), false, (8150874617/12600200000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (26015766379/31500500000)⟩, ⟨areaIndex (0,2,7), false, (425854736213/1000000000000)⟩, ⟨areaIndex (0,2,4), false, (85740855550589/125500000000000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (717351/1000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (2253696298799/10040000000000)⟩, ⟨areaIndex (3,4,6), true, (39395645099/200000000000)⟩, ⟨areaIndex (3,4,1), true, (119339101/251000000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,8), true, (11617723177/62500000000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,7), true, (113989249/787512500)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (10490461101/63001000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (11817/62500)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (5484733621/31500500000)⟩, ⟨areaIndex (0,3,8), true, (3215773503468597/31500500000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (717351/1000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,9) false (76446531/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 false
              [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12])] ((76446531/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((88892181/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (70524229/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((70524229/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (78971822513021/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((78971822513021/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (26269131301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((26269131301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,7) true (22833255653729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
              [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((22833255653729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26015766379/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26015766379/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (425854736213/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((425854736213/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (85740855550589/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((85740855550589/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (717351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-717351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (2253696298799/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-2253696298799/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (39395645099/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-39395645099/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (119339101/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-119339101/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,7,8) false (11617723177/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-11617723177/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (113989249/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-113989249/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (10490461101/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10490461101/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (11817/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-11817/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5484733621/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5484733621/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (3215773503468597/31500500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-3215773503468597/31500500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (717351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-717351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 7 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 4 5 6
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 57, 64, 63, 16], ⟨areaIndex (0,2,5), true, (161381/500000)⟩⟩, ⟨.polynomial 1, [49, 44, 48, 46, 7], ⟨areaIndex (2,4,6), true, (164567/1000000)⟩⟩, ⟨.polynomial 2, [65, 39, 63, 43, 21], ⟨areaIndex (3,5,8), true, (24011/250000)⟩⟩, ⟨.polynomial 3, [54, 40, 53, 43, 6], ⟨areaIndex (2,3,4), true, (111503/1000000)⟩⟩, ⟨.polynomial 4, [55, 1, 54, 40, 15], ⟨areaIndex (3,1,8), true, (24837/200000)⟩⟩, ⟨.polynomial 5, [68, 34, 62, 41, 18], ⟨areaIndex (3,5,7), true, (40433/200000)⟩⟩, ⟨.polynomial 6, [52, 36, 50, 40, 16], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 7, [71, 0, 64, 51, 15], ⟨areaIndex (0,1,7), true, (15791/125000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,7), true, (15791/125000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩, ⟨areaIndex (3,5,7), true, (40433/200000)⟩, ⟨areaIndex (3,1,8), true, (24837/200000)⟩, ⟨areaIndex (2,3,4), true, (111503/1000000)⟩, ⟨areaIndex (3,5,8), true, (24011/250000)⟩, ⟨areaIndex (2,4,6), true, (164567/1000000)⟩, ⟨areaIndex (0,2,5), true, (161381/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 65, 38, 7, 52, 68, 21], ⟨areaIndex (2,4,7), true, (216877/1000000)⟩⟩, ⟨.polynomial 9, [58, 65, 43, 74, 55, 68, 19], ⟨areaIndex (0,5,6), true, (13051/125000)⟩⟩, ⟨.polynomial 10, [70, 54, 43, 76, 67, 58, 19], ⟨areaIndex (0,4,7), true, (9131/62500)⟩⟩, ⟨.polynomial 11, [70, 53, 64, 2, 69, 54, 31], ⟨areaIndex (4,6,8), true, (29777/200000)⟩⟩, ⟨.polynomial 12, [11, 42, 69, 60, 76, 46, 27], ⟨areaIndex (2,5,7), true, (8567/50000)⟩⟩, ⟨.polynomial 13, [62, 38, 47, 56, 61, 40, 22], ⟨areaIndex (4,6,7), true, (27449/250000)⟩⟩, ⟨.polynomial 14, [79, 73, 12], ⟨areaIndex (0,2,4), true, (350567/1000000)⟩⟩, ⟨.polynomial 15, [74, 68, 3], ⟨areaIndex (0,4,8), true, (66977/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,8), true, (66977/200000)⟩, ⟨areaIndex (0,2,4), true, (350567/1000000)⟩, ⟨areaIndex (4,6,7), true, (27449/250000)⟩, ⟨areaIndex (2,5,7), true, (8567/50000)⟩, ⟨areaIndex (4,6,8), true, (29777/200000)⟩, ⟨areaIndex (0,4,7), true, (9131/62500)⟩, ⟨areaIndex (0,5,6), true, (13051/125000)⟩, ⟨areaIndex (2,4,7), true, (216877/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 8, 9], ⟨areaIndex (0,5,1), true, (166139/500000)⟩⟩, ⟨.polynomial 17, [47, 3, 42], ⟨areaIndex (4,1,6), true, (73949/250000)⟩⟩, ⟨.polynomial 18, [2, 39], ⟨areaIndex (2,4,8), true, (111237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [39, 62, 73, 84, 82, 71, 13], ⟨areaIndex (3,5,6), true, (307299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [39, 59, 79, 82, 77, 14, 53], ⟨areaIndex (5,6,7), true, (26323/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [39, 1, 11, 83, 5, 58, 53], ⟨areaIndex (4,6,8), true, (44451/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [39, 57, 78, 84, 82, 63, 56], ⟨areaIndex (4,5,6), true, (130637/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [37, 1, 76, 82, 41, 64, 20], ⟨areaIndex (3,5,6), false, (63287/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,6), false, (63287/100000)⟩, ⟨areaIndex (4,5,6), true, (130637/1000000)⟩, ⟨areaIndex (4,6,8), true, (44451/250000)⟩, ⟨areaIndex (5,6,7), true, (26323/250000)⟩, ⟨areaIndex (3,5,6), true, (307299/1000000)⟩, ⟨areaIndex (2,4,8), true, (111237/1000000)⟩, ⟨areaIndex (4,1,6), true, (73949/250000)⟩, ⟨areaIndex (0,5,1), true, (166139/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [37, 17, 16, 81, 9, 73, 72], ⟨areaIndex (2,4,7), true, (13617/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [38, 18, 17, 82, 88, 61], ⟨areaIndex (3,5,7), true, (223849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 19, 18, 83, 85, 3, 8], ⟨areaIndex (4,6,7), true, (6439/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [39, 51, 80, 83, 94, 78, 77], ⟨areaIndex (2,3,6), true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [38, 58, 72, 3, 77, 37], ⟨areaIndex (2,5,7), false, (426737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [39, 59, 73, 4, 79, 66, 24], ⟨areaIndex (3,7,8), true, (102689/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [36, 55, 73, 75, 78, 5], ⟨areaIndex (2,4,6), true, (189601/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [37, 56, 74, 76, 77, 18], ⟨areaIndex (2,5,6), true, (33957/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,5,6), true, (33957/200000)⟩, ⟨areaIndex (2,4,6), true, (189601/1000000)⟩, ⟨areaIndex (3,7,8), true, (102689/1000000)⟩, ⟨areaIndex (2,5,7), false, (426737/1000000)⟩, ⟨areaIndex (2,3,6), true, (28993/250000)⟩, ⟨areaIndex (4,6,7), true, (6439/50000)⟩, ⟨areaIndex (3,5,7), true, (223849/1000000)⟩, ⟨areaIndex (2,4,7), true, (13617/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [38, 57, 75, 77, 28, 72, 70], ⟨areaIndex (3,4,6), true, (205077/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [39, 58, 76, 78, 83, 28, 3], ⟨areaIndex (3,6,8), true, (101019/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [40, 59, 77, 79, 44, 36], ⟨areaIndex (4,1,6), false, (146919/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, true⟩, [41, 60, 78, 80, 42, 36, 35], ⟨areaIndex (5,6,9), false, (9168/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 61, 9, 66, 67, 64, 62], ⟨areaIndex (5,7,9), true, (61217/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 59, 0, 16, 20, 93, 92], ⟨areaIndex (0,1,7), true, (5237/40000)⟩⟩, ⟨.polynomial 19, [103, 97, 7], ⟨areaIndex (0,2,4), true, (375601/1000000)⟩⟩, ⟨.polynomial 20, [104, 29, 7], ⟨areaIndex (0,2,5), true, (367193/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,5), true, (367193/1000000)⟩, ⟨areaIndex (0,2,4), true, (375601/1000000)⟩, ⟨areaIndex (0,1,7), true, (5237/40000)⟩, ⟨areaIndex (5,7,9), true, (61217/500000)⟩, ⟨areaIndex (5,6,9), false, (9168/15625)⟩, ⟨areaIndex (4,1,6), false, (146919/250000)⟩, ⟨areaIndex (3,6,8), true, (101019/1000000)⟩, ⟨areaIndex (3,4,6), true, (205077/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 21, [29, 2, 70], ⟨areaIndex (0,4,1), true, (370021/1000000)⟩⟩, ⟨.polynomial 22, [100, 94, 19], ⟨areaIndex (0,4,8), true, (90951/250000)⟩⟩, ⟨.polynomial 23, [14, 87, 77], ⟨areaIndex (2,3,1), true, (75493/250000)⟩⟩, ⟨.polynomial 24, [22, 6, 65], ⟨areaIndex (5,6,9), true, (160363/500000)⟩⟩, ⟨.polynomial 25, [1, 25, 94, 92, 49], ⟨areaIndex (2,3,4), true, (4707/40000)⟩⟩, ⟨.polynomial 26, [81, 11, 42, 80, 21], ⟨areaIndex (3,1,8), true, (128617/1000000)⟩⟩, ⟨.polynomial 7, [110, 39, 103, 90, 17], ⟨areaIndex (0,1,7), true, (134649/1000000)⟩⟩, ⟨.polynomial 27, [92, 36, 90, 6, 91, 106, 68], ⟨areaIndex (1,6,7), true, (21647/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,7), true, (21647/200000)⟩, ⟨areaIndex (0,1,7), true, (134649/1000000)⟩, ⟨areaIndex (3,1,8), true, (128617/1000000)⟩, ⟨areaIndex (2,3,4), true, (4707/40000)⟩, ⟨areaIndex (5,6,9), true, (160363/500000)⟩, ⟨areaIndex (2,3,1), true, (75493/250000)⟩, ⟨areaIndex (0,4,8), true, (90951/250000)⟩, ⟨areaIndex (0,4,1), true, (370021/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [83, 6, 14, 7, 2, 107, 67], ⟨areaIndex (1,6,8), true, (100709/1000000)⟩⟩, ⟨.polynomial 29, [109, 94, 26, 115, 108, 95, 59], ⟨areaIndex (0,5,6), true, (26493/250000)⟩⟩, ⟨.polynomial 11, [109, 92, 103, 25, 8, 93, 70], ⟨areaIndex (4,6,8), true, (179517/1000000)⟩⟩, ⟨.polynomial 12, [11, 81, 108, 99, 115, 85, 66], ⟨areaIndex (2,5,7), true, (176827/1000000)⟩⟩, ⟨.polynomial 30, [41, 5, 82], ⟨areaIndex (0,4,1), true, (74749/200000)⟩⟩, ⟨.polynomial 15, [112, 106, 2], ⟨areaIndex (0,4,8), true, (365517/1000000)⟩⟩, ⟨.polynomial 31, [99, 97, 6], ⟨areaIndex (2,1,7), true, (58847/200000)⟩⟩, ⟨.polynomial 17, [85, 28, 7], ⟨areaIndex (4,1,6), true, (66003/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,1,6), true, (66003/200000)⟩, ⟨areaIndex (2,1,7), true, (58847/200000)⟩, ⟨areaIndex (0,4,8), true, (365517/1000000)⟩, ⟨areaIndex (0,4,1), true, (74749/200000)⟩, ⟨areaIndex (2,5,7), true, (176827/1000000)⟩, ⟨areaIndex (4,6,8), true, (179517/1000000)⟩, ⟨areaIndex (0,5,6), true, (26493/250000)⟩, ⟨areaIndex (1,6,8), true, (100709/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [49, 35, 8], ⟨areaIndex (5,1,6), true, (326477/1000000)⟩⟩, ⟨.polynomial 18, [3, 78], ⟨areaIndex (2,4,8), true, (30353/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [78, 101, 112, 123, 121, 110, 32], ⟨areaIndex (3,5,6), true, (156017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 26, 118, 121, 116, 33, 92], ⟨areaIndex (5,6,7), true, (53867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 1, 10, 122, 6, 97, 92], ⟨areaIndex (4,6,8), true, (2969/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 54, 14, 118, 22, 110, 109], ⟨areaIndex (2,4,7), true, (17289/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 55, 15, 119, 121, 39, 6], ⟨areaIndex (4,6,7), true, (33519/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 14, 116, 119, 130, 20, 113], ⟨areaIndex (2,3,6), true, (118809/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,6), true, (118809/1000000)⟩, ⟨areaIndex (4,6,7), true, (33519/250000)⟩, ⟨areaIndex (2,4,7), true, (17289/62500)⟩, ⟨areaIndex (4,6,8), true, (2969/15625)⟩, ⟨areaIndex (5,6,7), true, (53867/500000)⟩, ⟨areaIndex (3,5,6), true, (156017/500000)⟩, ⟨areaIndex (2,4,8), true, (30353/250000)⟩, ⟨areaIndex (5,1,6), true, (326477/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [74, 94, 9, 2, 130, 11], ⟨areaIndex (0,1,7), true, (33833/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [75, 95, 10, 3, 114, 74], ⟨areaIndex (2,5,7), false, (102339/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 96, 11, 4, 116, 103, 20], ⟨areaIndex (3,7,8), true, (1303/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [77, 97, 12, 5, 113, 101], ⟨areaIndex (5,1,7), true, (14387/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [77, 11, 113, 36, 78, 102], ⟨areaIndex (4,1,6), false, (58637/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [75, 21, 112, 114, 117, 7], ⟨areaIndex (2,4,6), true, (95221/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [76, 22, 113, 115, 116, 18], ⟨areaIndex (2,5,6), true, (170861/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [77, 23, 114, 116, 26, 111, 109], ⟨areaIndex (3,4,6), true, (208827/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,6), true, (208827/1000000)⟩, ⟨areaIndex (2,5,6), true, (170861/1000000)⟩, ⟨areaIndex (2,4,6), true, (95221/500000)⟩, ⟨areaIndex (4,1,6), false, (58637/100000)⟩, ⟨areaIndex (5,1,7), true, (14387/125000)⟩, ⟨areaIndex (3,7,8), true, (1303/12500)⟩, ⟨areaIndex (2,5,7), false, (102339/250000)⟩, ⟨areaIndex (0,1,7), true, (33833/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [78, 24, 115, 117, 122, 26, 5], ⟨areaIndex (3,6,8), true, (102193/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 25, 10, 103, 104, 101, 29], ⟨areaIndex (5,7,9), true, (64559/500000)⟩⟩, ⟨.polynomial 19, [139, 133, 4], ⟨areaIndex (0,2,4), true, (188221/500000)⟩⟩, ⟨.polynomial 20, [140, 25, 4], ⟨areaIndex (0,2,5), true, (369833/1000000)⟩⟩, ⟨.polynomial 21, [65, 11, 106], ⟨areaIndex (0,4,1), true, (93607/250000)⟩⟩, ⟨.polynomial 22, [136, 130, 16], ⟨areaIndex (0,4,8), true, (23501/62500)⟩⟩, ⟨.polynomial 23, [14, 123, 113], ⟨areaIndex (2,3,1), true, (304809/1000000)⟩⟩, ⟨.polynomial 24, [19, 5, 101], ⟨areaIndex (5,6,9), true, (82463/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,6,9), true, (82463/250000)⟩, ⟨areaIndex (2,3,1), true, (304809/1000000)⟩, ⟨areaIndex (0,4,8), true, (23501/62500)⟩, ⟨areaIndex (0,4,1), true, (93607/250000)⟩, ⟨areaIndex (0,2,5), true, (369833/1000000)⟩, ⟨areaIndex (0,2,4), true, (188221/500000)⟩, ⟨areaIndex (5,7,9), true, (64559/500000)⟩, ⟨areaIndex (3,6,8), true, (102193/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [1, 22, 130, 128, 85], ⟨areaIndex (2,3,4), true, (30443/250000)⟩⟩, ⟨.polynomial 26, [117, 8, 78, 116, 57], ⟨areaIndex (3,1,8), true, (32487/250000)⟩⟩, ⟨.polynomial 5, [145, 14, 139, 118, 95], ⟨areaIndex (3,5,7), true, (113091/500000)⟩⟩, ⟨.polynomial 7, [147, 15, 140, 28, 17], ⟨areaIndex (0,1,7), true, (14529/100000)⟩⟩, ⟨.polynomial 27, [129, 73, 127, 7, 29, 143, 105], ⟨areaIndex (1,6,7), true, (110909/1000000)⟩⟩, ⟨.polynomial 28, [120, 7, 12, 8, 3, 144, 104], ⟨areaIndex (1,6,8), true, (20661/200000)⟩⟩, ⟨.polynomial 10, [146, 31, 119, 152, 143, 134, 95], ⟨areaIndex (0,4,7), true, (74639/500000)⟩⟩, ⟨.polynomial 12, [11, 117, 144, 135, 151, 121, 102], ⟨areaIndex (2,5,7), true, (177153/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,5,7), true, (177153/1000000)⟩, ⟨areaIndex (0,4,7), true, (74639/500000)⟩, ⟨areaIndex (1,6,8), true, (20661/200000)⟩, ⟨areaIndex (1,6,7), true, (110909/1000000)⟩, ⟨areaIndex (0,1,7), true, (14529/100000)⟩, ⟨areaIndex (3,5,7), true, (113091/500000)⟩, ⟨areaIndex (3,1,8), true, (32487/250000)⟩, ⟨areaIndex (2,3,4), true, (30443/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [1, 4, 118], ⟨areaIndex (0,4,1), true, (24223/62500)⟩⟩, ⟨.polynomial 31, [134, 132, 4], ⟨areaIndex (2,1,7), true, (296909/1000000)⟩⟩, ⟨.polynomial 17, [120, 27, 5], ⟨areaIndex (4,1,6), true, (67597/200000)⟩⟩, ⟨.polynomial 32, [23, 31, 6], ⟨areaIndex (5,1,6), true, (333739/1000000)⟩⟩, ⟨.polynomial 18, [14, 113], ⟨areaIndex (2,4,8), true, (124899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [113, 136, 147, 158, 156, 145, 10], ⟨areaIndex (3,5,6), true, (9767/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [113, 22, 153, 156, 151, 11, 127], ⟨areaIndex (5,6,7), true, (107997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [113, 1, 45, 157, 17, 132, 127], ⟨areaIndex (4,6,8), true, (193919/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,8), true, (193919/1000000)⟩, ⟨areaIndex (5,6,7), true, (107997/1000000)⟩, ⟨areaIndex (3,5,6), true, (9767/31250)⟩, ⟨areaIndex (2,4,8), true, (124899/1000000)⟩, ⟨areaIndex (5,1,6), true, (333739/1000000)⟩, ⟨areaIndex (4,1,6), true, (67597/200000)⟩, ⟨areaIndex (2,1,7), true, (296909/1000000)⟩, ⟨areaIndex (0,4,1), true, (24223/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [109, 28, 12, 153, 21, 145, 144], ⟨areaIndex (2,4,7), true, (277451/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [110, 29, 13, 154, 156, 74, 6], ⟨areaIndex (4,6,7), true, (67903/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [110, 12, 151, 154, 165, 19, 148], ⟨areaIndex (2,3,6), true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [109, 129, 9, 2, 148, 108], ⟨areaIndex (2,5,7), false, (81261/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [110, 130, 10, 3, 150, 137, 18], ⟨areaIndex (3,7,8), true, (20939/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [111, 131, 11, 4, 147, 135], ⟨areaIndex (5,1,7), true, (115473/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [111, 10, 147, 31, 112, 136], ⟨areaIndex (4,1,6), false, (292619/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [109, 18, 146, 148, 151, 6], ⟨areaIndex (2,4,6), true, (47651/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,4,6), true, (47651/250000)⟩, ⟨areaIndex (4,1,6), false, (292619/500000)⟩, ⟨areaIndex (5,1,7), true, (115473/1000000)⟩, ⟨areaIndex (3,7,8), true, (20939/200000)⟩, ⟨areaIndex (2,5,7), false, (81261/200000)⟩, ⟨areaIndex (2,3,6), true, (2979/25000)⟩, ⟨areaIndex (4,6,7), true, (67903/500000)⟩, ⟨areaIndex (2,4,7), true, (277451/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [110, 19, 147, 149, 150, 16], ⟨areaIndex (2,5,6), true, (6837/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [111, 20, 148, 150, 24, 145, 143], ⟨areaIndex (3,4,6), true, (211317/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [112, 21, 149, 151, 156, 24, 5], ⟨areaIndex (3,6,8), true, (6409/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 22, 9, 137, 138, 135, 27], ⟨areaIndex (5,7,9), true, (65319/500000)⟩⟩, ⟨.polynomial 19, [173, 167, 4], ⟨areaIndex (0,2,4), true, (94151/250000)⟩⟩, ⟨.polynomial 20, [174, 59, 4], ⟨areaIndex (0,2,5), true, (369897/1000000)⟩⟩, ⟨.polynomial 22, [169, 163, 14], ⟨areaIndex (0,4,8), true, (379919/1000000)⟩⟩, ⟨.polynomial 23, [12, 156, 146], ⟨areaIndex (2,3,1), true, (7629/25000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,3,1), true, (7629/25000)⟩, ⟨areaIndex (0,4,8), true, (379919/1000000)⟩, ⟨areaIndex (0,2,5), true, (369897/1000000)⟩, ⟨areaIndex (0,2,4), true, (94151/250000)⟩, ⟨areaIndex (5,7,9), true, (65319/500000)⟩, ⟨areaIndex (3,6,8), true, (6409/62500)⟩, ⟨areaIndex (3,4,6), true, (211317/1000000)⟩, ⟨areaIndex (2,5,6), true, (6837/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [17, 4, 134], ⟨areaIndex (5,6,9), true, (66327/200000)⟩⟩, ⟨.polynomial 25, [1, 20, 163, 161, 118], ⟨areaIndex (2,3,4), true, (123099/1000000)⟩⟩, ⟨.polynomial 26, [150, 7, 111, 149, 90], ⟨areaIndex (3,1,8), true, (65173/500000)⟩⟩, ⟨.polynomial 5, [178, 13, 172, 151, 128], ⟨areaIndex (3,5,7), true, (226591/1000000)⟩⟩, ⟨.polynomial 7, [180, 14, 173, 26, 16], ⟨areaIndex (0,1,7), true, (36813/250000)⟩⟩, ⟨.polynomial 27, [162, 30, 160, 28, 27, 176, 138], ⟨areaIndex (1,6,7), true, (22699/200000)⟩⟩, ⟨.polynomial 28, [153, 7, 11, 29, 3, 177, 137], ⟨areaIndex (1,6,8), true, (5279/50000)⟩⟩, ⟨.polynomial 10, [179, 29, 152, 185, 176, 167, 128], ⟨areaIndex (0,4,7), true, (149837/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,7), true, (149837/1000000)⟩, ⟨areaIndex (1,6,8), true, (5279/50000)⟩, ⟨areaIndex (1,6,7), true, (22699/200000)⟩, ⟨areaIndex (0,1,7), true, (36813/250000)⟩, ⟨areaIndex (3,5,7), true, (226591/1000000)⟩, ⟨areaIndex (3,1,8), true, (65173/500000)⟩, ⟨areaIndex (2,3,4), true, (123099/1000000)⟩, ⟨areaIndex (5,6,9), true, (66327/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [10, 150, 177, 168, 184, 154, 135], ⟨areaIndex (2,5,7), true, (177161/1000000)⟩⟩, ⟨.polynomial 30, [1, 4, 151], ⟨areaIndex (0,4,1), true, (390089/1000000)⟩⟩, ⟨.polynomial 31, [167, 165, 4], ⟨areaIndex (2,1,7), true, (59899/200000)⟩⟩, ⟨.polynomial 17, [153, 25, 5], ⟨areaIndex (4,1,6), true, (342301/1000000)⟩⟩, ⟨.polynomial 32, [22, 29, 6], ⟨areaIndex (5,1,6), true, (67393/200000)⟩⟩, ⟨.polynomial 18, [14, 146], ⟨areaIndex (2,4,8), true, (31549/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [146, 169, 180, 191, 189, 178, 10], ⟨areaIndex (3,5,6), true, (312633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [146, 21, 186, 189, 184, 11, 160], ⟨areaIndex (5,6,7), true, (108043/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,6,7), true, (108043/1000000)⟩, ⟨areaIndex (3,5,6), true, (312633/1000000)⟩, ⟨areaIndex (2,4,8), true, (31549/250000)⟩, ⟨areaIndex (5,1,6), true, (67393/200000)⟩, ⟨areaIndex (4,1,6), true, (342301/1000000)⟩, ⟨areaIndex (2,1,7), true, (59899/200000)⟩, ⟨areaIndex (0,4,1), true, (390089/1000000)⟩, ⟨areaIndex (2,5,7), true, (177161/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [146, 1, 78, 190, 17, 165, 160], ⟨areaIndex (4,6,8), true, (195339/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [142, 27, 12, 186, 20, 178, 177], ⟨areaIndex (2,4,7), true, (277599/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [143, 28, 13, 187, 189, 107, 6], ⟨areaIndex (4,6,7), true, (68263/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [143, 12, 184, 187, 198, 19, 181], ⟨areaIndex (2,3,6), true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [142, 162, 9, 2, 181, 141], ⟨areaIndex (2,5,7), false, (80671/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [143, 163, 10, 3, 183, 170, 18], ⟨areaIndex (3,7,8), true, (26207/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [144, 164, 11, 4, 180, 168], ⟨areaIndex (5,1,7), true, (57919/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [144, 10, 180, 30, 145, 169], ⟨areaIndex (4,1,6), false, (585171/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,1,6), false, (585171/1000000)⟩, ⟨areaIndex (5,1,7), true, (57919/500000)⟩, ⟨areaIndex (3,7,8), true, (26207/250000)⟩, ⟨areaIndex (2,5,7), false, (80671/200000)⟩, ⟨areaIndex (2,3,6), true, (119203/1000000)⟩, ⟨areaIndex (4,6,7), true, (68263/500000)⟩, ⟨areaIndex (2,4,7), true, (277599/1000000)⟩, ⟨areaIndex (4,6,8), true, (195339/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [142, 18, 179, 181, 184, 6], ⟨areaIndex (2,4,6), true, (190633/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [143, 19, 180, 182, 183, 16], ⟨areaIndex (2,5,6), true, (170927/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [144, 20, 181, 183, 24, 178, 176], ⟨areaIndex (3,4,6), true, (212123/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [145, 21, 182, 184, 189, 24, 5], ⟨areaIndex (3,6,8), true, (12831/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 22, 9, 170, 171, 168, 27], ⟨areaIndex (5,7,9), true, (5237/40000)⟩⟩, ⟨.polynomial 19, [206, 200, 4], ⟨areaIndex (0,2,4), true, (376633/1000000)⟩⟩, ⟨.polynomial 22, [201, 195, 13], ⟨areaIndex (0,4,8), true, (381339/1000000)⟩⟩, ⟨.polynomial 23, [11, 188, 178], ⟨areaIndex (2,3,1), true, (305203/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,1), true, (305203/1000000)⟩, ⟨areaIndex (0,4,8), true, (381339/1000000)⟩, ⟨areaIndex (0,2,4), true, (376633/1000000)⟩, ⟨areaIndex (5,7,9), true, (5237/40000)⟩, ⟨areaIndex (3,6,8), true, (12831/125000)⟩, ⟨areaIndex (3,4,6), true, (212123/1000000)⟩, ⟨areaIndex (2,5,6), true, (170927/1000000)⟩, ⟨areaIndex (2,4,6), true, (190633/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [16, 3, 166], ⟨areaIndex (5,6,9), true, (5187/15625)⟩⟩, ⟨.polynomial 25, [1, 19, 195, 193, 150], ⟨areaIndex (2,3,4), true, (6179/50000)⟩⟩, ⟨.polynomial 26, [182, 6, 143, 181, 122], ⟨areaIndex (3,1,8), true, (130463/1000000)⟩⟩, ⟨.polynomial 5, [210, 12, 204, 183, 160], ⟨areaIndex (3,5,7), true, (56747/250000)⟩⟩, ⟨.polynomial 7, [212, 13, 205, 25, 15], ⟨areaIndex (0,1,7), true, (74589/500000)⟩⟩, ⟨.polynomial 27, [194, 29, 192, 27, 26, 208, 170], ⟨areaIndex (1,6,7), true, (57133/500000)⟩⟩, ⟨.polynomial 28, [185, 7, 10, 28, 3, 209, 169], ⟨areaIndex (1,6,8), true, (21223/200000)⟩⟩, ⟨.polynomial 10, [211, 28, 184, 217, 208, 199, 160], ⟨areaIndex (0,4,7), true, (150377/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,7), true, (150377/1000000)⟩, ⟨areaIndex (1,6,8), true, (21223/200000)⟩, ⟨areaIndex (1,6,7), true, (57133/500000)⟩, ⟨areaIndex (0,1,7), true, (74589/500000)⟩, ⟨areaIndex (3,5,7), true, (56747/250000)⟩, ⟨areaIndex (3,1,8), true, (130463/1000000)⟩, ⟨areaIndex (2,3,4), true, (6179/50000)⟩, ⟨areaIndex (5,6,9), true, (5187/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [0, 3, 182], ⟨areaIndex (0,4,1), true, (78511/200000)⟩⟩, ⟨.polynomial 31, [198, 196, 3], ⟨areaIndex (2,1,7), true, (150133/500000)⟩⟩, ⟨.polynomial 17, [184, 23, 4], ⟨areaIndex (4,1,6), true, (21487/62500)⟩⟩, ⟨.polynomial 32, [20, 27, 5], ⟨areaIndex (5,1,6), true, (338147/1000000)⟩⟩, ⟨.polynomial 18, [13, 177], ⟨areaIndex (2,4,8), true, (126667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [177, 200, 211, 222, 220, 209, 9], ⟨areaIndex (3,5,6), true, (3909/12500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [177, 19, 217, 220, 215, 10, 191], ⟨areaIndex (5,6,7), true, (108087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [177, 1, 109, 221, 16, 196, 191], ⟨areaIndex (4,6,8), true, (1567/8000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,8), true, (1567/8000)⟩, ⟨areaIndex (5,6,7), true, (108087/1000000)⟩, ⟨areaIndex (3,5,6), true, (3909/12500)⟩, ⟨areaIndex (2,4,8), true, (126667/1000000)⟩, ⟨areaIndex (5,1,6), true, (338147/1000000)⟩, ⟨areaIndex (4,1,6), true, (21487/62500)⟩, ⟨areaIndex (2,1,7), true, (150133/500000)⟩, ⟨areaIndex (0,4,1), true, (78511/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [173, 25, 11, 217, 18, 209, 208], ⟨areaIndex (2,4,7), true, (6943/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [174, 26, 12, 218, 220, 138, 6], ⟨areaIndex (4,6,7), true, (68423/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [174, 11, 215, 218, 229, 18, 212], ⟨areaIndex (2,3,6), true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [173, 193, 9, 2, 212, 172], ⟨areaIndex (2,5,7), false, (16099/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [174, 194, 10, 3, 214, 201, 17], ⟨areaIndex (3,7,8), true, (10487/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [175, 195, 11, 4, 211, 199], ⟨areaIndex (5,1,7), true, (57973/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [175, 10, 211, 28, 176, 200], ⟨areaIndex (4,1,6), false, (585169/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [173, 17, 210, 212, 215, 6], ⟨areaIndex (2,4,6), true, (190657/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,6), true, (190657/1000000)⟩, ⟨areaIndex (4,1,6), false, (585169/1000000)⟩, ⟨areaIndex (5,1,7), true, (57973/500000)⟩, ⟨areaIndex (3,7,8), true, (10487/100000)⟩, ⟨areaIndex (2,5,7), false, (16099/40000)⟩, ⟨areaIndex (2,3,6), true, (14901/125000)⟩, ⟨areaIndex (4,6,7), true, (68423/500000)⟩, ⟨areaIndex (2,4,7), true, (6943/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [174, 18, 211, 213, 22, 208, 206], ⟨areaIndex (3,4,6), true, (42483/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [175, 19, 212, 214, 219, 22, 4], ⟨areaIndex (3,6,8), true, (102679/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 20, 8, 200, 201, 198, 25], ⟨areaIndex (5,7,9), true, (65489/500000)⟩⟩, ⟨.polynomial 19, [236, 230, 3], ⟨areaIndex (0,2,4), true, (376657/1000000)⟩⟩, ⟨.polynomial 22, [231, 225, 12], ⟨areaIndex (0,4,8), true, (611/1600)⟩⟩, ⟨.polynomial 23, [10, 218, 208], ⟨areaIndex (2,3,1), true, (38151/125000)⟩⟩, ⟨.polynomial 24, [15, 3, 196], ⟨areaIndex (5,6,9), true, (66413/200000)⟩⟩, ⟨.polynomial 25, [1, 18, 225, 223, 180], ⟨areaIndex (2,3,4), true, (123753/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,4), true, (123753/1000000)⟩, ⟨areaIndex (5,6,9), true, (66413/200000)⟩, ⟨areaIndex (2,3,1), true, (38151/125000)⟩, ⟨areaIndex (0,4,8), true, (611/1600)⟩, ⟨areaIndex (0,2,4), true, (376657/1000000)⟩, ⟨areaIndex (5,7,9), true, (65489/500000)⟩, ⟨areaIndex (3,6,8), true, (102679/1000000)⟩, ⟨areaIndex (3,4,6), true, (42483/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [212, 6, 173, 211, 152], ⟨areaIndex (3,1,8), true, (130499/1000000)⟩⟩, ⟨.polynomial 5, [240, 11, 234, 213, 190], ⟨areaIndex (3,5,7), true, (113553/500000)⟩⟩, ⟨.polynomial 7, [242, 12, 235, 24, 14], ⟨areaIndex (0,1,7), true, (149757/1000000)⟩⟩, ⟨.polynomial 27, [224, 27, 222, 26, 25, 238, 200], ⟨areaIndex (1,6,7), true, (5739/50000)⟩⟩, ⟨.polynomial 28, [215, 7, 10, 27, 3, 239, 199], ⟨areaIndex (1,6,8), true, (106501/1000000)⟩⟩, ⟨.polynomial 10, [241, 27, 214, 247, 238, 229, 190], ⟨areaIndex (0,4,7), true, (75269/500000)⟩⟩, ⟨.polynomial 30, [0, 3, 212], ⟨areaIndex (0,4,1), true, (78659/200000)⟩⟩, ⟨.polynomial 31, [228, 226, 3], ⟨areaIndex (2,1,7), true, (15039/50000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,1,7), true, (15039/50000)⟩, ⟨areaIndex (0,4,1), true, (78659/200000)⟩, ⟨areaIndex (0,4,7), true, (75269/500000)⟩, ⟨areaIndex (1,6,8), true, (106501/1000000)⟩, ⟨areaIndex (1,6,7), true, (5739/50000)⟩, ⟨areaIndex (0,1,7), true, (149757/1000000)⟩, ⟨areaIndex (3,5,7), true, (113553/500000)⟩, ⟨areaIndex (3,1,8), true, (130499/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [214, 22, 4], ⟨areaIndex (4,1,6), true, (172313/500000)⟩⟩, ⟨.polynomial 18, [12, 206], ⟨areaIndex (2,4,8), true, (25369/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [206, 229, 240, 251, 249, 238, 8], ⟨areaIndex (3,5,6), true, (62549/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [206, 18, 246, 249, 244, 9, 220], ⟨areaIndex (5,6,7), true, (108101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [206, 1, 138, 250, 15, 225, 220], ⟨areaIndex (4,6,8), true, (98037/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [202, 23, 10, 246, 17, 238, 237], ⟨areaIndex (2,4,7), true, (277759/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [203, 24, 11, 247, 249, 167, 5], ⟨areaIndex (4,6,7), true, (136997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [203, 10, 244, 247, 258, 17, 241], ⟨areaIndex (2,3,6), true, (119209/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,6), true, (119209/1000000)⟩, ⟨areaIndex (4,6,7), true, (136997/1000000)⟩, ⟨areaIndex (2,4,7), true, (277759/1000000)⟩, ⟨areaIndex (4,6,8), true, (98037/500000)⟩, ⟨areaIndex (5,6,7), true, (108101/1000000)⟩, ⟨areaIndex (3,5,6), true, (62549/200000)⟩, ⟨areaIndex (2,4,8), true, (25369/200000)⟩, ⟨areaIndex (4,1,6), true, (172313/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [202, 222, 8, 2, 241, 201], ⟨areaIndex (2,5,7), false, (12559/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [203, 223, 9, 3, 239, 227], ⟨areaIndex (5,1,7), true, (116019/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [200, 14, 237, 239, 242, 4], ⟨areaIndex (2,4,6), true, (38133/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [201, 15, 238, 240, 19, 235, 233], ⟨areaIndex (3,4,6), true, (5313/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [29, 16, 5, 226, 227, 224, 21], ⟨areaIndex (5,7,9), true, (65497/500000)⟩⟩, ⟨.polynomial 19, [262, 256, 2], ⟨areaIndex (0,2,4), true, (75333/200000)⟩⟩, ⟨.polynomial 22, [257, 251, 9], ⟨areaIndex (0,4,8), true, (191037/500000)⟩⟩, ⟨.polynomial 23, [7, 244, 234], ⟨areaIndex (2,3,1), true, (305209/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,1), true, (305209/1000000)⟩, ⟨areaIndex (0,4,8), true, (191037/500000)⟩, ⟨areaIndex (0,2,4), true, (75333/200000)⟩, ⟨areaIndex (5,7,9), true, (65497/500000)⟩, ⟨areaIndex (3,4,6), true, (5313/25000)⟩, ⟨areaIndex (2,4,6), true, (38133/200000)⟩, ⟨areaIndex (5,1,7), true, (116019/1000000)⟩, ⟨areaIndex (2,5,7), false, (12559/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [12, 3, 222], ⟨areaIndex (5,6,9), true, (66419/200000)⟩⟩, ⟨.polynomial 25, [1, 15, 251, 249, 206], ⟨areaIndex (2,3,4), true, (123819/1000000)⟩⟩, ⟨.polynomial 5, [265, 8, 259, 238, 215], ⟨areaIndex (3,5,7), true, (45437/200000)⟩⟩, ⟨.polynomial 7, [267, 9, 260, 19, 10], ⟨areaIndex (0,1,7), true, (30029/200000)⟩⟩, ⟨.polynomial 27, [249, 22, 247, 21, 20, 263, 225], ⟨areaIndex (1,6,7), true, (114973/1000000)⟩⟩, ⟨.polynomial 10, [265, 21, 238, 271, 262, 253, 214], ⟨areaIndex (0,4,7), true, (30129/200000)⟩⟩, ⟨.polynomial 30, [0, 2, 236], ⟨areaIndex (0,4,1), true, (39379/100000)⟩⟩, ⟨.polynomial 31, [252, 250, 2], ⟨areaIndex (2,1,7), true, (300973/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,1,7), true, (300973/1000000)⟩, ⟨areaIndex (0,4,1), true, (39379/100000)⟩, ⟨areaIndex (0,4,7), true, (30129/200000)⟩, ⟨areaIndex (1,6,7), true, (114973/1000000)⟩, ⟨areaIndex (0,1,7), true, (30029/200000)⟩, ⟨areaIndex (3,5,7), true, (45437/200000)⟩, ⟨areaIndex (2,3,4), true, (123819/1000000)⟩, ⟨areaIndex (5,6,9), true, (66419/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [238, 17, 3], ⟨areaIndex (4,1,6), true, (34497/100000)⟩⟩, ⟨.polynomial 18, [10, 230], ⟨areaIndex (2,4,8), true, (1983/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [230, 253, 264, 275, 273, 262, 7], ⟨areaIndex (3,5,6), true, (312763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [230, 15, 270, 273, 268, 8, 244], ⟨areaIndex (5,6,7), true, (10811/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [230, 1, 162, 274, 13, 249, 244], ⟨areaIndex (4,6,8), true, (196151/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [226, 19, 9, 270, 15, 262, 261], ⟨areaIndex (2,4,7), true, (34723/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [227, 20, 10, 271, 273, 191, 5], ⟨areaIndex (4,6,7), true, (137067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [225, 245, 7, 1, 264, 224], ⟨areaIndex (2,5,7), false, (100417/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,7), false, (100417/250000)⟩, ⟨areaIndex (4,6,7), true, (137067/1000000)⟩, ⟨areaIndex (2,4,7), true, (34723/125000)⟩, ⟨areaIndex (4,6,8), true, (196151/1000000)⟩, ⟨areaIndex (5,6,7), true, (10811/100000)⟩, ⟨areaIndex (3,5,6), true, (312763/1000000)⟩, ⟨areaIndex (2,4,8), true, (1983/15625)⟩, ⟨areaIndex (4,1,6), true, (34497/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [226, 246, 8, 2, 262, 250], ⟨areaIndex (5,1,7), true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [223, 12, 260, 262, 265, 3], ⟨areaIndex (2,4,6), true, (19067/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [224, 13, 261, 263, 16, 258, 256], ⟨areaIndex (3,4,6), true, (2657/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [52, 14, 4, 249, 250, 247, 18], ⟨areaIndex (5,7,9), true, (65499/500000)⟩⟩, ⟨.polynomial 19, [285, 279, 2], ⟨areaIndex (0,2,4), true, (37667/100000)⟩⟩, ⟨.polynomial 22, [280, 274, 8], ⟨areaIndex (0,4,8), true, (382151/1000000)⟩⟩, ⟨.polynomial 24, [10, 2, 244], ⟨areaIndex (5,6,9), true, (83027/250000)⟩⟩, ⟨.polynomial 25, [23, 13, 273, 271, 228], ⟨areaIndex (2,3,4), true, (123843/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,4), true, (123843/1000000)⟩, ⟨areaIndex (5,6,9), true, (83027/250000)⟩, ⟨areaIndex (0,4,8), true, (382151/1000000)⟩, ⟨areaIndex (0,2,4), true, (37667/100000)⟩, ⟨areaIndex (5,7,9), true, (65499/500000)⟩, ⟨areaIndex (3,4,6), true, (2657/12500)⟩, ⟨areaIndex (2,4,6), true, (19067/100000)⟩, ⟨areaIndex (5,1,7), true, (58023/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [287, 7, 281, 260, 237], ⟨areaIndex (3,5,7), true, (113607/500000)⟩⟩, ⟨.polynomial 7, [289, 8, 282, 17, 9], ⟨areaIndex (0,1,7), true, (150291/1000000)⟩⟩, ⟨.polynomial 27, [271, 20, 269, 19, 18, 285, 247], ⟨areaIndex (1,6,7), true, (115081/1000000)⟩⟩, ⟨.polynomial 10, [287, 19, 260, 293, 284, 275, 236], ⟨areaIndex (0,4,7), true, (75343/500000)⟩⟩, ⟨.polynomial 30, [0, 2, 258], ⟨areaIndex (0,4,1), true, (393977/1000000)⟩⟩, ⟨.polynomial 31, [274, 272, 2], ⟨areaIndex (2,1,7), true, (301081/1000000)⟩⟩, ⟨.polynomial 17, [260, 15, 3], ⟨areaIndex (4,1,6), true, (86287/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [251, 274, 285, 296, 294, 283, 6], ⟨areaIndex (3,5,6), true, (312769/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,6), true, (312769/1000000)⟩, ⟨areaIndex (4,1,6), true, (86287/250000)⟩, ⟨areaIndex (2,1,7), true, (301081/1000000)⟩, ⟨areaIndex (0,4,1), true, (393977/1000000)⟩, ⟨areaIndex (0,4,7), true, (75343/500000)⟩, ⟨areaIndex (1,6,7), true, (115081/1000000)⟩, ⟨areaIndex (0,1,7), true, (150291/1000000)⟩, ⟨areaIndex (3,5,7), true, (113607/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [251, 13, 291, 294, 289, 7, 265], ⟨areaIndex (5,6,7), true, (108113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [251, 1, 183, 295, 11, 270, 265], ⟨areaIndex (4,6,8), true, (9809/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [247, 17, 8, 291, 13, 283, 282], ⟨areaIndex (2,4,7), true, (277793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [248, 18, 9, 292, 294, 212, 4], ⟨areaIndex (4,6,7), true, (137101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [246, 266, 6, 1, 285, 245], ⟨areaIndex (2,5,7), false, (80309/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [247, 267, 7, 2, 283, 271], ⟨areaIndex (5,1,7), true, (116061/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [244, 11, 281, 283, 286, 3], ⟨areaIndex (2,4,6), true, (190671/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [245, 12, 282, 284, 15, 279, 277], ⟨areaIndex (3,4,6), true, (8503/40000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,6), true, (8503/40000)⟩, ⟨areaIndex (2,4,6), true, (190671/1000000)⟩, ⟨areaIndex (5,1,7), true, (116061/1000000)⟩, ⟨areaIndex (2,5,7), false, (80309/200000)⟩, ⟨areaIndex (4,6,7), true, (137101/1000000)⟩, ⟨areaIndex (2,4,7), true, (277793/1000000)⟩, ⟨areaIndex (4,6,8), true, (9809/50000)⟩, ⟨areaIndex (5,6,7), true, (108113/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [73, 13, 4, 270, 271, 268, 17], ⟨areaIndex (5,7,9), true, (131001/1000000)⟩⟩, ⟨.polynomial 19, [306, 300, 2], ⟨areaIndex (0,2,4), true, (376671/1000000)⟩⟩, ⟨.polynomial 22, [301, 295, 8], ⟨areaIndex (0,4,8), true, (19109/50000)⟩⟩, ⟨.polynomial 24, [10, 2, 265], ⟨areaIndex (5,6,9), true, (166057/500000)⟩⟩, ⟨.polynomial 5, [307, 6, 301, 280, 257], ⟨areaIndex (3,5,7), true, (227231/1000000)⟩⟩, ⟨.polynomial 7, [309, 7, 302, 15, 8], ⟨areaIndex (0,1,7), true, (150373/1000000)⟩⟩, ⟨.polynomial 27, [291, 18, 289, 17, 16, 305, 267], ⟨areaIndex (1,6,7), true, (115127/1000000)⟩⟩, ⟨.polynomial 10, [307, 17, 280, 313, 304, 295, 256], ⟨areaIndex (0,4,7), true, (37677/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,4,7), true, (37677/250000)⟩, ⟨areaIndex (1,6,7), true, (115127/1000000)⟩, ⟨areaIndex (0,1,7), true, (150373/1000000)⟩, ⟨areaIndex (3,5,7), true, (227231/1000000)⟩, ⟨areaIndex (5,6,9), true, (166057/500000)⟩, ⟨areaIndex (0,4,8), true, (19109/50000)⟩, ⟨areaIndex (0,2,4), true, (376671/1000000)⟩, ⟨areaIndex (5,7,9), true, (131001/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 30, [0, 2, 278], ⟨areaIndex (0,4,1), true, (394081/1000000)⟩⟩, ⟨.polynomial 31, [294, 292, 2], ⟨areaIndex (2,1,7), true, (301127/1000000)⟩⟩, ⟨.polynomial 17, [280, 14, 3], ⟨areaIndex (4,1,6), true, (86307/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [271, 294, 305, 316, 314, 303, 6], ⟨areaIndex (3,5,6), true, (312773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [271, 12, 311, 314, 309, 7, 285], ⟨areaIndex (5,6,7), true, (21623/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [271, 1, 203, 315, 10, 290, 285], ⟨areaIndex (4,6,8), true, (6131/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [267, 16, 8, 311, 12, 303, 302], ⟨areaIndex (2,4,7), true, (138899/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [268, 17, 9, 312, 314, 232, 4], ⟨areaIndex (4,6,7), true, (137117/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,6,7), true, (137117/1000000)⟩, ⟨areaIndex (2,4,7), true, (138899/500000)⟩, ⟨areaIndex (4,6,8), true, (6131/31250)⟩, ⟨areaIndex (5,6,7), true, (21623/200000)⟩, ⟨areaIndex (3,5,6), true, (312773/1000000)⟩, ⟨areaIndex (4,1,6), true, (86307/250000)⟩, ⟨areaIndex (2,1,7), true, (301127/1000000)⟩, ⟨areaIndex (0,4,1), true, (394081/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [266, 286, 6, 1, 305, 265], ⟨areaIndex (2,5,7), false, (401493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [267, 287, 7, 2, 303, 291], ⟨areaIndex (5,1,7), true, (29017/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [264, 11, 301, 303, 306, 3], ⟨areaIndex (2,4,6), true, (11917/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [92, 12, 3, 289, 290, 287, 15], ⟨areaIndex (5,7,9), true, (65501/500000)⟩⟩, ⟨.polynomial 19, [325, 319, 1], ⟨areaIndex (0,2,4), true, (11771/31250)⟩⟩, ⟨.polynomial 22, [320, 314, 7], ⟨areaIndex (0,4,8), true, (23887/62500)⟩⟩, ⟨.polynomial 24, [9, 2, 284], ⟨areaIndex (5,6,9), true, (332117/1000000)⟩⟩, ⟨.polynomial 7, [327, 5, 320, 13, 6], ⟨areaIndex (0,1,7), true, (18801/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,1,7), true, (18801/125000)⟩, ⟨areaIndex (5,6,9), true, (332117/1000000)⟩, ⟨areaIndex (0,4,8), true, (23887/62500)⟩, ⟨areaIndex (0,2,4), true, (11771/31250)⟩, ⟨areaIndex (5,7,9), true, (65501/500000)⟩, ⟨areaIndex (2,4,6), true, (11917/62500)⟩, ⟨areaIndex (5,1,7), true, (29017/250000)⟩, ⟨areaIndex (2,5,7), false, (401493/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [309, 16, 307, 15, 14, 323, 285], ⟨areaIndex (1,6,7), true, (2303/20000)⟩⟩, ⟨.polynomial 16, [322, 1, 7], ⟨areaIndex (0,5,1), true, (89869/250000)⟩⟩, ⟨.polynomial 31, [311, 309, 1], ⟨areaIndex (2,1,7), true, (6023/20000)⟩⟩, ⟨.polynomial 17, [297, 11, 2], ⟨areaIndex (4,1,6), true, (345267/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (0,3,1), true, (89869/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [282, 11, 5, 326, 8, 318, 317], ⟨areaIndex (2,4,7), true, (1389/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,5, true⟩, [280, 300, 3, 0, 281, 311, 274], ⟨areaIndex (3,5,7), false, (103961/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,5,7), false, (103961/200000)⟩, ⟨areaIndex (2,4,7), true, (1389/5000)⟩, ⟨areaIndex (0,3,1), true, (89869/250000)⟩, ⟨areaIndex (4,1,6), true, (345267/1000000)⟩, ⟨areaIndex (2,1,7), true, (6023/20000)⟩, ⟨areaIndex (0,5,1), true, (89869/250000)⟩, ⟨areaIndex (1,6,7), true, (2303/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-89869/250000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-23887/62500),[])]
def factor2 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-332117/1000000),[])]
def factor3 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-345267/1000000),[])]
namespace CoordinateRelation5
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation5
def factor5 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation6
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (323761/250000)
end CoordinateRelation6
def factor6 : Polynomial := [((-775239/1000000),[2]), ((775239/1000000),[1]), ((323761/250000),[2, 9]), ((-323761/250000),[1, 9])]
def factor7 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (89869/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((89869/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (23887/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((23887/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (332117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((332117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (345267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((345267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation5.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation5.rel.index facts true).getD [] = (CoordinateRelation5.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.rel.terms) hs (by decide +kernel) hr
    unfold factor5
    norm_num [CoordinateRelation5.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (103961/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((103961/200000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor6
    norm_num [CoordinateRelation6.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(465099/1000000)), ((31/251),(528279/1000000)), ((717351/1000000),(220/251)), ((505697/1000000),(220/251)), ((717351/1000000),(220/251)), ((106727/200000),(220/251)), ((30951/200000),(213471/500000)), ((43301/200000),(132807/250000)), ((347863/1000000),(110777/200000)), ((598619/1000000),(156699/200000)), ((863283/1000000),1), ((31/251),(494303/1000000)), ((31/251),(452603/1000000)), ((71603/100000),1)]

def box0 : Box := [((31/251),(93273/200000)), ((31/251),(528279/1000000)), ((717351/1000000),(220/251)), ((505697/1000000),(220/251)), ((717351/1000000),(220/251)), ((106727/200000),(220/251)), ((38517/250000),(427101/1000000)), ((43301/200000),(132807/250000)), ((347863/1000000),(110777/200000)), ((595521/1000000),(156699/200000)), ((863283/1000000),1), ((31/251),(494303/1000000)), ((31/251),(452603/1000000)), ((715339/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(93273/200000)⟩, ⟨0,5,true,(106727/200000)⟩, ⟨1,3,true,(505697/1000000)⟩, ⟨1,11,false,(494303/1000000)⟩, ⟨2,12,false,(452603/1000000)⟩, ⟨3,13,true,(715339/1000000)⟩, ⟨4,7,false,(132807/250000)⟩, ⟨5,8,true,(347863/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,9,true,(598619/1000000)⟩, ⟨3,13,true,(71603/100000)⟩, ⟨7,6,false,(213471/500000)⟩, ⟨8,6,true,(30951/200000)⟩, ⟨9,0,false,(465099/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hbox hs hstate33


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.BoundsRppmmm
