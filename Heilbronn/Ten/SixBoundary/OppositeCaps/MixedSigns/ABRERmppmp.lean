module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rmppmp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (5,7,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,0) true, Bracket.fact (5,6,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,9) false, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb1 := (Bracket.fact (6,0,9) false) :: tb0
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
  have hf3 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb4 := (Bracket.fact (7,0,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb5 := (Bracket.fact (6,9,3) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb6 := (Bracket.fact (6,9,4) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,7,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb7 := (Bracket.fact (7,9,4) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb8 := (Bracket.fact (3,6,5) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb9 := (Bracket.fact (7,2,1) false) :: tb8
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
  have hf10 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,5,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb11 := (Bracket.fact (5,6,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,0) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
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
  have hf14 : SFact.Holds W (Bracket.fact (5,7,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 7) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (5,7,0) false
    exact h
  let tb15 := (Bracket.fact (5,7,0) false) :: tb14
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
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,4,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (105001787101/607420000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (0,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (4,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (9,5,4,3,2) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 2 false (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 64, 39], ⟨areaIndex (0,5,6), false, (63/125)⟩⟩, ⟨.polynomial 1, [67, 61, 65, 62, 16], ⟨areaIndex (0,5,6), true, (75469/500000)⟩⟩, ⟨.polynomial 2, [63, 57, 62, 59, 1], ⟨areaIndex (0,3,1), true, (3819/40000)⟩⟩, ⟨.polynomial 3, [64, 54, 63, 59, 2], ⟨areaIndex (0,3,9), true, (3819/40000)⟩⟩, ⟨.polynomial 4, [52, 31, 50, 34, 13], ⟨areaIndex (3,1,8), true, (99119/1000000)⟩⟩, ⟨.polynomial 5, [48, 1, 37, 67, 46, 65, 20], ⟨areaIndex (4,6,9), true, (70111/500000)⟩⟩, ⟨.polynomial 6, [46, 66, 43, 67, 45, 3, 21], ⟨areaIndex (5,1,6), true, (6857/40000)⟩⟩, ⟨.polynomial 7, [23, 74, 42, 68, 45, 4, 10], ⟨areaIndex (0,3,9), true, (109677/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,9), true, (109677/1000000)⟩, ⟨areaIndex (5,1,6), true, (6857/40000)⟩, ⟨areaIndex (4,6,9), true, (70111/500000)⟩, ⟨areaIndex (3,1,8), true, (99119/1000000)⟩, ⟨areaIndex (0,3,9), true, (3819/40000)⟩, ⟨areaIndex (0,3,1), true, (3819/40000)⟩, ⟨areaIndex (0,5,6), true, (75469/500000)⟩, ⟨areaIndex (0,5,6), false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 0, 40, 69, 46, 68, 23], ⟨areaIndex (5,6,9), true, (174473/1000000)⟩⟩, ⟨.polynomial 9, [46, 68, 43, 6, 45, 69, 24], ⟨areaIndex (1,6,7), true, (10031/100000)⟩⟩, ⟨.polynomial 10, [44, 2, 41, 70, 42, 69, 25], ⟨areaIndex (6,7,9), true, (103357/1000000)⟩⟩, ⟨.polynomial 11, [60, 66, 41, 75, 55, 71, 18], ⟨areaIndex (0,4,6), true, (39731/250000)⟩⟩, ⟨.polynomial 12, [9, 55, 67, 61, 72, 56, 26], ⟨areaIndex (3,1,6), true, (26919/250000)⟩⟩, ⟨.polynomial 13, [80, 33, 74, 55, 79, 41, 21], ⟨areaIndex (0,4,7), true, (15167/125000)⟩⟩, ⟨.polynomial 14, [39, 56, 54, 42, 62, 34, 22], ⟨areaIndex (4,1,7), true, (15167/125000)⟩⟩, ⟨.polynomial 15, [79, 13, 54], ⟨areaIndex (0,2,5), true, (168469/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,2,5), true, (168469/500000)⟩, ⟨areaIndex (4,1,7), true, (15167/125000)⟩, ⟨areaIndex (0,4,7), true, (15167/125000)⟩, ⟨areaIndex (3,1,6), true, (26919/250000)⟩, ⟨areaIndex (0,4,6), true, (39731/250000)⟩, ⟨areaIndex (6,7,9), true, (103357/1000000)⟩, ⟨areaIndex (1,6,7), true, (10031/100000)⟩, ⟨areaIndex (5,6,9), true, (174473/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 53, 3], ⟨areaIndex (2,3,1), true, (73419/250000)⟩⟩, ⟨.polynomial 17, [60, 49, 11], ⟨areaIndex (2,4,9), true, (163111/500000)⟩⟩, ⟨.polynomial 18, [57, 55, 11], ⟨areaIndex (2,5,1), true, (14297/40000)⟩⟩, ⟨.polynomial 19, [58, 51, 10], ⟨areaIndex (2,5,9), true, (360473/1000000)⟩⟩, ⟨.polynomial 20, [57, 54, 10], ⟨areaIndex (2,1,7), true, (28631/100000)⟩⟩, ⟨.polynomial 21, [55, 53, 10], ⟨areaIndex (2,7,9), true, (289357/1000000)⟩⟩, ⟨.polynomial 22, [67, 37], ⟨areaIndex (0,3,9), true, (80399/500000)⟩⟩, ⟨.polynomial 23, [86, 38], ⟨areaIndex (0,3,7), true, (80399/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,7), true, (80399/500000)⟩, ⟨areaIndex (0,3,9), true, (80399/500000)⟩, ⟨areaIndex (2,7,9), true, (289357/1000000)⟩, ⟨areaIndex (2,1,7), true, (28631/100000)⟩, ⟨areaIndex (2,5,9), true, (360473/1000000)⟩, ⟨areaIndex (2,5,1), true, (14297/40000)⟩, ⟨areaIndex (2,4,9), true, (163111/500000)⟩, ⟨areaIndex (2,3,1), true, (73419/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 38], ⟨areaIndex (0,4,9), true, (106189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [40, 72, 85, 89, 9, 86], ⟨areaIndex (0,5,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, true⟩, [41, 73, 86, 90, 37, 35], ⟨areaIndex (3,4,6), false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [42, 74, 87, 91, 4, 72], ⟨areaIndex (3,6,9), true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [43, 75, 88, 92, 3, 10, 54], ⟨areaIndex (4,6,9), true, (16771/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [44, 76, 89, 93, 86, 10, 54], ⟨areaIndex (5,1,6), true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [45, 77, 90, 94, 84, 9, 54], ⟨areaIndex (1,6,7), true, (1681/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [44, 70, 5, 95, 17, 73, 51], ⟨areaIndex (4,6,7), true, (96819/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,7), true, (96819/1000000)⟩, ⟨areaIndex (1,6,7), true, (1681/12500)⟩, ⟨areaIndex (5,1,6), true, (44171/200000)⟩, ⟨areaIndex (4,6,9), true, (16771/100000)⟩, ⟨areaIndex (3,6,9), true, (94371/1000000)⟩, ⟨areaIndex (3,4,6), false, (124149/200000)⟩, ⟨areaIndex (0,5,6), true, (163371/1000000)⟩, ⟨areaIndex (0,4,9), true, (106189/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,8, false⟩, [44, 65, 84, 96, 42, 36], ⟨areaIndex (4,6,8), false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [43, 50, 83, 19, 100, 82, 79], ⟨areaIndex (2,3,7), true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [44, 51, 84, 20, 94, 63, 57], ⟨areaIndex (3,6,7), true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 2,1, false⟩, [44, 63, 77, 1, 42, 40], ⟨areaIndex (2,1,7), false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 8, 68, 83, 101, 33, 89], ⟨areaIndex (0,1,6), true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [39, 28, 69, 76, 42, 58, 55], ⟨areaIndex (4,1,6), false, (316623/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [2, 7, 72, 75, 84, 33, 60], ⟨areaIndex (3,6,8), true, (93787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [40, 24, 63, 67, 99, 27, 2], ⟨areaIndex (0,6,7), true, (100027/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,6,7), true, (100027/1000000)⟩, ⟨areaIndex (3,6,8), true, (93787/1000000)⟩, ⟨areaIndex (4,1,6), false, (316623/500000)⟩, ⟨areaIndex (0,1,6), true, (18661/200000)⟩, ⟨areaIndex (2,1,7), false, (722479/1000000)⟩, ⟨areaIndex (3,6,7), true, (28993/250000)⟩, ⟨areaIndex (2,3,7), true, (2171/15625)⟩, ⟨areaIndex (4,6,8), false, (308149/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [13, 8, 5, 68, 37, 98, 3], ⟨areaIndex (0,1,7), true, (93431/1000000)⟩⟩, ⟨.polynomial 0, [105, 15, 80], ⟨areaIndex (0,2,5), true, (349371/1000000)⟩⟩, ⟨.polynomial 25, [106, 2, 76], ⟨areaIndex (0,2,7), true, (286027/1000000)⟩⟩, ⟨.polynomial 26, [19, 29, 71], ⟨areaIndex (0,3,4), true, (187567/500000)⟩⟩, ⟨.polynomial 27, [10, 86, 72], ⟨areaIndex (2,3,4), true, (20309/62500)⟩⟩, ⟨.polynomial 28, [88, 77, 16], ⟨areaIndex (2,4,9), true, (35371/100000)⟩⟩, ⟨.polynomial 29, [85, 83, 16], ⟨areaIndex (2,5,1), true, (81371/200000)⟩⟩, ⟨.polynomial 30, [84, 81, 16], ⟨areaIndex (2,1,7), true, (2003/6250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,1,7), true, (2003/6250)⟩, ⟨areaIndex (2,5,1), true, (81371/200000)⟩, ⟨areaIndex (2,4,9), true, (35371/100000)⟩, ⟨areaIndex (2,3,4), true, (20309/62500)⟩, ⟨areaIndex (0,3,4), true, (187567/500000)⟩, ⟨areaIndex (0,2,7), true, (286027/1000000)⟩, ⟨areaIndex (0,2,5), true, (349371/1000000)⟩, ⟨areaIndex (0,1,7), true, (93431/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [76, 13, 16], ⟨areaIndex (3,4,6), true, (305791/1000000)⟩⟩, ⟨.polynomial 1, [7, 109, 113, 110, 64], ⟨areaIndex (0,5,6), true, (166039/1000000)⟩⟩, ⟨.polynomial 2, [111, 13, 110, 107, 49], ⟨areaIndex (0,3,1), true, (23933/250000)⟩⟩, ⟨.polynomial 4, [34, 78, 97, 81, 60], ⟨areaIndex (3,1,8), true, (101187/1000000)⟩⟩, ⟨.polynomial 5, [95, 29, 84, 8, 6, 112, 67], ⟨areaIndex (4,6,9), true, (95449/500000)⟩⟩, ⟨.polynomial 8, [92, 30, 85, 114, 33, 113, 68], ⟨areaIndex (5,6,9), true, (8117/40000)⟩⟩, ⟨.polynomial 10, [88, 31, 32, 114, 86, 30, 69], ⟨areaIndex (6,7,9), true, (131097/1000000)⟩⟩, ⟨.polynomial 11, [10, 18, 85, 119, 99, 115, 62], ⟨areaIndex (0,4,6), true, (165549/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,4,6), true, (165549/1000000)⟩, ⟨areaIndex (6,7,9), true, (131097/1000000)⟩, ⟨areaIndex (5,6,9), true, (8117/40000)⟩, ⟨areaIndex (4,6,9), true, (95449/500000)⟩, ⟨areaIndex (3,1,8), true, (101187/1000000)⟩, ⟨areaIndex (0,3,1), true, (23933/250000)⟩, ⟨areaIndex (0,5,6), true, (166039/1000000)⟩, ⟨areaIndex (3,4,6), true, (305791/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [116, 10, 107, 11, 33, 99, 70], ⟨areaIndex (3,6,9), true, (113143/1000000)⟩⟩, ⟨.polynomial 13, [124, 77, 118, 99, 15, 85, 65], ⟨areaIndex (0,4,7), true, (130027/1000000)⟩⟩, ⟨.polynomial 14, [83, 100, 11, 86, 41, 78, 66], ⟨areaIndex (4,1,7), true, (6947/50000)⟩⟩, ⟨.polynomial 15, [123, 9, 98], ⟨areaIndex (0,2,5), true, (352039/1000000)⟩⟩, ⟨.polynomial 33, [107, 92, 3], ⟨areaIndex (2,3,9), true, (299143/1000000)⟩⟩, ⟨.polynomial 17, [104, 93, 8], ⟨areaIndex (2,4,9), true, (188449/500000)⟩⟩, ⟨.polynomial 19, [101, 94, 8], ⟨areaIndex (2,5,9), true, (15557/40000)⟩⟩, ⟨.polynomial 21, [97, 95, 8], ⟨areaIndex (2,7,9), true, (317097/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,7,9), true, (317097/1000000)⟩, ⟨areaIndex (2,5,9), true, (15557/40000)⟩, ⟨areaIndex (2,4,9), true, (188449/500000)⟩, ⟨areaIndex (2,3,9), true, (299143/1000000)⟩, ⟨areaIndex (0,2,5), true, (352039/1000000)⟩, ⟨areaIndex (4,1,7), true, (6947/50000)⟩, ⟨areaIndex (0,4,7), true, (130027/1000000)⟩, ⟨areaIndex (3,6,9), true, (113143/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 22, [3, 79], ⟨areaIndex (0,3,9), true, (172407/1000000)⟩⟩, ⟨.polynomial 23, [22, 80], ⟨areaIndex (0,3,7), true, (10303/62500)⟩⟩, ⟨.polynomial 34, [3, 79], ⟨areaIndex (0,5,9), true, (633/5000)⟩⟩, ⟨.polynomial 35, [22], ⟨areaIndex (2,3,1), true, (20309/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [83, 115, 128, 132, 8, 129], ⟨areaIndex (0,5,6), true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [84, 116, 129, 133, 126, 22, 94], ⟨areaIndex (5,1,6), true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [85, 117, 130, 134, 29, 22, 94], ⟨areaIndex (1,6,7), true, (8869/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [81, 88, 121, 13, 138, 26, 117], ⟨areaIndex (2,3,7), true, (144619/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,7), true, (144619/1000000)⟩, ⟨areaIndex (1,6,7), true, (8869/62500)⟩, ⟨areaIndex (5,1,6), true, (115731/500000)⟩, ⟨areaIndex (0,5,6), true, (166611/1000000)⟩, ⟨areaIndex (2,3,1), true, (20309/62500)⟩, ⟨areaIndex (0,5,9), true, (633/5000)⟩, ⟨areaIndex (0,3,7), true, (10303/62500)⟩, ⟨areaIndex (0,3,9), true, (172407/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [82, 89, 122, 14, 132, 23, 33], ⟨areaIndex (3,6,7), true, (119417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [79, 16, 105, 120, 138, 22, 126], ⟨areaIndex (0,1,6), true, (93337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [77, 4, 111, 113, 116, 94, 15], ⟨areaIndex (4,6,7), true, (9809/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [77, 21, 107, 114, 88, 8], ⟨areaIndex (0,5,6), false, (503923/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [40, 5, 110, 113, 122, 24, 98], ⟨areaIndex (3,6,8), true, (94053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [78, 18, 101, 105, 137, 21, 3], ⟨areaIndex (0,6,7), true, (100733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [51, 3, 5, 106, 27, 136, 4], ⟨areaIndex (0,1,7), true, (46741/500000)⟩⟩, ⟨.polynomial 0, [143, 10, 118], ⟨areaIndex (0,2,5), true, (352611/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,5), true, (352611/1000000)⟩, ⟨areaIndex (0,1,7), true, (46741/500000)⟩, ⟨areaIndex (0,6,7), true, (100733/1000000)⟩, ⟨areaIndex (3,6,8), true, (94053/1000000)⟩, ⟨areaIndex (0,5,6), false, (503923/1000000)⟩, ⟨areaIndex (4,6,7), true, (9809/100000)⟩, ⟨areaIndex (0,1,6), true, (93337/1000000)⟩, ⟨areaIndex (3,6,7), true, (119417/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [144, 2, 114], ⟨areaIndex (0,2,7), true, (286733/1000000)⟩⟩, ⟨.polynomial 26, [15, 23, 109], ⟨areaIndex (0,3,4), true, (3103/8000)⟩⟩, ⟨.polynomial 27, [10, 124, 110], ⟨areaIndex (2,3,4), true, (330619/1000000)⟩⟩, ⟨.polynomial 29, [122, 120, 13], ⟨areaIndex (2,5,1), true, (208731/500000)⟩⟩, ⟨.polynomial 30, [121, 118, 13], ⟨areaIndex (2,1,7), true, (10247/31250)⟩⟩, ⟨.polynomial 31, [113, 12, 10], ⟨areaIndex (3,4,6), true, (310507/1000000)⟩⟩, ⟨.polynomial 1, [6, 146, 150, 147, 101], ⟨areaIndex (0,5,6), true, (83367/500000)⟩⟩, ⟨.polynomial 2, [148, 13, 147, 144, 11], ⟨areaIndex (0,3,1), true, (47887/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,1), true, (47887/500000)⟩, ⟨areaIndex (0,5,6), true, (83367/500000)⟩, ⟨areaIndex (3,4,6), true, (310507/1000000)⟩, ⟨areaIndex (2,1,7), true, (10247/31250)⟩, ⟨areaIndex (2,5,1), true, (208731/500000)⟩, ⟨areaIndex (2,3,4), true, (330619/1000000)⟩, ⟨areaIndex (0,3,4), true, (3103/8000)⟩, ⟨areaIndex (0,2,7), true, (286733/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [20, 115, 134, 118, 97], ⟨areaIndex (3,1,8), true, (105593/1000000)⟩⟩, ⟨.polynomial 5, [132, 24, 121, 7, 27, 149, 104], ⟨areaIndex (4,6,9), true, (201099/1000000)⟩⟩, ⟨.polynomial 8, [129, 25, 122, 151, 27, 150, 105], ⟨areaIndex (5,6,9), true, (211521/1000000)⟩⟩, ⟨.polynomial 10, [125, 26, 27, 151, 123, 25, 106], ⟨areaIndex (6,7,9), true, (14041/100000)⟩⟩, ⟨.polynomial 11, [9, 18, 122, 156, 136, 152, 99], ⟨areaIndex (0,4,6), true, (166367/1000000)⟩⟩, ⟨.polynomial 32, [153, 31, 144, 10, 28, 136, 107], ⟨areaIndex (3,6,9), true, (59299/500000)⟩⟩, ⟨.polynomial 13, [161, 114, 155, 136, 14, 122, 102], ⟨areaIndex (0,4,7), true, (130427/1000000)⟩⟩, ⟨.polynomial 14, [120, 137, 11, 123, 27, 115, 103], ⟨areaIndex (4,1,7), true, (9007/62500)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,1,7), true, (9007/62500)⟩, ⟨areaIndex (0,4,7), true, (130427/1000000)⟩, ⟨areaIndex (3,6,9), true, (59299/500000)⟩, ⟨areaIndex (0,4,6), true, (166367/1000000)⟩, ⟨areaIndex (6,7,9), true, (14041/100000)⟩, ⟨areaIndex (5,6,9), true, (211521/1000000)⟩, ⟨areaIndex (4,6,9), true, (201099/1000000)⟩, ⟨areaIndex (3,1,8), true, (105593/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [160, 9, 135], ⟨areaIndex (0,2,5), true, (176367/500000)⟩⟩, ⟨.polynomial 33, [144, 129, 3], ⟨areaIndex (2,3,9), true, (152299/500000)⟩⟩, ⟨.polynomial 17, [141, 130, 8], ⟨areaIndex (2,4,9), true, (387099/1000000)⟩⟩, ⟨.polynomial 19, [138, 131, 8], ⟨areaIndex (2,5,9), true, (397521/1000000)⟩⟩, ⟨.polynomial 21, [134, 132, 8], ⟨areaIndex (2,7,9), true, (32641/100000)⟩⟩, ⟨.polynomial 22, [3, 116], ⟨areaIndex (0,3,9), true, (175551/1000000)⟩⟩, ⟨.polynomial 23, [21, 117], ⟨areaIndex (0,3,7), true, (33051/200000)⟩⟩, ⟨.polynomial 34, [3, 116], ⟨areaIndex (0,5,9), true, (64699/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,9), true, (64699/500000)⟩, ⟨areaIndex (0,3,7), true, (33051/200000)⟩, ⟨areaIndex (0,3,9), true, (175551/1000000)⟩, ⟨areaIndex (2,7,9), true, (32641/100000)⟩, ⟨areaIndex (2,5,9), true, (397521/1000000)⟩, ⟨areaIndex (2,4,9), true, (387099/1000000)⟩, ⟨areaIndex (2,3,9), true, (152299/500000)⟩, ⟨areaIndex (0,2,5), true, (176367/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [21], ⟨areaIndex (2,3,1), true, (330619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [120, 152, 165, 169, 8, 166], ⟨areaIndex (0,5,6), true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [121, 153, 166, 170, 163, 22, 131], ⟨areaIndex (5,1,6), true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [122, 154, 167, 171, 28, 22, 131], ⟨areaIndex (1,6,7), true, (35877/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [118, 125, 158, 13, 175, 25, 154], ⟨areaIndex (2,3,7), true, (3633/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [119, 126, 159, 14, 169, 23, 32], ⟨areaIndex (3,6,7), true, (60023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [116, 16, 142, 157, 175, 22, 163], ⟨areaIndex (0,1,6), true, (46671/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [114, 4, 148, 150, 153, 131, 15], ⟨areaIndex (4,6,7), true, (98663/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,6,7), true, (98663/1000000)⟩, ⟨areaIndex (0,1,6), true, (46671/500000)⟩, ⟨areaIndex (3,6,7), true, (60023/500000)⟩, ⟨areaIndex (2,3,7), true, (3633/25000)⟩, ⟨areaIndex (1,6,7), true, (35877/250000)⟩, ⟨areaIndex (5,1,6), true, (116869/500000)⟩, ⟨areaIndex (0,5,6), true, (4169/25000)⟩, ⟨areaIndex (2,3,1), true, (330619/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [114, 21, 144, 151, 125, 8], ⟨areaIndex (0,5,6), false, (251789/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [77, 5, 147, 150, 159, 24, 135], ⟨areaIndex (3,6,8), true, (94621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [115, 18, 138, 142, 174, 21, 3], ⟨areaIndex (0,6,7), true, (5041/50000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [88, 3, 5, 143, 27, 173, 4], ⟨areaIndex (0,1,7), true, (23373/250000)⟩⟩, ⟨.polynomial 0, [180, 10, 155], ⟨areaIndex (0,2,5), true, (8819/25000)⟩⟩, ⟨.polynomial 25, [181, 2, 151], ⟨areaIndex (0,2,7), true, (14341/50000)⟩⟩, ⟨.polynomial 26, [15, 23, 146], ⟨areaIndex (0,3,4), true, (194341/500000)⟩⟩, ⟨.polynomial 27, [10, 161, 147], ⟨areaIndex (2,3,4), true, (8283/25000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,4), true, (8283/25000)⟩, ⟨areaIndex (0,3,4), true, (194341/500000)⟩, ⟨areaIndex (0,2,7), true, (14341/50000)⟩, ⟨areaIndex (0,2,5), true, (8819/25000)⟩, ⟨areaIndex (0,1,7), true, (23373/250000)⟩, ⟨areaIndex (0,6,7), true, (5041/50000)⟩, ⟨areaIndex (3,6,8), true, (94621/1000000)⟩, ⟨areaIndex (0,5,6), false, (251789/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [159, 157, 13], ⟨areaIndex (2,5,1), true, (209869/500000)⟩⟩, ⟨.polynomial 30, [158, 155, 13], ⟨areaIndex (2,1,7), true, (82377/250000)⟩⟩, ⟨.polynomial 31, [150, 12, 10], ⟨areaIndex (3,4,6), true, (311709/1000000)⟩⟩, ⟨.polynomial 1, [6, 183, 187, 184, 138], ⟨areaIndex (0,5,6), true, (83383/500000)⟩⟩, ⟨.polynomial 2, [185, 13, 184, 181, 11], ⟨areaIndex (0,3,1), true, (23961/250000)⟩⟩, ⟨.polynomial 4, [20, 152, 171, 155, 134], ⟨areaIndex (3,1,8), true, (106393/1000000)⟩⟩, ⟨.polynomial 5, [169, 24, 158, 7, 27, 186, 141], ⟨areaIndex (4,6,9), true, (25517/125000)⟩⟩, ⟨.polynomial 8, [166, 25, 159, 188, 27, 187, 142], ⟨areaIndex (5,6,9), true, (5351/25000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,6,9), true, (5351/25000)⟩, ⟨areaIndex (4,6,9), true, (25517/125000)⟩, ⟨areaIndex (3,1,8), true, (106393/1000000)⟩, ⟨areaIndex (0,3,1), true, (23961/250000)⟩, ⟨areaIndex (0,5,6), true, (83383/500000)⟩, ⟨areaIndex (3,4,6), true, (311709/1000000)⟩, ⟨areaIndex (2,1,7), true, (82377/250000)⟩, ⟨areaIndex (2,5,1), true, (209869/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 10, [162, 26, 27, 188, 160, 25, 143], ⟨areaIndex (6,7,9), true, (14317/100000)⟩⟩, ⟨.polynomial 11, [9, 18, 159, 193, 173, 189, 136], ⟨areaIndex (0,4,6), true, (166469/1000000)⟩⟩, ⟨.polynomial 32, [190, 31, 181, 10, 28, 173, 144], ⟨areaIndex (3,6,9), true, (120491/1000000)⟩⟩, ⟨.polynomial 13, [198, 151, 192, 173, 14, 159, 139], ⟨areaIndex (0,4,7), true, (65223/500000)⟩⟩, ⟨.polynomial 14, [157, 174, 11, 160, 27, 152, 140], ⟨areaIndex (4,1,7), true, (72547/500000)⟩⟩, ⟨.polynomial 15, [197, 9, 172], ⟨areaIndex (0,2,5), true, (176383/500000)⟩⟩, ⟨.polynomial 33, [181, 166, 3], ⟨areaIndex (2,3,9), true, (306491/1000000)⟩⟩, ⟨.polynomial 17, [178, 167, 8], ⟨areaIndex (2,4,9), true, (48767/125000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,9), true, (48767/125000)⟩, ⟨areaIndex (2,3,9), true, (306491/1000000)⟩, ⟨areaIndex (0,2,5), true, (176383/500000)⟩, ⟨areaIndex (4,1,7), true, (72547/500000)⟩, ⟨areaIndex (0,4,7), true, (65223/500000)⟩, ⟨areaIndex (3,6,9), true, (120491/1000000)⟩, ⟨areaIndex (0,4,6), true, (166469/1000000)⟩, ⟨areaIndex (6,7,9), true, (14317/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [175, 168, 8], ⟨areaIndex (2,5,9), true, (10001/25000)⟩⟩, ⟨.polynomial 21, [171, 169, 8], ⟨areaIndex (2,7,9), true, (32917/100000)⟩⟩, ⟨.polynomial 22, [3, 153], ⟨areaIndex (0,3,9), true, (88321/500000)⟩⟩, ⟨.polynomial 23, [21, 154], ⟨areaIndex (0,3,7), true, (33061/200000)⟩⟩, ⟨.polynomial 34, [3, 153], ⟨areaIndex (0,5,9), true, (65109/500000)⟩⟩, ⟨.polynomial 35, [21], ⟨areaIndex (2,3,1), true, (8283/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [157, 189, 202, 206, 8, 203], ⟨areaIndex (0,5,6), true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [158, 190, 203, 207, 200, 22, 168], ⟨areaIndex (5,1,6), true, (117113/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,6), true, (117113/500000)⟩, ⟨areaIndex (0,5,6), true, (166767/1000000)⟩, ⟨areaIndex (2,3,1), true, (8283/25000)⟩, ⟨areaIndex (0,5,9), true, (65109/500000)⟩, ⟨areaIndex (0,3,7), true, (33061/200000)⟩, ⟨areaIndex (0,3,9), true, (88321/500000)⟩, ⟨areaIndex (2,7,9), true, (32917/100000)⟩, ⟨areaIndex (2,5,9), true, (10001/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [159, 191, 204, 208, 28, 22, 168], ⟨areaIndex (1,6,7), true, (28771/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [155, 162, 195, 13, 212, 25, 191], ⟨areaIndex (2,3,7), true, (72703/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [156, 163, 196, 14, 206, 23, 32], ⟨areaIndex (3,6,7), true, (120293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [153, 16, 179, 194, 212, 22, 200], ⟨areaIndex (0,1,6), true, (93351/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [151, 4, 185, 187, 190, 168, 15], ⟨areaIndex (4,6,7), true, (24693/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [151, 21, 181, 188, 162, 8], ⟨areaIndex (0,5,6), false, (503477/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [114, 5, 184, 187, 196, 24, 172], ⟨areaIndex (3,6,8), true, (94723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [152, 18, 175, 179, 211, 21, 3], ⟨areaIndex (0,6,7), true, (3151/31250)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,6,7), true, (3151/31250)⟩, ⟨areaIndex (3,6,8), true, (94723/1000000)⟩, ⟨areaIndex (0,5,6), false, (503477/1000000)⟩, ⟨areaIndex (4,6,7), true, (24693/250000)⟩, ⟨areaIndex (0,1,6), true, (93351/1000000)⟩, ⟨areaIndex (3,6,7), true, (120293/1000000)⟩, ⟨areaIndex (2,3,7), true, (72703/500000)⟩, ⟨areaIndex (1,6,7), true, (28771/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [125, 3, 5, 180, 27, 210, 4], ⟨areaIndex (0,1,7), true, (18701/200000)⟩⟩, ⟨.polynomial 0, [217, 10, 192], ⟨areaIndex (0,2,5), true, (352767/1000000)⟩⟩, ⟨.polynomial 25, [218, 2, 188], ⟨areaIndex (0,2,7), true, (17927/62500)⟩⟩, ⟨.polynomial 26, [15, 23, 183], ⟨areaIndex (0,3,4), true, (388751/1000000)⟩⟩, ⟨.polynomial 27, [10, 198, 184], ⟨areaIndex (2,3,4), true, (165703/500000)⟩⟩, ⟨.polynomial 29, [196, 194, 13], ⟨areaIndex (2,5,1), true, (210113/500000)⟩⟩, ⟨.polynomial 30, [195, 192, 13], ⟨areaIndex (2,1,7), true, (65971/200000)⟩⟩, ⟨.polynomial 31, [187, 12, 10], ⟨areaIndex (3,4,6), true, (62413/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,6), true, (62413/200000)⟩, ⟨areaIndex (2,1,7), true, (65971/200000)⟩, ⟨areaIndex (2,5,1), true, (210113/500000)⟩, ⟨areaIndex (2,3,4), true, (165703/500000)⟩, ⟨areaIndex (0,3,4), true, (388751/1000000)⟩, ⟨areaIndex (0,2,7), true, (17927/62500)⟩, ⟨areaIndex (0,2,5), true, (352767/1000000)⟩, ⟨areaIndex (0,1,7), true, (18701/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [221, 12, 220, 217, 10], ⟨areaIndex (0,3,1), true, (95871/1000000)⟩⟩, ⟨.polynomial 4, [19, 188, 207, 191, 170], ⟨areaIndex (3,1,8), true, (26623/250000)⟩⟩, ⟨.polynomial 5, [205, 23, 194, 6, 26, 222, 177], ⟨areaIndex (4,6,9), true, (51259/250000)⟩⟩, ⟨.polynomial 8, [202, 24, 195, 224, 26, 223, 178], ⟨areaIndex (5,6,9), true, (42963/200000)⟩⟩, ⟨.polynomial 10, [198, 25, 26, 224, 196, 24, 179], ⟨areaIndex (6,7,9), true, (144007/1000000)⟩⟩, ⟨.polynomial 11, [8, 17, 195, 229, 209, 225, 172], ⟨areaIndex (0,4,6), true, (33297/200000)⟩⟩, ⟨.polynomial 32, [226, 30, 217, 9, 27, 209, 180], ⟨areaIndex (3,6,9), true, (121059/1000000)⟩⟩, ⟨.polynomial 13, [234, 187, 228, 209, 13, 195, 175], ⟨areaIndex (0,4,7), true, (130447/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,7), true, (130447/1000000)⟩, ⟨areaIndex (3,6,9), true, (121059/1000000)⟩, ⟨areaIndex (0,4,6), true, (33297/200000)⟩, ⟨areaIndex (6,7,9), true, (144007/1000000)⟩, ⟨areaIndex (5,6,9), true, (42963/200000)⟩, ⟨areaIndex (4,6,9), true, (51259/250000)⟩, ⟨areaIndex (3,1,8), true, (26623/250000)⟩, ⟨areaIndex (0,3,1), true, (95871/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 14, [193, 210, 10, 196, 26, 188, 176], ⟨areaIndex (4,1,7), true, (3631/25000)⟩⟩, ⟨.polynomial 36, [233, 3, 212], ⟨areaIndex (0,2,4), true, (70497/200000)⟩⟩, ⟨.polynomial 37, [2, 220, 187], ⟨areaIndex (0,4,8), true, (316447/1000000)⟩⟩, ⟨.polynomial 33, [218, 203, 4], ⟨areaIndex (2,3,9), true, (307059/1000000)⟩⟩, ⟨.polynomial 17, [215, 204, 9], ⟨areaIndex (2,4,9), true, (97759/250000)⟩⟩, ⟨.polynomial 19, [212, 205, 9], ⟨areaIndex (2,5,9), true, (80163/200000)⟩⟩, ⟨.polynomial 21, [208, 206, 9], ⟨areaIndex (2,7,9), true, (330007/1000000)⟩⟩, ⟨.polynomial 22, [3, 190], ⟨areaIndex (0,3,9), true, (176969/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,9), true, (176969/1000000)⟩, ⟨areaIndex (2,7,9), true, (330007/1000000)⟩, ⟨areaIndex (2,5,9), true, (80163/200000)⟩, ⟨areaIndex (2,4,9), true, (97759/250000)⟩, ⟨areaIndex (2,3,9), true, (307059/1000000)⟩, ⟨areaIndex (0,4,8), true, (316447/1000000)⟩, ⟨areaIndex (0,2,4), true, (70497/200000)⟩, ⟨areaIndex (4,1,7), true, (3631/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [21, 191], ⟨areaIndex (0,3,7), true, (2583/15625)⟩⟩, ⟨.polynomial 34, [3, 190], ⟨areaIndex (0,5,9), true, (13047/100000)⟩⟩, ⟨.polynomial 35, [21], ⟨areaIndex (2,3,1), true, (165703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [194, 226, 239, 243, 236, 21, 204], ⟨areaIndex (5,1,6), true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [195, 227, 240, 244, 27, 21, 204], ⟨areaIndex (1,6,7), true, (35983/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [191, 198, 231, 13, 248, 24, 227], ⟨areaIndex (2,3,7), true, (145417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [192, 199, 232, 14, 242, 22, 31], ⟨areaIndex (3,6,7), true, (60177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [189, 16, 215, 230, 248, 22, 236], ⟨areaIndex (0,1,6), true, (46677/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,1,6), true, (46677/500000)⟩, ⟨areaIndex (3,6,7), true, (60177/500000)⟩, ⟨areaIndex (2,3,7), true, (145417/1000000)⟩, ⟨areaIndex (1,6,7), true, (35983/250000)⟩, ⟨areaIndex (5,1,6), true, (234331/1000000)⟩, ⟨areaIndex (2,3,1), true, (165703/500000)⟩, ⟨areaIndex (0,5,9), true, (13047/100000)⟩, ⟨areaIndex (0,3,7), true, (2583/15625)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [187, 4, 221, 223, 226, 204, 15], ⟨areaIndex (4,6,7), true, (24697/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [187, 21, 217, 224, 198, 7], ⟨areaIndex (0,5,6), false, (100689/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [150, 5, 220, 223, 232, 24, 208], ⟨areaIndex (3,6,8), true, (5921/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [188, 18, 211, 215, 247, 21, 3], ⟨areaIndex (0,6,7), true, (50417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [161, 3, 5, 216, 27, 246, 4], ⟨areaIndex (0,1,7), true, (93509/1000000)⟩⟩, ⟨.polynomial 25, [253, 1, 223], ⟨areaIndex (0,2,7), true, (143417/500000)⟩⟩, ⟨.polynomial 26, [13, 22, 218], ⟨areaIndex (0,3,4), true, (388759/1000000)⟩⟩, ⟨.polynomial 27, [9, 233, 219], ⟨areaIndex (2,3,4), true, (331417/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,4), true, (331417/1000000)⟩, ⟨areaIndex (0,3,4), true, (388759/1000000)⟩, ⟨areaIndex (0,2,7), true, (143417/500000)⟩, ⟨areaIndex (0,1,7), true, (93509/1000000)⟩, ⟨areaIndex (0,6,7), true, (50417/500000)⟩, ⟨areaIndex (3,6,8), true, (5921/62500)⟩, ⟨areaIndex (0,5,6), false, (100689/200000)⟩, ⟨areaIndex (4,6,7), true, (24697/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [231, 229, 12], ⟨areaIndex (2,5,1), true, (420331/1000000)⟩⟩, ⟨.polynomial 30, [230, 227, 12], ⟨areaIndex (2,1,7), true, (82483/250000)⟩⟩, ⟨.polynomial 31, [222, 11, 9], ⟨areaIndex (3,4,6), true, (156071/500000)⟩⟩, ⟨.polynomial 2, [256, 11, 255, 252, 9], ⟨areaIndex (0,3,1), true, (95879/1000000)⟩⟩, ⟨.polynomial 4, [17, 223, 242, 226, 205], ⟨areaIndex (3,1,8), true, (13313/125000)⟩⟩, ⟨.polynomial 5, [240, 21, 229, 6, 24, 257, 212], ⟨areaIndex (4,6,9), true, (205301/1000000)⟩⟩, ⟨.polynomial 8, [237, 22, 230, 259, 24, 258, 213], ⟨areaIndex (5,6,9), true, (215051/1000000)⟩⟩, ⟨.polynomial 10, [233, 23, 24, 259, 231, 22, 214], ⟨areaIndex (6,7,9), true, (144259/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (6,7,9), true, (144259/1000000)⟩, ⟨areaIndex (5,6,9), true, (215051/1000000)⟩, ⟨areaIndex (4,6,9), true, (205301/1000000)⟩, ⟨areaIndex (3,1,8), true, (13313/125000)⟩, ⟨areaIndex (0,3,1), true, (95879/1000000)⟩, ⟨areaIndex (3,4,6), true, (156071/500000)⟩, ⟨areaIndex (2,1,7), true, (82483/250000)⟩, ⟨areaIndex (2,5,1), true, (420331/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 11, [8, 16, 230, 264, 244, 260, 207], ⟨areaIndex (0,4,6), true, (20811/125000)⟩⟩, ⟨.polynomial 32, [261, 28, 252, 9, 25, 244, 215], ⟨areaIndex (3,6,9), true, (60613/500000)⟩⟩, ⟨.polynomial 14, [227, 244, 9, 230, 23, 222, 210], ⟨areaIndex (4,1,7), true, (9079/62500)⟩⟩, ⟨.polynomial 38, [270, 220, 11, 253, 33, 225, 214], ⟨areaIndex (2,7,8), true, (26673/250000)⟩⟩, ⟨.polynomial 33, [251, 236, 2], ⟨areaIndex (2,3,9), true, (153613/500000)⟩⟩, ⟨.polynomial 17, [248, 237, 7], ⟨areaIndex (2,4,9), true, (391301/1000000)⟩⟩, ⟨.polynomial 39, [248, 2, 223], ⟨areaIndex (2,4,8), true, (73173/250000)⟩⟩, ⟨.polynomial 19, [246, 239, 8], ⟨areaIndex (2,5,9), true, (401051/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,5,9), true, (401051/1000000)⟩, ⟨areaIndex (2,4,8), true, (73173/250000)⟩, ⟨areaIndex (2,4,9), true, (391301/1000000)⟩, ⟨areaIndex (2,3,9), true, (153613/500000)⟩, ⟨areaIndex (2,7,8), true, (26673/250000)⟩, ⟨areaIndex (4,1,7), true, (9079/62500)⟩, ⟨areaIndex (3,6,9), true, (60613/500000)⟩, ⟨areaIndex (0,4,6), true, (20811/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [242, 240, 8], ⟨areaIndex (2,7,9), true, (330259/1000000)⟩⟩, ⟨.polynomial 22, [4, 224], ⟨areaIndex (0,3,9), true, (88533/500000)⟩⟩, ⟨.polynomial 23, [20, 225], ⟨areaIndex (0,3,7), true, (165313/1000000)⟩⟩, ⟨.polynomial 34, [3, 224], ⟨areaIndex (0,5,9), true, (130547/1000000)⟩⟩, ⟨.polynomial 35, [20], ⟨areaIndex (2,3,1), true, (331417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [228, 260, 273, 277, 270, 20, 238], ⟨areaIndex (5,1,6), true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [229, 261, 274, 278, 25, 20, 238], ⟨areaIndex (1,6,7), true, (143949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [230, 262, 275, 279, 265, 11, 237], ⟨areaIndex (6,7,8), true, (47969/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (6,7,8), true, (47969/500000)⟩, ⟨areaIndex (1,6,7), true, (143949/1000000)⟩, ⟨areaIndex (5,1,6), true, (234353/1000000)⟩, ⟨areaIndex (2,3,1), true, (331417/1000000)⟩, ⟨areaIndex (0,5,9), true, (130547/1000000)⟩, ⟨areaIndex (0,3,7), true, (165313/1000000)⟩, ⟨areaIndex (0,3,9), true, (88533/500000)⟩, ⟨areaIndex (2,7,9), true, (330259/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [226, 233, 266, 48, 283, 24, 262], ⟨areaIndex (2,3,7), true, (72709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [227, 234, 267, 49, 277, 22, 30], ⟨areaIndex (3,6,7), true, (60183/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [224, 16, 250, 265, 283, 22, 271], ⟨areaIndex (0,1,6), true, (18671/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [222, 5, 256, 258, 261, 239, 16], ⟨areaIndex (4,6,7), true, (9879/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [222, 21, 252, 259, 233, 8], ⟨areaIndex (0,5,6), false, (125859/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [185, 6, 255, 258, 267, 24, 243], ⟨areaIndex (3,6,8), true, (47369/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [223, 19, 246, 250, 282, 21, 3], ⟨areaIndex (0,6,7), true, (20167/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [196, 3, 5, 251, 27, 281, 4], ⟨areaIndex (0,1,7), true, (93511/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,1,7), true, (93511/1000000)⟩, ⟨areaIndex (0,6,7), true, (20167/200000)⟩, ⟨areaIndex (3,6,8), true, (47369/500000)⟩, ⟨areaIndex (0,5,6), false, (125859/250000)⟩, ⟨areaIndex (4,6,7), true, (9879/100000)⟩, ⟨areaIndex (0,1,6), true, (18671/200000)⟩, ⟨areaIndex (3,6,7), true, (60183/500000)⟩, ⟨areaIndex (2,3,7), true, (72709/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 4,1, true⟩, [191, 8, 241, 4, 186, 224], ⟨areaIndex (4,1,7), false, (617703/1000000)⟩⟩, ⟨.polynomial 25, [289, 2, 259], ⟨areaIndex (0,2,7), true, (57367/200000)⟩⟩, ⟨.polynomial 26, [15, 58, 254], ⟨areaIndex (0,3,4), true, (9719/25000)⟩⟩, ⟨.polynomial 27, [10, 269, 255], ⟨areaIndex (2,3,4), true, (165709/500000)⟩⟩, ⟨.polynomial 29, [267, 265, 14], ⟨areaIndex (2,5,1), true, (420353/1000000)⟩⟩, ⟨.polynomial 30, [266, 263, 14], ⟨areaIndex (2,1,7), true, (329949/1000000)⟩⟩, ⟨.polynomial 31, [258, 12, 10], ⟨areaIndex (3,4,6), true, (78039/250000)⟩⟩, ⟨.polynomial 2, [292, 12, 291, 288, 10], ⟨areaIndex (0,3,1), true, (47941/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,1), true, (47941/500000)⟩, ⟨areaIndex (3,4,6), true, (78039/250000)⟩, ⟨areaIndex (2,1,7), true, (329949/1000000)⟩, ⟨areaIndex (2,5,1), true, (420353/1000000)⟩, ⟨areaIndex (2,3,4), true, (165709/500000)⟩, ⟨areaIndex (0,3,4), true, (9719/25000)⟩, ⟨areaIndex (0,2,7), true, (57367/200000)⟩, ⟨areaIndex (4,1,7), false, (617703/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 5, [275, 22, 264, 5, 26, 292, 247], ⟨areaIndex (4,6,9), true, (205379/1000000)⟩⟩, ⟨.polynomial 8, [272, 23, 265, 294, 25, 293, 248], ⟨areaIndex (5,6,9), true, (215123/1000000)⟩⟩, ⟨.polynomial 10, [268, 24, 25, 294, 266, 23, 249], ⟨areaIndex (6,7,9), true, (72167/500000)⟩⟩, ⟨.polynomial 12, [3, 278, 16, 7, 295, 279, 249], ⟨areaIndex (3,1,6), true, (114967/1000000)⟩⟩, ⟨.polynomial 32, [296, 30, 287, 8, 26, 279, 250], ⟨areaIndex (3,6,9), true, (4851/40000)⟩⟩, ⟨.polynomial 14, [262, 279, 8, 265, 24, 257, 245], ⟨areaIndex (4,1,7), true, (36317/250000)⟩⟩, ⟨.polynomial 33, [285, 270, 1], ⟨areaIndex (2,3,9), true, (12291/40000)⟩⟩, ⟨.polynomial 17, [282, 271, 6], ⟨areaIndex (2,4,9), true, (391379/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,9), true, (391379/1000000)⟩, ⟨areaIndex (2,3,9), true, (12291/40000)⟩, ⟨areaIndex (4,1,7), true, (36317/250000)⟩, ⟨areaIndex (3,6,9), true, (4851/40000)⟩, ⟨areaIndex (3,1,6), true, (114967/1000000)⟩, ⟨areaIndex (6,7,9), true, (72167/500000)⟩, ⟨areaIndex (5,6,9), true, (215123/1000000)⟩, ⟨areaIndex (4,6,9), true, (205379/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [279, 272, 6], ⟨areaIndex (2,5,9), true, (401123/1000000)⟩⟩, ⟨.polynomial 21, [275, 273, 6], ⟨areaIndex (2,7,9), true, (165167/500000)⟩⟩, ⟨.polynomial 22, [3, 257], ⟨areaIndex (0,3,9), true, (88547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [258, 290, 303, 307, 300, 14, 268], ⟨areaIndex (5,1,6), true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [259, 291, 304, 308, 20, 14, 268], ⟨areaIndex (1,6,7), true, (143953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [255, 262, 295, 77, 305, 14, 23], ⟨areaIndex (3,6,7), true, (7523/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [249, 2, 283, 285, 288, 266, 8], ⟨areaIndex (4,6,7), true, (98791/1000000)⟩⟩, ⟨.polynomial 30, [284, 281, 2], ⟨areaIndex (2,1,7), true, (329953/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,1,7), true, (329953/1000000)⟩, ⟨areaIndex (4,6,7), true, (98791/1000000)⟩, ⟨areaIndex (3,6,7), true, (7523/62500)⟩, ⟨areaIndex (1,6,7), true, (143953/1000000)⟩, ⟨areaIndex (5,1,6), true, (117179/500000)⟩, ⟨areaIndex (0,3,9), true, (88547/500000)⟩, ⟨areaIndex (2,7,9), true, (165167/500000)⟩, ⟨areaIndex (2,5,9), true, (401123/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [276, 2, 1], ⟨areaIndex (3,4,6), true, (312159/1000000)⟩⟩, ⟨.polynomial 40, [2, 266, 33], ⟨areaIndex (4,6,8), true, (287729/1000000)⟩⟩, ⟨.polynomial 5, [293, 7, 282, 23, 10, 310, 265], ⟨areaIndex (4,6,9), true, (102701/500000)⟩⟩, ⟨.polynomial 8, [290, 8, 283, 312, 10, 311, 266], ⟨areaIndex (5,6,9), true, (26893/125000)⟩⟩, ⟨.polynomial 10, [286, 9, 10, 312, 284, 41, 267], ⟨areaIndex (6,7,9), true, (36089/250000)⟩⟩, ⟨.polynomial 32, [313, 13, 304, 25, 10, 296, 267], ⟨areaIndex (3,6,9), true, (121289/1000000)⟩⟩, ⟨.polynomial 33, [301, 286, 0], ⟨areaIndex (2,3,9), true, (307289/1000000)⟩⟩, ⟨.polynomial 17, [298, 287, 4], ⟨areaIndex (2,4,9), true, (195701/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,9), true, (195701/500000)⟩, ⟨areaIndex (2,3,9), true, (307289/1000000)⟩, ⟨areaIndex (3,6,9), true, (121289/1000000)⟩, ⟨areaIndex (6,7,9), true, (36089/250000)⟩, ⟨areaIndex (5,6,9), true, (26893/125000)⟩, ⟨areaIndex (4,6,9), true, (102701/500000)⟩, ⟨areaIndex (4,6,8), true, (287729/1000000)⟩, ⟨areaIndex (3,4,6), true, (312159/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [295, 288, 4], ⟨areaIndex (2,5,9), true, (50143/125000)⟩⟩, ⟨.polynomial 21, [291, 289, 4], ⟨areaIndex (2,7,9), true, (82589/250000)⟩⟩, ⟨.polynomial 22, [3, 273], ⟨areaIndex (0,3,9), true, (88551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [274, 306, 319, 323, 35, 11, 283], ⟨areaIndex (1,6,7), true, (71977/500000)⟩⟩, ⟨.polynomial 30, [297, 294, 0], ⟨areaIndex (2,1,7), true, (164977/500000)⟩⟩, ⟨.polynomial 8, [300, 2, 293, 322, 4, 321, 276], ⟨areaIndex (5,6,9), true, (4303/20000)⟩⟩, ⟨.polynomial 10, [296, 3, 4, 322, 294, 51, 277], ⟨areaIndex (6,7,9), true, (72181/500000)⟩⟩, ⟨.polynomial 32, [323, 7, 314, 35, 4, 306, 277], ⟨areaIndex (3,6,9), true, (121293/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,6,9), true, (121293/1000000)⟩, ⟨areaIndex (6,7,9), true, (72181/500000)⟩, ⟨areaIndex (5,6,9), true, (4303/20000)⟩, ⟨areaIndex (2,1,7), true, (164977/500000)⟩, ⟨areaIndex (1,6,7), true, (71977/500000)⟩, ⟨areaIndex (0,3,9), true, (88551/500000)⟩, ⟨areaIndex (2,7,9), true, (82589/250000)⟩, ⟨areaIndex (2,5,9), true, (50143/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [311, 296, 0], ⟨areaIndex (2,3,9), true, (307293/1000000)⟩⟩, ⟨.polynomial 19, [304, 297, 3], ⟨areaIndex (2,5,9), true, (8023/20000)⟩⟩, ⟨.polynomial 21, [300, 298, 3], ⟨areaIndex (2,7,9), true, (165181/500000)⟩⟩, ⟨.polynomial 22, [2, 282], ⟨areaIndex (0,3,9), true, (11069/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [283, 315, 328, 332, 44, 7, 292], ⟨areaIndex (1,6,7), true, (28791/200000)⟩⟩, ⟨.polynomial 41, [3, 275], ⟨areaIndex (3,5,9), true, (185313/1000000)⟩⟩, ⟨.polynomial 30, [307, 304, 1], ⟨areaIndex (2,1,7), true, (65991/200000)⟩⟩, ⟨.polynomial 8, [310, 3, 303, 332, 5, 331, 286], ⟨areaIndex (5,6,9), true, (13447/62500)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (5,6,9), true, (13447/62500)⟩, ⟨areaIndex (2,1,7), true, (65991/200000)⟩, ⟨areaIndex (3,5,9), true, (185313/1000000)⟩, ⟨areaIndex (1,6,7), true, (28791/200000)⟩, ⟨areaIndex (0,3,9), true, (11069/62500)⟩, ⟨areaIndex (2,7,9), true, (165181/500000)⟩, ⟨areaIndex (2,5,9), true, (8023/20000)⟩, ⟨areaIndex (2,3,9), true, (307293/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 10, [306, 4, 5, 332, 304, 61, 287], ⟨areaIndex (6,7,9), true, (36091/250000)⟩⟩, ⟨.polynomial 19, [312, 305, 1], ⟨areaIndex (2,5,9), true, (6268/15625)⟩⟩, ⟨.polynomial 21, [308, 306, 1], ⟨areaIndex (2,7,9), true, (82591/250000)⟩⟩, ⟨.polynomial 34, [1, 288], ⟨areaIndex (0,5,9), true, (6529/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [285, 304, 318, 59, 2, 6, 295], ⟨areaIndex (5,7,9), true, (14943/100000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (5,7,9), true, (14943/100000)⟩, ⟨areaIndex (0,5,9), true, (6529/50000)⟩, ⟨areaIndex (2,7,9), true, (82591/250000)⟩, ⟨areaIndex (2,5,9), true, (6268/15625)⟩, ⟨areaIndex (6,7,9), true, (36091/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-316447/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-6529/50000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-165709/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-73173/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-6268/15625),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-287729/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-13447/62500),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-18671/200000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-114967/1000000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-57367/200000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-72709/500000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-14943/100000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-130447/1000000),[])]
def factor21 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-312159/1000000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-98791/1000000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-36091/250000),[])]
def factor24 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-65991/200000),[])]
def factor29 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-82591/250000),[])]
def factor31 : Polynomial := [(1,[5]),(-1,[3])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (1,0,2,7,4) true (131171209/100000000)
end CoordinateRelation42
def factor42 : Polynomial := [((-69400909/100000000),[5]), ((69400909/100000000),[0]), ((131171209/100000000),[5, 8]), ((-131171209/100000000),[0, 8])]
def factor43 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-47969/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (316447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((316447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (6529/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((6529/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (165709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((165709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (73173/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((73173/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (6268/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((6268/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (287729/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((287729/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (13447/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((13447/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (18671/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((18671/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (114967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((114967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (57367/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((57367/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (72709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((72709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (14943/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((14943/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (130447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((130447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (312159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((312159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,7), true, (98791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((98791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (36091/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((36091/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (65991/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((65991/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,9), true, (82591/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((82591/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
      (square_floor hs (0,2,7) true (1071/2000) (57367/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,7), true, (57367/200000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,7,4), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (4,1,7), false, (617703/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((617703/1000000):ℚ):ℝ) at hU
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
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,8), true, (47969/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((47969/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((83779/200000),(143171/250000)), ((10563/50000),(37501/100000)), ((173017/250000),(870549/1000000)), ((4739/8000),(859109/1000000)), ((640159/1000000),(870549/1000000)), ((83361/125000),(859109/1000000)), ((75867/250000),(423373/1000000)), ((14083/100000),(135639/500000)), ((8948/15625),(853849/1000000)), ((277093/1000000),(583639/1000000)), ((26577/31250),1), ((14083/100000),(112979/250000)), ((10563/50000),(470043/1000000)), ((849573/1000000),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(35003/62500)), ((45951/250000),(31657/55000)), ((608201/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,11,false,(35003/62500)⟩, ⟨3,13,true,(608201/1000000)⟩, ⟨4,12,true,(45951/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((7701/15625),(220/251)), ((146239/250000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((642761/1000000),1), ((134259/1000000),(517889/1000000)), ((45951/250000),(475343/1000000)), ((608201/1000000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(134259/1000000)⟩, ⟨6,3,true,(9569/20000)⟩, ⟨7,3,true,(7701/15625)⟩, ⟨7,10,true,(642761/1000000)⟩, ⟨7,11,false,(517889/1000000)⟩, ⟨8,4,true,(146239/250000)⟩, ⟨8,12,false,(475343/1000000)⟩, ⟨9,2,false,(874703/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((7701/15625),(220/251)), ((146239/250000),(220/251)), ((151977/250000),(865741/1000000)), ((5891/31250),(153087/250000)), ((134607/1000000),(689397/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(517889/1000000)), ((45951/250000),(475343/1000000)), ((159247/200000),1)]
def cutGroup2 : List Cut := [⟨9,10,true,(387173/500000)⟩, ⟨10,13,true,(323111/500000)⟩, ⟨11,5,false,(865741/1000000)⟩, ⟨11,13,true,(159247/200000)⟩, ⟨12,7,true,(134607/1000000)⟩, ⟨13,6,false,(153087/250000)⟩, ⟨14,7,false,(689397/1000000)⟩, ⟨15,6,true,(5891/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((7701/15625),(220/251)), ((146239/250000),(220/251)), ((151977/250000),(865741/1000000)), ((5891/31250),(596857/1000000)), ((134607/1000000),(21909/40000)), ((239153/1000000),(220/251)), ((52619/250000),(176179/250000)), ((387173/500000),1), ((134259/1000000),(517889/1000000)), ((45951/250000),(475343/1000000)), ((159247/200000),1)]
def cutGroup3 : List Cut := [⟨16,6,false,(605907/1000000)⟩, ⟨16,7,false,(21909/40000)⟩, ⟨17,8,true,(239153/1000000)⟩, ⟨18,9,true,(52619/250000)⟩, ⟨19,9,false,(196069/250000)⟩, ⟨20,9,false,(708883/1000000)⟩, ⟨21,6,false,(596857/1000000)⟩, ⟨22,9,false,(176179/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((7701/15625),(220/251)), ((146239/250000),(220/251)), ((151977/250000),(865741/1000000)), ((69201/250000),(466103/1000000)), ((134607/1000000),(172607/500000)), ((30369/62500),(220/251)), ((52619/250000),(176179/250000)), ((387173/500000),1), ((134259/1000000),(517889/1000000)), ((45951/250000),(475343/1000000)), ((159247/200000),1)]
def cutGroup4 : List Cut := [⟨23,8,true,(11753/40000)⟩, ⟨24,6,false,(63571/125000)⟩, ⟨24,7,false,(172607/500000)⟩, ⟨25,6,false,(466103/1000000)⟩, ⟨26,6,true,(108967/500000)⟩, ⟨27,6,true,(69201/250000)⟩, ⟨28,8,true,(415311/1000000)⟩, ⟨29,8,true,(30369/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(872801/1000000)), ((7701/15625),(432511/500000)), ((146239/250000),(872801/1000000)), ((151977/250000),(865741/1000000)), ((69201/250000),(466103/1000000)), ((134607/1000000),(172607/500000)), ((64271/125000),(220/251)), ((52619/250000),(629921/1000000)), ((387173/500000),1), ((134607/1000000),(517889/1000000)), ((45951/250000),(475343/1000000)), ((159247/200000),1)]
def cutGroup5 : List Cut := [⟨29,9,false,(629921/1000000)⟩, ⟨30,8,true,(64271/125000)⟩, ⟨31,3,false,(865741/1000000)⟩, ⟨32,4,false,(874703/1000000)⟩, ⟨33,11,true,(134607/1000000)⟩, ⟨34,2,false,(872801/1000000)⟩, ⟨35,4,false,(872801/1000000)⟩, ⟨36,3,false,(432511/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((203729/500000),(573787/1000000)), ((188069/1000000),(48971/125000)), ((76029/125000),(872801/1000000)), ((57409/100000),(432511/500000)), ((295483/500000),(872801/1000000)), ((151977/250000),(432511/500000)), ((69201/250000),(466103/1000000)), ((134607/1000000),(172607/500000)), ((264543/500000),(220/251)), ((52619/250000),(629921/1000000)), ((387173/500000),1), ((134607/1000000),(517889/1000000)), ((188069/1000000),(475343/1000000)), ((159247/200000),1)]
def cutGroup6 : List Cut := [⟨37,5,false,(432511/500000)⟩, ⟨38,12,true,(188069/1000000)⟩, ⟨39,1,true,(188069/1000000)⟩, ⟨40,0,false,(573787/1000000)⟩, ⟨40,4,true,(295483/500000)⟩, ⟨41,3,true,(57409/100000)⟩, ⟨42,8,true,(264543/500000)⟩, ⟨0,0,true,(203729/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((203729/500000),(573787/1000000)), ((813/4000),(193279/500000)), ((84289/125000),(872801/1000000)), ((57409/100000),(432511/500000)), ((302201/500000),(872801/1000000)), ((324021/500000),(432511/500000)), ((69201/250000),(466103/1000000)), ((134607/1000000),(172607/500000)), ((264543/500000),(220/251)), ((52619/250000),(629921/1000000)), ((387173/500000),1), ((138899/1000000),(99533/200000)), ((813/4000),(475343/1000000)), ((159247/200000),1)]
def cutGroup7 : List Cut := [⟨0,1,false,(193279/500000)⟩, ⟨0,2,true,(84289/125000)⟩, ⟨1,1,true,(813/4000)⟩, ⟨1,5,true,(324021/500000)⟩, ⟨4,12,true,(813/4000)⟩, ⟨5,11,true,(138899/1000000)⟩, ⟨7,11,false,(99533/200000)⟩, ⟨8,4,true,(302201/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((203729/500000),(573787/1000000)), ((813/4000),(193279/500000)), ((84289/125000),(871923/1000000)), ((57409/100000),(432511/500000)), ((302201/500000),(872801/1000000)), ((324021/500000),(861101/1000000)), ((69201/250000),(466103/1000000)), ((139081/1000000),(172607/500000)), ((264543/500000),(220/251)), ((3398/15625),(629921/1000000)), ((20853/25000),1), ((138899/1000000),(93433/200000)), ((813/4000),(471649/1000000)), ((209139/250000),1)]
def cutGroup8 : List Cut := [⟨8,12,false,(471649/1000000)⟩, ⟨9,2,false,(871923/1000000)⟩, ⟨9,10,true,(20853/25000)⟩, ⟨11,5,false,(861101/1000000)⟩, ⟨11,13,true,(209139/250000)⟩, ⟨12,7,true,(139081/1000000)⟩, ⟨13,11,false,(93433/200000)⟩, ⟨18,9,true,(3398/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((203729/500000),(573787/1000000)), ((813/4000),(193279/500000)), ((84289/125000),(871923/1000000)), ((57409/100000),(432511/500000)), ((302201/500000),(872801/1000000)), ((324021/500000),(861101/1000000)), ((237/800),(432123/1000000)), ((139081/1000000),(28497/100000)), ((140229/250000),(869679/1000000)), ((27159/100000),(60681/100000)), ((20853/25000),1), ((138899/1000000),(93433/200000)), ((813/4000),(471649/1000000)), ((209139/250000),1)]
def cutGroup9 : List Cut := [⟨43,8,false,(871923/1000000)⟩, ⟨44,8,false,(869679/1000000)⟩, ⟨45,9,true,(27159/100000)⟩, ⟨24,7,false,(28497/100000)⟩, ⟨25,6,false,(432123/1000000)⟩, ⟨27,6,true,(237/800)⟩, ⟨29,8,true,(140229/250000)⟩, ⟨29,9,false,(60681/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((203729/500000),(573787/1000000)), ((813/4000),(193279/500000)), ((84289/125000),(174239/200000)), ((57409/100000),(860767/1000000)), ((302201/500000),(174239/200000)), ((324021/500000),(860767/1000000)), ((237/800),(432123/1000000)), ((139081/1000000),(28497/100000)), ((140229/250000),(869679/1000000)), ((27159/100000),(60681/100000)), ((20853/25000),1), ((139081/1000000),(93433/200000)), ((102579/500000),(471649/1000000)), ((209139/250000),1)]
def cutGroup10 : List Cut := [⟨31,3,false,(861101/1000000)⟩, ⟨32,4,false,(871923/1000000)⟩, ⟨33,11,true,(139081/1000000)⟩, ⟨34,2,false,(174239/200000)⟩, ⟨35,4,false,(174239/200000)⟩, ⟨36,3,false,(860767/1000000)⟩, ⟨37,5,false,(860767/1000000)⟩, ⟨38,12,true,(102579/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((83779/200000),(573001/1000000)), ((52617/250000),(76857/200000)), ((173017/250000),(174239/200000)), ((58743/100000),(860767/1000000)), ((627803/1000000),(174239/200000)), ((324021/500000),(860767/1000000)), ((237/800),(432123/1000000)), ((139081/1000000),(28497/100000)), ((140229/250000),(869679/1000000)), ((27159/100000),(60681/100000)), ((20853/25000),1), ((139081/1000000),(93433/200000)), ((102579/500000),(471649/1000000)), ((209139/250000),1)]
def cutGroup11 : List Cut := [⟨39,1,true,(102579/500000)⟩, ⟨40,0,false,(573001/1000000)⟩, ⟨40,4,true,(627803/1000000)⟩, ⟨41,3,true,(58743/100000)⟩, ⟨0,0,true,(83779/200000)⟩, ⟨0,1,false,(76857/200000)⟩, ⟨0,2,true,(173017/250000)⟩, ⟨1,1,true,(52617/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((83779/200000),(573001/1000000)), ((52617/250000),(76857/200000)), ((173017/250000),(217709/250000)), ((58743/100000),(860767/1000000)), ((627803/1000000),(174239/200000)), ((330451/500000),(429623/500000)), ((237/800),(432123/1000000)), ((139081/1000000),(28497/100000)), ((140229/250000),(869679/1000000)), ((27159/100000),(60681/100000)), ((26577/31250),1), ((70377/500000),(93433/200000)), ((52617/250000),(470043/1000000)), ((849573/1000000),1)]
def cutGroup12 : List Cut := [⟨1,5,true,(330451/500000)⟩, ⟨4,12,true,(52617/250000)⟩, ⟨5,11,true,(70377/500000)⟩, ⟨8,12,false,(470043/1000000)⟩, ⟨9,2,false,(217709/250000)⟩, ⟨9,10,true,(26577/31250)⟩, ⟨11,5,false,(429623/500000)⟩, ⟨11,13,true,(849573/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((83779/200000),(573001/1000000)), ((52617/250000),(37501/100000)), ((173017/250000),(217709/250000)), ((58743/100000),(860767/1000000)), ((627803/1000000),(174239/200000)), ((330451/500000),(429623/500000)), ((237/800),(423373/1000000)), ((14083/100000),(135639/500000)), ((140229/250000),(853849/1000000)), ((277093/1000000),(600811/1000000)), ((26577/31250),1), ((70377/500000),(112979/250000)), ((52617/250000),(470043/1000000)), ((849573/1000000),1)]
def cutGroup13 : List Cut := [⟨12,7,true,(14083/100000)⟩, ⟨13,11,false,(112979/250000)⟩, ⟨44,8,false,(853849/1000000)⟩, ⟨45,9,true,(277093/1000000)⟩, ⟨22,9,false,(600811/1000000)⟩, ⟨24,7,false,(135639/500000)⟩, ⟨25,6,false,(423373/1000000)⟩, ⟨27,1,false,(37501/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((83779/200000),(573001/1000000)), ((52617/250000),(37501/100000)), ((173017/250000),(870549/1000000)), ((58743/100000),(429623/500000)), ((627803/1000000),(870549/1000000)), ((330451/500000),(429623/500000)), ((75867/250000),(423373/1000000)), ((14083/100000),(135639/500000)), ((8948/15625),(853849/1000000)), ((277093/1000000),(583639/1000000)), ((26577/31250),1), ((14083/100000),(112979/250000)), ((52617/250000),(470043/1000000)), ((849573/1000000),1)]
def cutGroup14 : List Cut := [⟨27,6,true,(75867/250000)⟩, ⟨29,8,true,(8948/15625)⟩, ⟨29,9,false,(583639/1000000)⟩, ⟨31,3,false,(429623/500000)⟩, ⟨32,4,false,(217709/250000)⟩, ⟨33,11,true,(14083/100000)⟩, ⟨34,2,false,(870549/1000000)⟩, ⟨35,4,false,(870549/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨36,3,false,(859109/1000000)⟩, ⟨37,5,false,(859109/1000000)⟩, ⟨38,12,true,(10563/50000)⟩, ⟨39,1,true,(10563/50000)⟩, ⟨39,5,true,(83361/125000)⟩, ⟨40,0,false,(143171/250000)⟩, ⟨40,4,true,(640159/1000000)⟩, ⟨41,3,true,(4739/8000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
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
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact coordinate_bounds p hs hstate34

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-70633642189/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-270845123243/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-23670604763/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) true) := by
    apply Bracket.fact_intro (0,6,8) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
            [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((-7817731043/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-36925495653/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-153417256343/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((91553886421/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-117865530893/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-112463333239/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-127306615149/500000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-97843384611/1000000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-364063207651/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-60976604823/200000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-168877797/4000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-113916790667/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-56866654703/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-219314873221/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,8,7) true
    change 0 < sarea (W 0) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,8,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 4) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb19 := (Bracket.fact (2,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 2) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 9 2 true
            [(-1,[1, 13]), (1,[2, 13])] ((659289/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 3) (W 9) (W 2) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) false
    exact h
  let tb20 := (Bracket.fact (3,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (3,5,9), false, (659289/1000000)⟩, ⟨areaIndex (3,5,6), false, (567081/1000000)⟩, ⟨areaIndex (3,4,9), false, (90124810009/125000000000)⟩, ⟨areaIndex (2,1,9), false, (456653705597/1000000000000)⟩, ⟨areaIndex (2,5,9), false, (659289/1000000)⟩, ⟨areaIndex (2,5,1), false, (800732014751/1000000000000)⟩, ⟨areaIndex (2,4,9), false, (39437/50000)⟩, ⟨areaIndex (2,3,9), false, (659289/1000000)⟩, ⟨areaIndex (2,3,6), false, (89425300671/500000000000)⟩, ⟨areaIndex (2,3,1), false, (566401113501/1000000000000)⟩, ⟨areaIndex (2,3,4), false, (566401113501/1000000000000)⟩, ⟨areaIndex (0,1,6), false, (93187360911/500000000000)⟩, ⟨areaIndex (0,5,9), false, (76623226869/200000000000)⟩, ⟨areaIndex (0,5,1), false, (191613928743/500000000000)⟩, ⟨areaIndex (0,3,4), false, (32881239893/40000000000)⟩, ⟨areaIndex (0,2,9), false, (107358469643/250000000000)⟩, ⟨areaIndex (0,2,7), false, (246546947633/500000000000)⟩, ⟨areaIndex (0,2,6), false, (44695977893/250000000000)⟩, ⟨areaIndex (0,2,5), false, (164699314169/250000000000)⟩, ⟨areaIndex (0,2,4), false, (2720384957/4000000000)⟩, ⟨areaIndex (0,2,3), false, (94391065419/250000000000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (177171067203/500000000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (60976604823/200000000000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (647472510919/1000000000000)⟩, ⟨areaIndex (3,4,9), true, (347227816173/1000000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (602020782363/1000000000000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (8895963599/50000000000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (63894487987/100000000000)⟩, ⟨areaIndex (2,4,5), true, (199267985249/1000000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (158529/500000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (36925495653/250000000000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (270845123243/1000000000000)⟩, ⟨areaIndex (0,3,9), true, (78152809573/250000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (165585136561/250000000000)⟩, ⟨areaIndex (0,3,4), true, (3368468479/6250000000)⟩, ⟨areaIndex (0,2,9), true, (8974039599/50000000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (659289/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((659289/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (567081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((567081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (90124810009/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((90124810009/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (456653705597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((456653705597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (659289/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((659289/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (800732014751/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((800732014751/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (39437/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((39437/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (659289/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((659289/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (89425300671/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((89425300671/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (566401113501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((566401113501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (566401113501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((566401113501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (93187360911/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((93187360911/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (76623226869/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((76623226869/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (191613928743/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((191613928743/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (32881239893/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((32881239893/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (107358469643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((107358469643/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (246546947633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((246546947633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (44695977893/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((44695977893/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (164699314169/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((164699314169/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2720384957/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2720384957/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (94391065419/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((94391065419/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (177171067203/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-177171067203/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (60976604823/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-60976604823/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (647472510919/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-647472510919/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (347227816173/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-347227816173/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (602020782363/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-602020782363/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (8895963599/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-8895963599/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (63894487987/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-63894487987/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (199267985249/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-199267985249/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (158529/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-158529/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (36925495653/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-36925495653/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (270845123243/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-270845123243/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (78152809573/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-78152809573/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (165585136561/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-165585136561/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3368468479/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3368468479/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (8974039599/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-8974039599/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (2,3,8,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨2,3,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨0,2,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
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
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 54, 40], ⟨areaIndex (0,2,5), true, (91369/200000)⟩⟩, ⟨.polynomial 0, [19, 61, 41], ⟨areaIndex (0,5,6), false, (236399/500000)⟩⟩, ⟨.polynomial 1, [44, 38, 26], ⟨areaIndex (2,4,9), true, (490883/1000000)⟩⟩, ⟨.polynomial 2, [43, 42, 25], ⟨areaIndex (2,5,1), true, (270171/500000)⟩⟩, ⟨.polynomial 3, [8, 44, 40], ⟨areaIndex (5,6,9), false, (473289/1000000)⟩⟩, ⟨.polynomial 4, [4, 61, 65, 62, 25], ⟨areaIndex (0,5,6), true, (34459/125000)⟩⟩, ⟨.polynomial 5, [5, 57, 67, 59, 21], ⟨areaIndex (0,5,1), true, (29769/250000)⟩⟩, ⟨.polynomial 6, [64, 59, 63, 0, 5], ⟨areaIndex (0,3,1), true, (30741/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,1), true, (30741/200000)⟩, ⟨areaIndex (0,5,1), true, (29769/250000)⟩, ⟨areaIndex (0,5,6), true, (34459/125000)⟩, ⟨areaIndex (5,6,9), false, (473289/1000000)⟩, ⟨areaIndex (2,5,1), true, (270171/500000)⟩, ⟨areaIndex (2,4,9), true, (490883/1000000)⟩, ⟨areaIndex (0,5,6), false, (236399/500000)⟩, ⟨areaIndex (0,2,5), true, (91369/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [7, 44, 67, 48, 25], ⟨areaIndex (2,5,9), true, (82751/250000)⟩⟩, ⟨.polynomial 8, [53, 48, 52, 49, 14], ⟨areaIndex (2,4,6), true, (97353/1000000)⟩⟩, ⟨.polynomial 9, [6, 46, 50, 48, 14], ⟨areaIndex (2,1,6), true, (50659/500000)⟩⟩, ⟨.polynomial 10, [69, 38, 66, 44, 13], ⟨areaIndex (0,3,7), true, (109841/1000000)⟩⟩, ⟨.polynomial 11, [73, 33, 63, 8, 15], ⟨areaIndex (0,5,1), true, (128983/1000000)⟩⟩, ⟨.polynomial 12, [5, 34, 64, 43, 26], ⟨areaIndex (3,1,9), true, (97213/500000)⟩⟩, ⟨.polynomial 13, [74, 43, 70, 51, 22], ⟨areaIndex (0,6,7), true, (96717/1000000)⟩⟩, ⟨.polynomial 14, [5, 70, 51, 73, 12, 71, 35], ⟨areaIndex (4,6,9), true, (33427/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,6,9), true, (33427/100000)⟩, ⟨areaIndex (0,6,7), true, (96717/1000000)⟩, ⟨areaIndex (3,1,9), true, (97213/500000)⟩, ⟨areaIndex (0,5,1), true, (128983/1000000)⟩, ⟨areaIndex (0,3,7), true, (109841/1000000)⟩, ⟨areaIndex (2,1,6), true, (50659/500000)⟩, ⟨areaIndex (2,4,6), true, (97353/1000000)⟩, ⟨areaIndex (2,5,9), true, (82751/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 71, 52, 73, 7, 72, 36], ⟨areaIndex (5,6,9), true, (321677/1000000)⟩⟩, ⟨.polynomial 16, [54, 72, 52, 73, 53, 5, 37], ⟨areaIndex (6,7,9), true, (86389/500000)⟩⟩, ⟨.polynomial 17, [66, 70, 52, 78, 61, 74, 27], ⟨areaIndex (0,4,6), true, (24957/100000)⟩⟩, ⟨.polynomial 18, [75, 16, 69, 67, 74, 9, 38], ⟨areaIndex (3,6,9), true, (172467/1000000)⟩⟩, ⟨.polynomial 19, [80, 14, 60], ⟨areaIndex (0,2,5), true, (57709/125000)⟩⟩, ⟨.polynomial 20, [81, 6, 58], ⟨areaIndex (0,2,7), true, (282717/1000000)⟩⟩, ⟨.polynomial 21, [30, 62, 23], ⟨areaIndex (2,3,5), false, (163233/250000)⟩⟩, ⟨.polynomial 22, [69, 59, 3], ⟨areaIndex (2,3,9), true, (358467/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,9), true, (358467/1000000)⟩, ⟨areaIndex (2,3,5), false, (163233/250000)⟩, ⟨areaIndex (0,2,7), true, (282717/1000000)⟩, ⟨areaIndex (0,2,5), true, (57709/125000)⟩, ⟨areaIndex (3,6,9), true, (172467/1000000)⟩, ⟨areaIndex (0,4,6), true, (24957/100000)⟩, ⟨areaIndex (6,7,9), true, (86389/500000)⟩, ⟨areaIndex (5,6,9), true, (321677/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [14, 60, 8], ⟨areaIndex (2,4,9), true, (524623/1000000)⟩⟩, ⟨.polynomial 24, [65, 14, 47], ⟨areaIndex (2,5,1), true, (27433/50000)⟩⟩, ⟨.polynomial 25, [66, 62, 9], ⟨areaIndex (2,5,9), true, (507677/1000000)⟩⟩, ⟨.polynomial 26, [64, 63, 9], ⟨areaIndex (2,7,9), true, (179389/500000)⟩⟩, ⟨.polynomial 27, [90, 44], ⟨areaIndex (2,3,7), true, (144519/1000000)⟩⟩, ⟨.polynomial 28, [7, 49], ⟨areaIndex (0,3,7), true, (178373/1000000)⟩⟩, ⟨.polynomial 29, [3, 48], ⟨areaIndex (0,5,9), true, (9037/50000)⟩⟩, ⟨.polynomial 30, [3, 47], ⟨areaIndex (0,7,9), true, (46461/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,7,9), true, (46461/250000)⟩, ⟨areaIndex (0,5,9), true, (9037/50000)⟩, ⟨areaIndex (0,3,7), true, (178373/1000000)⟩, ⟨areaIndex (2,3,7), true, (144519/1000000)⟩, ⟨areaIndex (2,7,9), true, (179389/500000)⟩, ⟨areaIndex (2,5,9), true, (507677/1000000)⟩, ⟨areaIndex (2,5,1), true, (27433/50000)⟩, ⟨areaIndex (2,4,9), true, (524623/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [26, 27], ⟨areaIndex (0,6,9), true, (37033/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [53, 79, 89, 93, 12, 90], ⟨areaIndex (0,5,6), true, (276861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [54, 80, 90, 94, 21, 8, 64], ⟨areaIndex (5,1,6), true, (90017/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [55, 81, 91, 95, 3, 7, 62], ⟨areaIndex (6,7,9), true, (90667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [46, 69, 77, 7, 11, 67], ⟨areaIndex (4,7,9), true, (143153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 17, 73, 83, 98, 29, 88], ⟨areaIndex (0,1,6), true, (101563/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [42, 21, 74, 78, 56, 7], ⟨areaIndex (0,5,6), false, (447441/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [43, 22, 75, 79, 86, 15], ⟨areaIndex (2,3,6), true, (9529/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,6), true, (9529/100000)⟩, ⟨areaIndex (0,5,6), false, (447441/1000000)⟩, ⟨areaIndex (0,1,6), true, (101563/1000000)⟩, ⟨areaIndex (4,7,9), true, (143153/1000000)⟩, ⟨areaIndex (6,7,9), true, (90667/500000)⟩, ⟨areaIndex (5,1,6), true, (90017/250000)⟩, ⟨areaIndex (0,5,6), true, (276861/1000000)⟩, ⟨areaIndex (0,6,9), true, (37033/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 23, 76, 80, 84, 15], ⟨areaIndex (2,4,6), true, (3191/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [45, 24, 77, 81, 15, 79], ⟨areaIndex (2,1,6), true, (25623/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [46, 25, 78, 82, 19, 42], ⟨areaIndex (3,5,6), false, (140797/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [47, 26, 79, 83, 52, 73, 29], ⟨areaIndex (3,1,6), false, (35981/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [48, 27, 80, 84, 49, 65], ⟨areaIndex (5,1,6), false, (56171/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,6, false⟩, [47, 8, 72, 78, 101, 26, 12], ⟨areaIndex (0,6,7), true, (60153/500000)⟩⟩, ⟨.polynomial 0, [106, 12, 86], ⟨areaIndex (0,2,5), true, (462861/1000000)⟩⟩, ⟨.polynomial 32, [107, 1, 84], ⟨areaIndex (0,2,7), true, (153153/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,7), true, (153153/500000)⟩, ⟨areaIndex (0,2,5), true, (462861/1000000)⟩, ⟨areaIndex (0,6,7), true, (60153/500000)⟩, ⟨areaIndex (5,1,6), false, (56171/100000)⟩, ⟨areaIndex (3,1,6), false, (35981/125000)⟩, ⟨areaIndex (3,5,6), false, (140797/250000)⟩, ⟨areaIndex (2,1,6), true, (25623/250000)⟩, ⟨areaIndex (2,4,6), true, (3191/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [19, 89, 81], ⟨areaIndex (2,3,4), true, (330519/1000000)⟩⟩, ⟨.polynomial 34, [9, 85, 29], ⟨areaIndex (2,3,9), true, (360757/1000000)⟩⟩, ⟨.polynomial 1, [9, 86, 34], ⟨areaIndex (2,4,9), true, (264691/500000)⟩⟩, ⟨.polynomial 2, [91, 9, 16], ⟨areaIndex (2,5,1), true, (13889/25000)⟩⟩, ⟨.polynomial 35, [89, 88, 16], ⟨areaIndex (2,7,9), true, (183667/500000)⟩⟩, ⟨.polynomial 4, [6, 109, 113, 110, 73], ⟨areaIndex (0,5,6), true, (138577/500000)⟩⟩, ⟨.polynomial 5, [7, 105, 115, 23, 69], ⟨areaIndex (0,5,1), true, (6969/50000)⟩⟩, ⟨.polynomial 6, [112, 17, 111, 0, 16], ⟨areaIndex (0,3,1), true, (11207/62500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,1), true, (11207/62500)⟩, ⟨areaIndex (0,5,1), true, (6969/50000)⟩, ⟨areaIndex (0,5,6), true, (138577/500000)⟩, ⟨areaIndex (2,7,9), true, (183667/500000)⟩, ⟨areaIndex (2,5,1), true, (13889/25000)⟩, ⟨areaIndex (2,4,9), true, (264691/500000)⟩, ⟨areaIndex (2,3,9), true, (360757/1000000)⟩, ⟨areaIndex (2,3,4), true, (330519/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [103, 92, 6, 96, 60], ⟨areaIndex (2,3,6), true, (95613/1000000)⟩⟩, ⟨.polynomial 37, [101, 93, 6, 97, 61], ⟨areaIndex (2,4,6), true, (1606/15625)⟩⟩, ⟨.polynomial 9, [6, 94, 98, 96, 62], ⟨areaIndex (2,1,6), true, (20693/200000)⟩⟩, ⟨.polynomial 12, [3, 80, 110, 89, 72], ⟨areaIndex (3,1,9), true, (627/3125)⟩⟩, ⟨.polynomial 14, [2, 115, 96, 118, 9, 116, 80], ⟨areaIndex (4,6,9), true, (1393/4000)⟩⟩, ⟨.polynomial 38, [9, 117, 2, 118, 101, 5, 81], ⟨areaIndex (5,1,6), true, (362513/1000000)⟩⟩, ⟨.polynomial 15, [102, 117, 98, 119, 35, 118, 82], ⟨areaIndex (5,6,9), true, (182597/500000)⟩⟩, ⟨.polynomial 15, [103, 118, 99, 120, 36, 119, 58], ⟨areaIndex (0,2,3), true, (72833/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,3), true, (72833/250000)⟩, ⟨areaIndex (5,6,9), true, (182597/500000)⟩, ⟨areaIndex (5,1,6), true, (362513/1000000)⟩, ⟨areaIndex (4,6,9), true, (1393/4000)⟩, ⟨areaIndex (3,1,9), true, (627/3125)⟩, ⟨areaIndex (2,1,6), true, (20693/200000)⟩, ⟨areaIndex (2,4,6), true, (1606/15625)⟩, ⟨areaIndex (2,3,6), true, (95613/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 16, [101, 119, 11, 120, 100, 34, 84], ⟨areaIndex (6,7,9), true, (211417/1000000)⟩⟩, ⟨.polynomial 18, [121, 14, 32, 16, 120, 7, 84], ⟨areaIndex (3,6,9), true, (95813/500000)⟩⟩, ⟨.polynomial 19, [126, 12, 106], ⟨areaIndex (0,2,5), true, (231577/500000)⟩⟩, ⟨.polynomial 39, [123, 78, 23], ⟨areaIndex (0,3,1), false, (381223/1000000)⟩⟩, ⟨.polynomial 21, [76, 108, 25], ⟨areaIndex (2,3,5), false, (649039/1000000)⟩⟩, ⟨.polynomial 22, [12, 105, 3], ⟨areaIndex (2,3,9), true, (380239/1000000)⟩⟩, ⟨.polynomial 23, [12, 106, 9], ⟨areaIndex (2,4,9), true, (272017/500000)⟩⟩, ⟨.polynomial 24, [111, 12, 9], ⟨areaIndex (2,5,1), true, (279489/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,5,1), true, (279489/500000)⟩, ⟨areaIndex (2,4,9), true, (272017/500000)⟩, ⟨areaIndex (2,3,9), true, (380239/1000000)⟩, ⟨areaIndex (2,3,5), false, (649039/1000000)⟩, ⟨areaIndex (0,3,1), false, (381223/1000000)⟩, ⟨areaIndex (0,2,5), true, (231577/500000)⟩, ⟨areaIndex (3,6,9), true, (95813/500000)⟩, ⟨areaIndex (6,7,9), true, (211417/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [112, 108, 9], ⟨areaIndex (2,5,9), true, (275597/500000)⟩⟩, ⟨.polynomial 26, [110, 109, 8], ⟨areaIndex (2,7,9), true, (397417/1000000)⟩⟩, ⟨.polynomial 27, [10, 90], ⟨areaIndex (2,3,7), true, (150907/1000000)⟩⟩, ⟨.polynomial 28, [27, 95], ⟨areaIndex (0,3,7), true, (38651/200000)⟩⟩, ⟨.polynomial 40, [13, 37], ⟨areaIndex (0,5,9), true, (25683/125000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (0,5,1), false, (381223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [98, 21, 134, 138, 11, 135], ⟨areaIndex (0,5,6), true, (138613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [99, 22, 135, 139, 31, 3], ⟨areaIndex (0,6,7), true, (123049/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,6,7), true, (123049/1000000)⟩, ⟨areaIndex (0,5,6), true, (138613/500000)⟩, ⟨areaIndex (0,5,1), false, (381223/1000000)⟩, ⟨areaIndex (0,5,9), true, (25683/125000)⟩, ⟨areaIndex (0,3,7), true, (38651/200000)⟩, ⟨areaIndex (2,3,7), true, (150907/1000000)⟩, ⟨areaIndex (2,7,9), true, (397417/1000000)⟩, ⟨areaIndex (2,5,9), true, (275597/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [100, 23, 136, 140, 25, 8, 110], ⟨areaIndex (5,1,6), true, (91971/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [101, 24, 137, 141, 132, 119, 21], ⟨areaIndex (1,6,9), true, (14043/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [89, 16, 118, 25, 143, 26, 133], ⟨areaIndex (0,1,6), true, (4207/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [87, 20, 119, 123, 101, 6], ⟨areaIndex (0,5,6), false, (221977/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [88, 21, 120, 124, 131, 14], ⟨areaIndex (2,3,6), true, (98361/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [89, 22, 121, 125, 129, 14], ⟨areaIndex (2,4,6), true, (2097/20000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [90, 23, 122, 126, 14, 124], ⟨areaIndex (2,1,6), true, (103947/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [91, 24, 123, 127, 18, 87], ⟨areaIndex (3,5,6), false, (140153/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,5,6), false, (140153/250000)⟩, ⟨areaIndex (2,1,6), true, (103947/1000000)⟩, ⟨areaIndex (2,4,6), true, (2097/20000)⟩, ⟨areaIndex (2,3,6), true, (98361/1000000)⟩, ⟨areaIndex (0,5,6), false, (221977/500000)⟩, ⟨areaIndex (0,1,6), true, (4207/40000)⟩, ⟨areaIndex (1,6,9), true, (14043/100000)⟩, ⟨areaIndex (5,1,6), true, (91971/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [92, 25, 124, 128, 97, 118, 28], ⟨areaIndex (3,1,6), false, (71743/250000)⟩⟩, ⟨.polynomial 0, [149, 10, 129], ⟨areaIndex (0,2,5), true, (231613/500000)⟩⟩, ⟨.polynomial 32, [150, 10, 127], ⟨areaIndex (0,2,7), true, (309049/1000000)⟩⟩, ⟨.polynomial 33, [16, 132, 124], ⟨areaIndex (2,3,4), true, (336907/1000000)⟩⟩, ⟨.polynomial 34, [7, 128, 26], ⟨areaIndex (2,3,9), true, (382987/1000000)⟩⟩, ⟨.polynomial 1, [7, 129, 32], ⟨areaIndex (2,4,9), true, (5461/10000)⟩⟩, ⟨.polynomial 2, [134, 7, 13], ⟨areaIndex (2,5,1), true, (564831/1000000)⟩⟩, ⟨.polynomial 4, [5, 151, 155, 152, 115], ⟨areaIndex (0,5,6), true, (69311/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,6), true, (69311/250000)⟩, ⟨areaIndex (2,5,1), true, (564831/1000000)⟩, ⟨areaIndex (2,4,9), true, (5461/10000)⟩, ⟨areaIndex (2,3,9), true, (382987/1000000)⟩, ⟨areaIndex (2,3,4), true, (336907/1000000)⟩, ⟨areaIndex (0,2,7), true, (309049/1000000)⟩, ⟨areaIndex (0,2,5), true, (231613/500000)⟩, ⟨areaIndex (3,1,6), false, (71743/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 42, [156, 20, 5, 152, 116], ⟨areaIndex (0,6,7), true, (4949/40000)⟩⟩, ⟨.polynomial 5, [7, 148, 158, 20, 112], ⟨areaIndex (0,5,1), true, (72407/500000)⟩⟩, ⟨.polynomial 6, [155, 15, 154, 0, 14], ⟨areaIndex (0,3,1), true, (187247/1000000)⟩⟩, ⟨.polynomial 43, [7, 26, 6, 143, 105], ⟨areaIndex (2,3,5), true, (166099/500000)⟩⟩, ⟨.polynomial 36, [0, 136, 7, 140, 104], ⟨areaIndex (2,3,6), true, (25221/250000)⟩⟩, ⟨.polynomial 37, [145, 137, 7, 141, 105], ⟨areaIndex (2,4,6), true, (52571/500000)⟩⟩, ⟨.polynomial 9, [7, 138, 142, 140, 106], ⟨areaIndex (2,1,6), true, (104773/1000000)⟩⟩, ⟨.polynomial 12, [4, 124, 154, 133, 25], ⟨areaIndex (3,1,9), true, (203631/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,1,9), true, (203631/1000000)⟩, ⟨areaIndex (2,1,6), true, (104773/1000000)⟩, ⟨areaIndex (2,4,6), true, (52571/500000)⟩, ⟨areaIndex (2,3,6), true, (25221/250000)⟩, ⟨areaIndex (2,3,5), true, (166099/500000)⟩, ⟨areaIndex (0,3,1), true, (187247/1000000)⟩, ⟨areaIndex (0,5,1), true, (72407/500000)⟩, ⟨areaIndex (0,6,7), true, (4949/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [2, 159, 140, 162, 10, 160, 124], ⟨areaIndex (4,6,9), true, (4429/12500)⟩⟩, ⟨.polynomial 38, [10, 161, 2, 162, 145, 6, 125], ⟨areaIndex (5,1,6), true, (184523/500000)⟩⟩, ⟨.polynomial 15, [146, 161, 142, 163, 33, 162, 126], ⟨areaIndex (5,6,9), true, (375913/1000000)⟩⟩, ⟨.polynomial 15, [147, 162, 143, 164, 34, 163, 102], ⟨areaIndex (0,2,3), true, (299883/1000000)⟩⟩, ⟨.polynomial 16, [145, 163, 34, 164, 144, 32, 128], ⟨areaIndex (6,7,9), true, (55623/250000)⟩⟩, ⟨.polynomial 44, [10, 7, 26, 17, 165, 152, 128], ⟨areaIndex (3,1,6), true, (84211/500000)⟩⟩, ⟨.polynomial 45, [0, 37, 28, 10, 6, 150, 115], ⟨areaIndex (3,6,9), true, (39569/200000)⟩⟩, ⟨.polynomial 19, [171, 15, 151], ⟨areaIndex (0,2,5), true, (115811/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,5), true, (115811/250000)⟩, ⟨areaIndex (3,6,9), true, (39569/200000)⟩, ⟨areaIndex (3,1,6), true, (84211/500000)⟩, ⟨areaIndex (6,7,9), true, (55623/250000)⟩, ⟨areaIndex (0,2,3), true, (299883/1000000)⟩, ⟨areaIndex (5,6,9), true, (375913/1000000)⟩, ⟨areaIndex (5,1,6), true, (184523/500000)⟩, ⟨areaIndex (4,6,9), true, (4429/12500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 20, [172, 15, 149], ⟨areaIndex (0,2,7), true, (12389/40000)⟩⟩, ⟨.polynomial 39, [169, 124, 24], ⟨areaIndex (0,3,1), false, (380347/1000000)⟩⟩, ⟨.polynomial 21, [122, 154, 26], ⟨areaIndex (2,3,5), false, (646463/1000000)⟩⟩, ⟨.polynomial 22, [14, 151, 4], ⟨areaIndex (2,3,9), true, (391729/1000000)⟩⟩, ⟨.polynomial 23, [14, 152, 11], ⟨areaIndex (2,4,9), true, (276231/500000)⟩⟩, ⟨.polynomial 24, [157, 14, 11], ⟨areaIndex (2,5,1), true, (566819/1000000)⟩⟩, ⟨.polynomial 25, [158, 154, 11], ⟨areaIndex (2,5,9), true, (561913/1000000)⟩⟩, ⟨.polynomial 26, [156, 155, 10], ⟨areaIndex (2,7,9), true, (102123/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,7,9), true, (102123/250000)⟩, ⟨areaIndex (2,5,9), true, (561913/1000000)⟩, ⟨areaIndex (2,5,1), true, (566819/1000000)⟩, ⟨areaIndex (2,4,9), true, (276231/500000)⟩, ⟨areaIndex (2,3,9), true, (391729/1000000)⟩, ⟨areaIndex (2,3,5), false, (646463/1000000)⟩, ⟨areaIndex (0,3,1), false, (380347/1000000)⟩, ⟨areaIndex (0,2,7), true, (12389/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [12, 136], ⟨areaIndex (2,3,7), true, (155337/1000000)⟩⟩, ⟨.polynomial 28, [8, 141], ⟨areaIndex (0,3,7), true, (195413/1000000)⟩⟩, ⟨.polynomial 40, [15, 38], ⟨areaIndex (0,5,9), true, (212777/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (0,5,1), false, (380347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [144, 23, 180, 184, 12, 181], ⟨areaIndex (0,5,6), true, (277249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [145, 24, 181, 185, 12, 3], ⟨areaIndex (0,6,7), true, (124423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [146, 25, 182, 186, 28, 8, 156], ⟨areaIndex (5,1,6), true, (372573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [147, 26, 183, 187, 178, 165, 23], ⟨areaIndex (1,6,9), true, (141167/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,6,9), true, (141167/1000000)⟩, ⟨areaIndex (5,1,6), true, (372573/1000000)⟩, ⟨areaIndex (0,6,7), true, (124423/1000000)⟩, ⟨areaIndex (0,5,6), true, (277249/1000000)⟩, ⟨areaIndex (0,5,1), false, (380347/1000000)⟩, ⟨areaIndex (0,5,9), true, (212777/1000000)⟩, ⟨areaIndex (0,3,7), true, (195413/1000000)⟩, ⟨areaIndex (2,3,7), true, (155337/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [135, 17, 164, 27, 189, 29, 179], ⟨areaIndex (0,1,6), true, (53147/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [133, 22, 165, 169, 147, 6], ⟨areaIndex (0,5,6), false, (221461/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [134, 23, 166, 170, 30, 14], ⟨areaIndex (2,3,6), true, (102117/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [135, 24, 167, 171, 175, 14], ⟨areaIndex (2,4,6), true, (106039/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [136, 25, 168, 172, 14, 170], ⟨areaIndex (2,1,6), true, (105053/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [137, 26, 169, 173, 18, 133], ⟨areaIndex (3,5,6), false, (8734/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [138, 27, 170, 174, 143, 164, 30], ⟨areaIndex (3,1,6), false, (5731/20000)⟩⟩, ⟨.polynomial 0, [195, 10, 175], ⟨areaIndex (0,2,5), true, (463249/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,2,5), true, (463249/1000000)⟩, ⟨areaIndex (3,1,6), false, (5731/20000)⟩, ⟨areaIndex (3,5,6), false, (8734/15625)⟩, ⟨areaIndex (2,1,6), true, (105053/1000000)⟩, ⟨areaIndex (2,4,6), true, (106039/1000000)⟩, ⟨areaIndex (2,3,6), true, (102117/1000000)⟩, ⟨areaIndex (0,5,6), false, (221461/500000)⟩, ⟨areaIndex (0,1,6), true, (53147/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [196, 10, 173], ⟨areaIndex (0,2,7), true, (310423/1000000)⟩⟩, ⟨.polynomial 33, [16, 178, 170], ⟨areaIndex (2,3,4), true, (341337/1000000)⟩⟩, ⟨.polynomial 34, [7, 174, 27], ⟨areaIndex (2,3,9), true, (196481/500000)⟩⟩, ⟨.polynomial 1, [7, 175, 34], ⟨areaIndex (2,4,9), true, (553359/1000000)⟩⟩, ⟨.polynomial 2, [180, 7, 13], ⟨areaIndex (2,5,1), true, (285313/500000)⟩⟩, ⟨.polynomial 4, [5, 197, 201, 198, 161], ⟨areaIndex (0,5,6), true, (1109/4000)⟩⟩, ⟨.polynomial 42, [202, 20, 5, 198, 162], ⟨areaIndex (0,6,7), true, (24919/200000)⟩⟩, ⟨.polynomial 5, [7, 194, 204, 20, 158], ⟨areaIndex (0,5,1), true, (146403/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,5,1), true, (146403/1000000)⟩, ⟨areaIndex (0,6,7), true, (24919/200000)⟩, ⟨areaIndex (0,5,6), true, (1109/4000)⟩, ⟨areaIndex (2,5,1), true, (285313/500000)⟩, ⟨areaIndex (2,4,9), true, (553359/1000000)⟩, ⟨areaIndex (2,3,9), true, (196481/500000)⟩, ⟨areaIndex (2,3,4), true, (341337/1000000)⟩, ⟨areaIndex (0,2,7), true, (310423/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 6, [201, 15, 200, 0, 14], ⟨areaIndex (0,3,1), true, (18969/100000)⟩⟩, ⟨.polynomial 43, [7, 26, 6, 189, 151], ⟨areaIndex (2,3,5), true, (342453/1000000)⟩⟩, ⟨.polynomial 36, [0, 182, 7, 186, 150], ⟨areaIndex (2,3,6), true, (51869/500000)⟩⟩, ⟨.polynomial 37, [191, 183, 7, 187, 151], ⟨areaIndex (2,4,6), true, (53083/500000)⟩⟩, ⟨.polynomial 9, [7, 184, 188, 186, 152], ⟨areaIndex (2,1,6), true, (10559/100000)⟩⟩, ⟨.polynomial 12, [4, 170, 200, 179, 25], ⟨areaIndex (3,1,9), true, (204697/1000000)⟩⟩, ⟨.polynomial 46, [209, 171, 201, 31, 162], ⟨areaIndex (2,1,9), true, (17997/100000)⟩⟩, ⟨.polynomial 14, [3, 206, 187, 209, 11, 207, 171], ⟨areaIndex (4,6,9), true, (89239/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,6,9), true, (89239/250000)⟩, ⟨areaIndex (2,1,9), true, (17997/100000)⟩, ⟨areaIndex (3,1,9), true, (204697/1000000)⟩, ⟨areaIndex (2,1,6), true, (10559/100000)⟩, ⟨areaIndex (2,4,6), true, (53083/500000)⟩, ⟨areaIndex (2,3,6), true, (51869/500000)⟩, ⟨areaIndex (2,3,5), true, (342453/1000000)⟩, ⟨areaIndex (0,3,1), true, (18969/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [173, 44, 1, 209, 33, 7, 157], ⟨areaIndex (0,3,9), true, (316809/1000000)⟩⟩, ⟨.polynomial 15, [148, 173, 189, 210, 34, 209, 193], ⟨areaIndex (0,3,9), false, (34861/50000)⟩⟩, ⟨.polynomial 15, [194, 1, 190, 211, 35, 210, 174], ⟨areaIndex (5,6,9), true, (379587/1000000)⟩⟩, ⟨.polynomial 15, [195, 2, 191, 212, 36, 211, 150], ⟨areaIndex (0,2,3), true, (151407/500000)⟩⟩, ⟨.polynomial 16, [193, 3, 36, 212, 192, 34, 176], ⟨areaIndex (6,7,9), true, (113393/500000)⟩⟩, ⟨.polynomial 44, [12, 9, 28, 19, 213, 200, 176], ⟨areaIndex (3,1,6), true, (42583/250000)⟩⟩, ⟨.polynomial 45, [0, 39, 30, 12, 8, 198, 163], ⟨areaIndex (3,6,9), true, (101839/500000)⟩⟩, ⟨.polynomial 19, [219, 17, 199], ⟨areaIndex (0,2,5), true, (1853/4000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,2,5), true, (1853/4000)⟩, ⟨areaIndex (3,6,9), true, (101839/500000)⟩, ⟨areaIndex (3,1,6), true, (42583/250000)⟩, ⟨areaIndex (6,7,9), true, (113393/500000)⟩, ⟨areaIndex (0,2,3), true, (151407/500000)⟩, ⟨areaIndex (5,6,9), true, (379587/1000000)⟩, ⟨areaIndex (0,3,9), false, (34861/50000)⟩, ⟨areaIndex (0,3,9), true, (316809/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [220, 17, 197], ⟨areaIndex (0,2,7), true, (62119/200000)⟩⟩, ⟨.polynomial 39, [217, 172, 26], ⟨areaIndex (0,3,1), false, (15197/40000)⟩⟩, ⟨.polynomial 21, [170, 202, 28], ⟨areaIndex (2,3,5), false, (644827/1000000)⟩⟩, ⟨.polynomial 22, [16, 199, 4], ⟨areaIndex (2,3,9), true, (12513/31250)⟩⟩, ⟨.polynomial 23, [16, 200, 12], ⟨areaIndex (2,4,9), true, (278061/500000)⟩⟩, ⟨.polynomial 24, [205, 16, 38], ⟨areaIndex (2,5,1), true, (571163/1000000)⟩⟩, ⟨.polynomial 25, [206, 202, 11], ⟨areaIndex (2,5,9), true, (565587/1000000)⟩⟩, ⟨.polynomial 26, [204, 203, 10], ⟨areaIndex (2,7,9), true, (206393/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,7,9), true, (206393/500000)⟩, ⟨areaIndex (2,5,9), true, (565587/1000000)⟩, ⟨areaIndex (2,5,1), true, (571163/1000000)⟩, ⟨areaIndex (2,4,9), true, (278061/500000)⟩, ⟨areaIndex (2,3,9), true, (12513/31250)⟩, ⟨areaIndex (2,3,5), false, (644827/1000000)⟩, ⟨areaIndex (0,3,1), false, (15197/40000)⟩, ⟨areaIndex (0,2,7), true, (62119/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [12, 184], ⟨areaIndex (2,3,7), true, (31371/200000)⟩⟩, ⟨.polynomial 28, [8, 189], ⟨areaIndex (0,3,7), true, (195961/1000000)⟩⟩, ⟨.polynomial 40, [15, 40], ⟨areaIndex (0,5,9), true, (215239/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (0,5,1), false, (15197/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [192, 25, 228, 232, 11, 2], ⟨areaIndex (0,6,7), true, (31193/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [193, 26, 229, 233, 29, 7, 203], ⟨areaIndex (5,1,6), true, (374449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [194, 27, 230, 234, 225, 23, 24], ⟨areaIndex (1,6,9), true, (70967/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [182, 16, 211, 28, 236, 30, 226], ⟨areaIndex (0,1,6), true, (106639/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,1,6), true, (106639/1000000)⟩, ⟨areaIndex (1,6,9), true, (70967/500000)⟩, ⟨areaIndex (5,1,6), true, (374449/1000000)⟩, ⟨areaIndex (0,6,7), true, (31193/250000)⟩, ⟨areaIndex (0,5,1), false, (15197/40000)⟩, ⟨areaIndex (0,5,9), true, (215239/1000000)⟩, ⟨areaIndex (0,3,7), true, (195961/1000000)⟩, ⟨areaIndex (2,3,7), true, (31371/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [180, 21, 212, 216, 194, 5], ⟨areaIndex (0,5,6), false, (17703/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [181, 22, 213, 217, 31, 13], ⟨areaIndex (2,3,6), true, (104789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [182, 23, 214, 218, 222, 13], ⟨areaIndex (2,4,6), true, (26639/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [183, 24, 215, 219, 13, 28], ⟨areaIndex (2,1,6), true, (21191/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [184, 25, 216, 220, 17, 180], ⟨areaIndex (3,5,6), false, (557963/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [185, 26, 217, 221, 190, 211, 31], ⟨areaIndex (3,1,6), false, (286399/1000000)⟩⟩, ⟨.polynomial 32, [242, 9, 219], ⟨areaIndex (0,2,7), true, (77693/250000)⟩⟩, ⟨.polynomial 33, [14, 224, 216], ⟨areaIndex (2,3,4), true, (68571/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,4), true, (68571/200000)⟩, ⟨areaIndex (0,2,7), true, (77693/250000)⟩, ⟨areaIndex (3,1,6), false, (286399/1000000)⟩, ⟨areaIndex (3,5,6), false, (557963/1000000)⟩, ⟨areaIndex (2,1,6), true, (21191/200000)⟩, ⟨areaIndex (2,4,6), true, (26639/250000)⟩, ⟨areaIndex (2,3,6), true, (104789/1000000)⟩, ⟨areaIndex (0,5,6), false, (17703/40000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [6, 220, 25], ⟨areaIndex (2,3,9), true, (401467/1000000)⟩⟩, ⟨.polynomial 1, [6, 221, 33], ⟨areaIndex (2,4,9), true, (17391/31250)⟩⟩, ⟨.polynomial 2, [226, 6, 12], ⟨areaIndex (2,5,1), true, (143351/250000)⟩⟩, ⟨.polynomial 42, [247, 17, 4, 243, 207], ⟨areaIndex (0,6,7), true, (7801/62500)⟩⟩, ⟨.polynomial 5, [28, 239, 249, 17, 203], ⟨areaIndex (0,5,1), true, (18367/125000)⟩⟩, ⟨.polynomial 6, [246, 13, 245, 0, 12], ⟨areaIndex (0,3,1), true, (47617/250000)⟩⟩, ⟨.polynomial 48, [247, 241, 0, 19, 36], ⟨areaIndex (0,5,1), true, (73573/500000)⟩⟩, ⟨.polynomial 43, [7, 24, 6, 235, 197], ⟨areaIndex (2,3,5), true, (4341/12500)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,5), true, (4341/12500)⟩, ⟨areaIndex (0,5,1), true, (73573/500000)⟩, ⟨areaIndex (0,3,1), true, (47617/250000)⟩, ⟨areaIndex (0,5,1), true, (18367/125000)⟩, ⟨areaIndex (0,6,7), true, (7801/62500)⟩, ⟨areaIndex (2,5,1), true, (143351/250000)⟩, ⟨areaIndex (2,4,9), true, (17391/31250)⟩, ⟨areaIndex (2,3,9), true, (401467/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 36, [0, 228, 7, 232, 196], ⟨areaIndex (2,3,6), true, (105619/1000000)⟩⟩, ⟨.polynomial 37, [237, 229, 7, 233, 197], ⟨areaIndex (2,4,6), true, (106611/1000000)⟩⟩, ⟨.polynomial 9, [7, 230, 234, 43, 198], ⟨areaIndex (2,1,6), true, (106271/1000000)⟩⟩, ⟨.polynomial 12, [5, 216, 246, 225, 23], ⟨areaIndex (3,1,9), true, (41023/200000)⟩⟩, ⟨.polynomial 46, [255, 217, 247, 29, 208], ⟨areaIndex (2,1,9), true, (90431/500000)⟩⟩, ⟨.polynomial 14, [3, 44, 233, 255, 11, 253, 217], ⟨areaIndex (4,6,9), true, (179643/500000)⟩⟩, ⟨.polynomial 38, [11, 254, 3, 255, 238, 8, 218], ⟨areaIndex (5,1,6), true, (374579/1000000)⟩⟩, ⟨.polynomial 47, [220, 43, 2, 256, 32, 9, 204], ⟨areaIndex (0,3,9), true, (79827/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,3,9), true, (79827/250000)⟩, ⟨areaIndex (5,1,6), true, (374579/1000000)⟩, ⟨areaIndex (4,6,9), true, (179643/500000)⟩, ⟨areaIndex (2,1,9), true, (90431/500000)⟩, ⟨areaIndex (3,1,9), true, (41023/200000)⟩, ⟨areaIndex (2,1,6), true, (106271/1000000)⟩, ⟨areaIndex (2,4,6), true, (106611/1000000)⟩, ⟨areaIndex (2,3,6), true, (105619/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [195, 220, 236, 257, 33, 256, 240], ⟨areaIndex (0,3,9), false, (346773/500000)⟩⟩, ⟨.polynomial 15, [241, 1, 237, 258, 34, 257, 221], ⟨areaIndex (5,6,9), true, (95277/250000)⟩⟩, ⟨.polynomial 15, [242, 2, 238, 259, 35, 258, 197], ⟨areaIndex (0,2,3), true, (304027/1000000)⟩⟩, ⟨.polynomial 16, [240, 3, 35, 259, 239, 33, 223], ⟨areaIndex (6,7,9), true, (114297/500000)⟩⟩, ⟨.polynomial 44, [14, 10, 28, 20, 260, 247, 223], ⟨areaIndex (3,1,6), true, (170989/1000000)⟩⟩, ⟨.polynomial 45, [0, 38, 30, 13, 9, 245, 210], ⟨areaIndex (3,6,9), true, (41231/200000)⟩⟩, ⟨.polynomial 20, [266, 18, 243], ⟨areaIndex (0,2,7), true, (9713/31250)⟩⟩, ⟨.polynomial 39, [263, 218, 25], ⟨areaIndex (0,3,1), false, (189887/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,1), false, (189887/500000)⟩, ⟨areaIndex (0,2,7), true, (9713/31250)⟩, ⟨areaIndex (3,6,9), true, (41231/200000)⟩, ⟨areaIndex (3,1,6), true, (170989/1000000)⟩, ⟨areaIndex (6,7,9), true, (114297/500000)⟩, ⟨areaIndex (0,2,3), true, (304027/1000000)⟩, ⟨areaIndex (5,6,9), true, (95277/250000)⟩, ⟨areaIndex (0,3,9), false, (346773/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [216, 248, 27], ⟨areaIndex (2,3,5), false, (321907/500000)⟩⟩, ⟨.polynomial 22, [16, 245, 3], ⟨areaIndex (2,3,9), true, (202387/500000)⟩⟩, ⟨.polynomial 23, [16, 246, 12], ⟨areaIndex (2,4,9), true, (558897/1000000)⟩⟩, ⟨.polynomial 24, [251, 16, 12], ⟨areaIndex (2,5,1), true, (11477/20000)⟩⟩, ⟨.polynomial 25, [252, 248, 10], ⟨areaIndex (2,5,9), true, (141777/250000)⟩⟩, ⟨.polynomial 26, [250, 249, 9], ⟨areaIndex (2,7,9), true, (207297/500000)⟩⟩, ⟨.polynomial 27, [11, 230], ⟨areaIndex (2,3,7), true, (157483/1000000)⟩⟩, ⟨.polynomial 28, [8, 235], ⟨areaIndex (0,3,7), true, (196101/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,3,7), true, (196101/1000000)⟩, ⟨areaIndex (2,3,7), true, (157483/1000000)⟩, ⟨areaIndex (2,7,9), true, (207297/500000)⟩, ⟨areaIndex (2,5,9), true, (141777/250000)⟩, ⟨areaIndex (2,5,1), true, (11477/20000)⟩, ⟨areaIndex (2,4,9), true, (558897/1000000)⟩, ⟨areaIndex (2,3,9), true, (202387/500000)⟩, ⟨areaIndex (2,3,5), false, (321907/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [14, 39], ⟨areaIndex (0,5,9), true, (216231/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (0,5,1), false, (189887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [238, 25, 274, 278, 11, 2], ⟨areaIndex (0,6,7), true, (124861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [239, 26, 275, 279, 28, 7, 249], ⟨areaIndex (5,1,6), true, (5867/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [240, 27, 276, 280, 271, 23, 24], ⟨areaIndex (1,6,9), true, (142257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [228, 15, 257, 28, 282, 31, 272], ⟨areaIndex (0,1,6), true, (26687/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [226, 20, 258, 262, 240, 5], ⟨areaIndex (0,5,6), false, (88487/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [227, 21, 259, 263, 31, 13], ⟨areaIndex (2,3,6), true, (21217/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,6), true, (21217/200000)⟩, ⟨areaIndex (0,5,6), false, (88487/200000)⟩, ⟨areaIndex (0,1,6), true, (26687/250000)⟩, ⟨areaIndex (1,6,9), true, (142257/1000000)⟩, ⟨areaIndex (5,1,6), true, (5867/15625)⟩, ⟨areaIndex (0,6,7), true, (124861/1000000)⟩, ⟨areaIndex (0,5,1), false, (189887/500000)⟩, ⟨areaIndex (0,5,9), true, (216231/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [228, 22, 260, 264, 268, 13], ⟨areaIndex (2,4,6), true, (106947/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [229, 23, 261, 265, 13, 28], ⟨areaIndex (2,1,6), true, (5323/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [230, 24, 262, 266, 17, 226], ⟨areaIndex (3,5,6), false, (17417/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [231, 25, 263, 267, 236, 257, 31], ⟨areaIndex (3,1,6), false, (14317/50000)⟩⟩, ⟨.polynomial 32, [288, 9, 265], ⟨areaIndex (0,2,7), true, (310861/1000000)⟩⟩, ⟨.polynomial 33, [14, 270, 262], ⟨areaIndex (2,3,4), true, (343483/1000000)⟩⟩, ⟨.polynomial 34, [6, 266, 24], ⟨areaIndex (2,3,9), true, (10131/25000)⟩⟩, ⟨.polynomial 1, [6, 267, 33], ⟨areaIndex (2,4,9), true, (559233/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,4,9), true, (559233/1000000)⟩, ⟨areaIndex (2,3,9), true, (10131/25000)⟩, ⟨areaIndex (2,3,4), true, (343483/1000000)⟩, ⟨areaIndex (0,2,7), true, (310861/1000000)⟩, ⟨areaIndex (3,1,6), false, (14317/50000)⟩, ⟨areaIndex (3,5,6), false, (17417/31250)⟩, ⟨areaIndex (2,1,6), true, (5323/50000)⟩, ⟨areaIndex (2,4,6), true, (106947/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 2, [272, 6, 12], ⟨areaIndex (2,5,1), true, (143737/250000)⟩⟩, ⟨.polynomial 42, [293, 17, 4, 289, 253], ⟨areaIndex (0,6,7), true, (15609/125000)⟩⟩, ⟨.polynomial 5, [74, 285, 295, 17, 249], ⟨areaIndex (0,5,1), true, (147151/1000000)⟩⟩, ⟨.polynomial 6, [292, 13, 291, 0, 12], ⟨areaIndex (0,3,1), true, (11921/62500)⟩⟩, ⟨.polynomial 48, [293, 287, 0, 19, 35], ⟨areaIndex (0,5,1), true, (74141/500000)⟩⟩, ⟨.polynomial 43, [7, 24, 6, 281, 243], ⟨areaIndex (2,3,5), true, (174673/500000)⟩⟩, ⟨.polynomial 36, [0, 274, 7, 278, 242], ⟨areaIndex (2,3,6), true, (53221/500000)⟩⟩, ⟨.polynomial 37, [283, 275, 7, 279, 243], ⟨areaIndex (2,4,6), true, (53497/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,6), true, (53497/500000)⟩, ⟨areaIndex (2,3,6), true, (53221/500000)⟩, ⟨areaIndex (2,3,5), true, (174673/500000)⟩, ⟨areaIndex (0,5,1), true, (74141/500000)⟩, ⟨areaIndex (0,3,1), true, (11921/62500)⟩, ⟨areaIndex (0,5,1), true, (147151/1000000)⟩, ⟨areaIndex (0,6,7), true, (15609/125000)⟩, ⟨areaIndex (2,5,1), true, (143737/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 9, [7, 276, 280, 43, 244], ⟨areaIndex (2,1,6), true, (21323/200000)⟩⟩, ⟨.polynomial 12, [5, 262, 292, 271, 23], ⟨areaIndex (3,1,9), true, (102631/500000)⟩⟩, ⟨.polynomial 46, [301, 263, 293, 29, 254], ⟨areaIndex (2,1,9), true, (181231/1000000)⟩⟩, ⟨.polynomial 14, [3, 43, 279, 301, 11, 299, 263], ⟨areaIndex (4,6,9), true, (180493/500000)⟩⟩, ⟨.polynomial 38, [11, 300, 3, 301, 284, 8, 264], ⟨areaIndex (5,1,6), true, (93907/250000)⟩⟩, ⟨.polynomial 47, [266, 42, 2, 302, 32, 9, 250], ⟨areaIndex (0,3,9), true, (64061/200000)⟩⟩, ⟨.polynomial 15, [241, 266, 282, 303, 33, 302, 286], ⟨areaIndex (0,3,9), false, (27681/40000)⟩⟩, ⟨.polynomial 15, [287, 1, 283, 304, 34, 303, 267], ⟨areaIndex (5,6,9), true, (11929/31250)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,6,9), true, (11929/31250)⟩, ⟨areaIndex (0,3,9), false, (27681/40000)⟩, ⟨areaIndex (0,3,9), true, (64061/200000)⟩, ⟨areaIndex (5,1,6), true, (93907/250000)⟩, ⟨areaIndex (4,6,9), true, (180493/500000)⟩, ⟨areaIndex (2,1,9), true, (181231/1000000)⟩, ⟨areaIndex (3,1,9), true, (102631/500000)⟩, ⟨areaIndex (2,1,6), true, (21323/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 15, [288, 2, 284, 305, 35, 304, 243], ⟨areaIndex (0,2,3), true, (152261/500000)⟩⟩, ⟨.polynomial 16, [286, 3, 35, 305, 285, 33, 269], ⟨areaIndex (6,7,9), true, (229319/1000000)⟩⟩, ⟨.polynomial 44, [14, 10, 28, 20, 306, 293, 269], ⟨areaIndex (3,1,6), true, (42823/250000)⟩⟩, ⟨.polynomial 45, [0, 38, 30, 13, 9, 291, 256], ⟨areaIndex (3,6,9), true, (207219/1000000)⟩⟩, ⟨.polynomial 20, [312, 18, 289], ⟨areaIndex (0,2,7), true, (38859/125000)⟩⟩, ⟨.polynomial 39, [309, 264, 25], ⟨areaIndex (0,3,1), false, (75943/200000)⟩⟩, ⟨.polynomial 21, [262, 294, 27], ⟨areaIndex (2,3,5), false, (128639/200000)⟩⟩, ⟨.polynomial 22, [16, 291, 3], ⟨areaIndex (2,3,9), true, (406661/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,3,9), true, (406661/1000000)⟩, ⟨areaIndex (2,3,5), false, (128639/200000)⟩, ⟨areaIndex (0,3,1), false, (75943/200000)⟩, ⟨areaIndex (0,2,7), true, (38859/125000)⟩, ⟨areaIndex (3,6,9), true, (207219/1000000)⟩, ⟨areaIndex (3,1,6), true, (42823/250000)⟩, ⟨areaIndex (6,7,9), true, (229319/1000000)⟩, ⟨areaIndex (0,2,3), true, (152261/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [16, 292, 12], ⟨areaIndex (2,4,9), true, (28049/50000)⟩⟩, ⟨.polynomial 24, [297, 16, 12], ⟨areaIndex (2,5,1), true, (575243/1000000)⟩⟩, ⟨.polynomial 25, [298, 294, 10], ⟨areaIndex (2,5,9), true, (35483/62500)⟩⟩, ⟨.polynomial 26, [296, 295, 9], ⟨areaIndex (2,7,9), true, (415319/1000000)⟩⟩, ⟨.polynomial 27, [11, 276], ⟨areaIndex (2,3,7), true, (7887/50000)⟩⟩, ⟨.polynomial 28, [8, 281], ⟨areaIndex (0,3,7), true, (24517/125000)⟩⟩, ⟨.polynomial 40, [14, 39], ⟨areaIndex (0,5,9), true, (43327/200000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (0,5,1), false, (75943/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,5,1), false, (75943/200000)⟩, ⟨areaIndex (0,5,9), true, (43327/200000)⟩, ⟨areaIndex (0,3,7), true, (24517/125000)⟩, ⟨areaIndex (2,3,7), true, (7887/50000)⟩, ⟨areaIndex (2,7,9), true, (415319/1000000)⟩, ⟨areaIndex (2,5,9), true, (35483/62500)⟩, ⟨areaIndex (2,5,1), true, (575243/1000000)⟩, ⟨areaIndex (2,4,9), true, (28049/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [284, 25, 320, 324, 11, 2], ⟨areaIndex (0,6,7), true, (31221/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [285, 26, 321, 325, 28, 7, 295], ⟨areaIndex (5,1,6), true, (376407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [286, 27, 322, 326, 317, 23, 24], ⟨areaIndex (1,6,9), true, (8899/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [274, 15, 303, 28, 328, 31, 318], ⟨areaIndex (0,1,6), true, (53393/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [272, 20, 304, 308, 286, 5], ⟨areaIndex (0,5,6), false, (221189/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [273, 21, 305, 309, 31, 13], ⟨areaIndex (2,3,6), true, (106643/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [274, 22, 306, 310, 314, 13], ⟨areaIndex (2,4,6), true, (107241/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [275, 23, 307, 311, 13, 28], ⟨areaIndex (2,1,6), true, (106709/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,1,6), true, (106709/1000000)⟩, ⟨areaIndex (2,4,6), true, (107241/1000000)⟩, ⟨areaIndex (2,3,6), true, (106643/1000000)⟩, ⟨areaIndex (0,5,6), false, (221189/500000)⟩, ⟨areaIndex (0,1,6), true, (53393/500000)⟩, ⟨areaIndex (1,6,9), true, (8899/62500)⟩, ⟨areaIndex (5,1,6), true, (376407/1000000)⟩, ⟨areaIndex (0,6,7), true, (31221/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [276, 24, 308, 312, 17, 272], ⟨areaIndex (3,5,6), false, (556971/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [277, 25, 309, 313, 282, 303, 31], ⟨areaIndex (3,1,6), false, (3579/12500)⟩⟩, ⟨.polynomial 32, [334, 9, 311], ⟨areaIndex (0,2,7), true, (77721/250000)⟩⟩, ⟨.polynomial 33, [14, 316, 308], ⟨areaIndex (2,3,4), true, (17187/50000)⟩⟩, ⟨.polynomial 34, [6, 312, 24], ⟨areaIndex (2,3,9), true, (203431/500000)⟩⟩, ⟨.polynomial 1, [6, 313, 33], ⟨areaIndex (2,4,9), true, (561227/1000000)⟩⟩, ⟨.polynomial 2, [318, 6, 12], ⟨areaIndex (2,5,1), true, (144029/250000)⟩⟩, ⟨.polynomial 42, [339, 17, 4, 335, 299], ⟨areaIndex (0,6,7), true, (62443/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,6,7), true, (62443/500000)⟩, ⟨areaIndex (2,5,1), true, (144029/250000)⟩, ⟨areaIndex (2,4,9), true, (561227/1000000)⟩, ⟨areaIndex (2,3,9), true, (203431/500000)⟩, ⟨areaIndex (2,3,4), true, (17187/50000)⟩, ⟨areaIndex (0,2,7), true, (77721/250000)⟩, ⟨areaIndex (3,1,6), false, (3579/12500)⟩, ⟨areaIndex (3,5,6), false, (556971/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 6, [337, 12, 336, 43, 11], ⟨areaIndex (0,3,1), true, (38211/200000)⟩⟩, ⟨.polynomial 48, [338, 332, 0, 18, 34], ⟨areaIndex (0,5,1), true, (148819/1000000)⟩⟩, ⟨.polynomial 43, [6, 23, 5, 326, 288], ⟨areaIndex (2,3,5), true, (35021/100000)⟩⟩, ⟨.polynomial 36, [0, 319, 6, 323, 287], ⟨areaIndex (2,3,6), true, (106793/1000000)⟩⟩, ⟨.polynomial 37, [328, 320, 6, 324, 288], ⟨areaIndex (2,4,6), true, (26819/250000)⟩⟩, ⟨.polynomial 9, [6, 321, 325, 42, 289], ⟨areaIndex (2,1,6), true, (6677/62500)⟩⟩, ⟨.polynomial 12, [5, 307, 337, 316, 22], ⟨areaIndex (3,1,9), true, (51343/250000)⟩⟩, ⟨.polynomial 46, [346, 308, 338, 28, 299], ⟨areaIndex (2,1,9), true, (90691/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,1,9), true, (90691/500000)⟩, ⟨areaIndex (3,1,9), true, (51343/250000)⟩, ⟨areaIndex (2,1,6), true, (6677/62500)⟩, ⟨areaIndex (2,4,6), true, (26819/250000)⟩, ⟨areaIndex (2,3,6), true, (106793/1000000)⟩, ⟨areaIndex (2,3,5), true, (35021/100000)⟩, ⟨areaIndex (0,5,1), true, (148819/1000000)⟩, ⟨areaIndex (0,3,1), true, (38211/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [3, 42, 324, 346, 10, 344, 308], ⟨areaIndex (4,6,9), true, (361999/1000000)⟩⟩, ⟨.polynomial 47, [310, 40, 1, 346, 30, 8, 294], ⟨areaIndex (0,3,9), true, (320861/1000000)⟩⟩, ⟨.polynomial 15, [285, 310, 326, 347, 31, 346, 330], ⟨areaIndex (0,3,9), false, (138281/200000)⟩⟩, ⟨.polynomial 15, [331, 1, 327, 348, 32, 347, 311], ⟨areaIndex (5,6,9), true, (191009/500000)⟩⟩, ⟨.polynomial 15, [332, 2, 328, 349, 33, 348, 287], ⟨areaIndex (0,2,3), true, (304753/1000000)⟩⟩, ⟨.polynomial 16, [330, 3, 33, 349, 329, 31, 313], ⟨areaIndex (6,7,9), true, (57411/250000)⟩⟩, ⟨.polynomial 44, [13, 9, 26, 18, 350, 337, 313], ⟨areaIndex (3,1,6), true, (171481/1000000)⟩⟩, ⟨.polynomial 45, [0, 36, 28, 12, 8, 335, 300], ⟨areaIndex (3,6,9), true, (51927/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,9), true, (51927/250000)⟩, ⟨areaIndex (3,1,6), true, (171481/1000000)⟩, ⟨areaIndex (6,7,9), true, (57411/250000)⟩, ⟨areaIndex (0,2,3), true, (304753/1000000)⟩, ⟨areaIndex (5,6,9), true, (191009/500000)⟩, ⟨areaIndex (0,3,9), false, (138281/200000)⟩, ⟨areaIndex (0,3,9), true, (320861/1000000)⟩, ⟨areaIndex (4,6,9), true, (361999/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 20, [356, 16, 333], ⟨areaIndex (0,2,7), true, (155443/500000)⟩⟩, ⟨.polynomial 39, [353, 308, 23], ⟨areaIndex (0,3,1), false, (75939/200000)⟩⟩, ⟨.polynomial 21, [306, 338, 25], ⟨areaIndex (2,3,5), false, (321411/500000)⟩⟩, ⟨.polynomial 22, [15, 335, 3], ⟨areaIndex (2,3,9), true, (407501/1000000)⟩⟩, ⟨.polynomial 23, [15, 336, 11], ⟨areaIndex (2,4,9), true, (22491/40000)⟩⟩, ⟨.polynomial 24, [341, 15, 35], ⟨areaIndex (2,5,1), true, (576239/1000000)⟩⟩, ⟨.polynomial 25, [342, 338, 10], ⟨areaIndex (2,5,9), true, (284009/500000)⟩⟩, ⟨.polynomial 26, [340, 339, 9], ⟨areaIndex (2,7,9), true, (103911/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,7,9), true, (103911/250000)⟩, ⟨areaIndex (2,5,9), true, (284009/500000)⟩, ⟨areaIndex (2,5,1), true, (576239/1000000)⟩, ⟨areaIndex (2,4,9), true, (22491/40000)⟩, ⟨areaIndex (2,3,9), true, (407501/1000000)⟩, ⟨areaIndex (2,3,5), false, (321411/500000)⟩, ⟨areaIndex (0,3,1), false, (75939/200000)⟩, ⟨areaIndex (0,2,7), true, (155443/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 27, [11, 320], ⟨areaIndex (2,3,7), true, (157859/1000000)⟩⟩, ⟨.polynomial 28, [8, 325], ⟨areaIndex (0,3,7), true, (39229/200000)⟩⟩, ⟨.polynomial 40, [14, 37], ⟨areaIndex (0,5,9), true, (216821/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (0,5,1), false, (75939/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [328, 24, 364, 368, 11, 2], ⟨areaIndex (0,6,7), true, (124889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [329, 25, 365, 369, 27, 7, 339], ⟨areaIndex (5,1,6), true, (15077/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [330, 26, 366, 370, 361, 22, 23], ⟨areaIndex (1,6,9), true, (8903/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [318, 15, 347, 27, 372, 30, 362], ⟨areaIndex (0,1,6), true, (106831/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,1,6), true, (106831/1000000)⟩, ⟨areaIndex (1,6,9), true, (8903/62500)⟩, ⟨areaIndex (5,1,6), true, (15077/40000)⟩, ⟨areaIndex (0,6,7), true, (124889/1000000)⟩, ⟨areaIndex (0,5,1), false, (75939/200000)⟩, ⟨areaIndex (0,5,9), true, (216821/1000000)⟩, ⟨areaIndex (0,3,7), true, (39229/200000)⟩, ⟨areaIndex (2,3,7), true, (157859/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [316, 20, 348, 352, 330, 5], ⟨areaIndex (0,5,6), false, (442351/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [317, 21, 349, 353, 30, 13], ⟨areaIndex (2,3,6), true, (106883/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [318, 22, 350, 354, 358, 13], ⟨areaIndex (2,4,6), true, (3357/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [319, 23, 351, 355, 13, 27], ⟨areaIndex (2,1,6), true, (10687/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [320, 24, 352, 356, 17, 316], ⟨areaIndex (3,5,6), false, (139187/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [321, 25, 353, 357, 326, 347, 30], ⟨areaIndex (3,1,6), false, (8947/31250)⟩⟩, ⟨.polynomial 32, [378, 9, 355], ⟨areaIndex (0,2,7), true, (310889/1000000)⟩⟩, ⟨.polynomial 33, [14, 360, 352], ⟨areaIndex (2,3,4), true, (343859/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,3,4), true, (343859/1000000)⟩, ⟨areaIndex (0,2,7), true, (310889/1000000)⟩, ⟨areaIndex (3,1,6), false, (8947/31250)⟩, ⟨areaIndex (3,5,6), false, (139187/250000)⟩, ⟨areaIndex (2,1,6), true, (10687/100000)⟩, ⟨areaIndex (2,4,6), true, (3357/31250)⟩, ⟨areaIndex (2,3,6), true, (106883/1000000)⟩, ⟨areaIndex (0,5,6), false, (442351/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 34, [6, 356, 24], ⟨areaIndex (2,3,9), true, (407591/1000000)⟩⟩, ⟨.polynomial 1, [6, 357, 32], ⟨areaIndex (2,4,9), true, (562423/1000000)⟩⟩, ⟨.polynomial 2, [362, 6, 12], ⟨areaIndex (2,5,1), true, (115359/200000)⟩⟩, ⟨.polynomial 42, [383, 17, 4, 379, 343], ⟨areaIndex (0,6,7), true, (12489/100000)⟩⟩, ⟨.polynomial 6, [381, 12, 380, 42, 11], ⟨areaIndex (0,3,1), true, (191247/1000000)⟩⟩, ⟨.polynomial 48, [382, 376, 0, 18, 34], ⟨areaIndex (0,5,1), true, (18633/125000)⟩⟩, ⟨.polynomial 43, [6, 23, 5, 370, 332], ⟨areaIndex (2,3,5), true, (350607/1000000)⟩⟩, ⟨.polynomial 36, [0, 363, 6, 367, 331], ⟨areaIndex (2,3,6), true, (13369/125000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,3,6), true, (13369/125000)⟩, ⟨areaIndex (2,3,5), true, (350607/1000000)⟩, ⟨areaIndex (0,5,1), true, (18633/125000)⟩, ⟨areaIndex (0,3,1), true, (191247/1000000)⟩, ⟨areaIndex (0,6,7), true, (12489/100000)⟩, ⟨areaIndex (2,5,1), true, (115359/200000)⟩, ⟨areaIndex (2,4,9), true, (562423/1000000)⟩, ⟨areaIndex (2,3,9), true, (407591/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 37, [372, 364, 6, 368, 332], ⟨areaIndex (2,4,6), true, (26861/250000)⟩⟩, ⟨.polynomial 9, [6, 365, 369, 41, 333], ⟨areaIndex (2,1,6), true, (106949/1000000)⟩⟩, ⟨.polynomial 12, [5, 351, 381, 360, 22], ⟨areaIndex (3,1,9), true, (20543/100000)⟩⟩, ⟨.polynomial 46, [390, 352, 382, 28, 343], ⟨areaIndex (2,1,9), true, (45363/250000)⟩⟩, ⟨.polynomial 14, [3, 42, 368, 390, 10, 388, 352], ⟨areaIndex (4,6,9), true, (181297/500000)⟩⟩, ⟨.polynomial 47, [354, 40, 1, 390, 30, 8, 338], ⟨areaIndex (0,3,9), true, (5018/15625)⟩⟩, ⟨.polynomial 15, [329, 354, 370, 391, 31, 390, 374], ⟨areaIndex (0,3,9), false, (138223/200000)⟩⟩, ⟨.polynomial 15, [375, 1, 371, 392, 32, 391, 355], ⟨areaIndex (5,6,9), true, (382161/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (5,6,9), true, (382161/1000000)⟩, ⟨areaIndex (0,3,9), false, (138223/200000)⟩, ⟨areaIndex (0,3,9), true, (5018/15625)⟩, ⟨areaIndex (4,6,9), true, (181297/500000)⟩, ⟨areaIndex (2,1,9), true, (45363/250000)⟩, ⟨areaIndex (3,1,9), true, (20543/100000)⟩, ⟨areaIndex (2,1,6), true, (106949/1000000)⟩, ⟨areaIndex (2,4,6), true, (26861/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 15, [376, 2, 372, 393, 33, 392, 331], ⟨areaIndex (0,2,3), true, (304867/1000000)⟩⟩, ⟨.polynomial 16, [374, 3, 33, 393, 373, 31, 357], ⟨areaIndex (6,7,9), true, (114899/500000)⟩⟩, ⟨.polynomial 17, [18, 26, 372, 398, 381, 394, 347], ⟨areaIndex (0,4,6), true, (33577/125000)⟩⟩, ⟨.polynomial 44, [14, 10, 27, 19, 395, 382, 358], ⟨areaIndex (3,1,6), true, (429/2500)⟩⟩, ⟨.polynomial 45, [0, 37, 29, 13, 9, 380, 345], ⟨areaIndex (3,6,9), true, (207959/1000000)⟩⟩, ⟨.polynomial 20, [401, 17, 378], ⟨areaIndex (0,2,7), true, (31089/100000)⟩⟩, ⟨.polynomial 39, [398, 353, 24], ⟨areaIndex (0,3,1), false, (379679/1000000)⟩⟩, ⟨.polynomial 21, [351, 383, 26], ⟨areaIndex (2,3,5), false, (642599/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,5), false, (642599/1000000)⟩, ⟨areaIndex (0,3,1), false, (379679/1000000)⟩, ⟨areaIndex (0,2,7), true, (31089/100000)⟩, ⟨areaIndex (3,6,9), true, (207959/1000000)⟩, ⟨areaIndex (3,1,6), true, (429/2500)⟩, ⟨areaIndex (0,4,6), true, (33577/125000)⟩, ⟨areaIndex (6,7,9), true, (114899/500000)⟩, ⟨areaIndex (0,2,3), true, (304867/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 22, [16, 380, 3], ⟨areaIndex (2,3,9), true, (407911/1000000)⟩⟩, ⟨.polynomial 23, [16, 381, 12], ⟨areaIndex (2,4,9), true, (281519/500000)⟩⟩, ⟨.polynomial 24, [386, 16, 36], ⟨areaIndex (2,5,1), true, (288437/500000)⟩⟩, ⟨.polynomial 25, [387, 383, 11], ⟨areaIndex (2,5,9), true, (568161/1000000)⟩⟩, ⟨.polynomial 26, [385, 384, 10], ⟨areaIndex (2,7,9), true, (207899/500000)⟩⟩, ⟨.polynomial 27, [12, 365], ⟨areaIndex (2,3,7), true, (78959/500000)⟩⟩, ⟨.polynomial 28, [8, 370], ⟨areaIndex (0,3,7), true, (49037/250000)⟩⟩, ⟨.polynomial 40, [15, 38], ⟨areaIndex (0,5,9), true, (13557/62500)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,5,9), true, (13557/62500)⟩, ⟨areaIndex (0,3,7), true, (49037/250000)⟩, ⟨areaIndex (2,3,7), true, (78959/500000)⟩, ⟨areaIndex (2,7,9), true, (207899/500000)⟩, ⟨areaIndex (2,5,9), true, (568161/1000000)⟩, ⟨areaIndex (2,5,1), true, (288437/500000)⟩, ⟨areaIndex (2,4,9), true, (281519/500000)⟩, ⟨areaIndex (2,3,9), true, (407911/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [9], ⟨areaIndex (0,5,1), false, (379679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [373, 25, 409, 413, 27, 6, 383], ⟨areaIndex (5,1,6), true, (188603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [374, 26, 410, 414, 405, 22, 23], ⟨areaIndex (1,6,9), true, (1781/12500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [362, 14, 391, 27, 416, 30, 406], ⟨areaIndex (0,1,6), true, (53429/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [360, 20, 392, 396, 374, 4], ⟨areaIndex (0,5,6), false, (442339/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [361, 21, 393, 397, 30, 12], ⟨areaIndex (2,3,6), true, (106997/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [362, 22, 394, 398, 402, 12], ⟨areaIndex (2,4,6), true, (107531/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [363, 23, 395, 399, 12, 27], ⟨areaIndex (2,1,6), true, (10697/100000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,1,6), true, (10697/100000)⟩, ⟨areaIndex (2,4,6), true, (107531/1000000)⟩, ⟨areaIndex (2,3,6), true, (106997/1000000)⟩, ⟨areaIndex (0,5,6), false, (442339/1000000)⟩, ⟨areaIndex (0,1,6), true, (53429/500000)⟩, ⟨areaIndex (1,6,9), true, (1781/12500)⟩, ⟨areaIndex (5,1,6), true, (188603/500000)⟩, ⟨areaIndex (0,5,1), false, (379679/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,5, true⟩, [364, 24, 396, 400, 16, 360], ⟨areaIndex (3,5,6), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,1, true⟩, [365, 25, 397, 401, 370, 391, 30], ⟨areaIndex (3,1,6), false, (35787/125000)⟩⟩, ⟨.polynomial 49, [422, 23, 3], ⟨areaIndex (0,2,4), true, (469147/1000000)⟩⟩, ⟨.polynomial 33, [13, 404, 396], ⟨areaIndex (2,3,4), true, (171959/500000)⟩⟩, ⟨.polynomial 50, [6, 4, 24], ⟨areaIndex (2,3,1), true, (385567/1000000)⟩⟩, ⟨.polynomial 34, [7, 401, 24], ⟨areaIndex (2,3,9), true, (101989/250000)⟩⟩, ⟨.polynomial 1, [7, 402, 33], ⟨areaIndex (2,4,9), true, (901/1600)⟩⟩, ⟨.polynomial 2, [407, 7, 13], ⟨areaIndex (2,5,1), true, (72147/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,5,1), true, (72147/125000)⟩, ⟨areaIndex (2,4,9), true, (901/1600)⟩, ⟨areaIndex (2,3,9), true, (101989/250000)⟩, ⟨areaIndex (2,3,1), true, (385567/1000000)⟩, ⟨areaIndex (2,3,4), true, (171959/500000)⟩, ⟨areaIndex (0,2,4), true, (469147/1000000)⟩, ⟨areaIndex (3,1,6), false, (35787/125000)⟩, ⟨areaIndex (3,5,6), false, (111323/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 6, [425, 12, 424, 42, 11], ⟨areaIndex (0,3,1), true, (11959/62500)⟩⟩, ⟨.polynomial 48, [426, 420, 0, 17, 34], ⟨areaIndex (0,5,1), true, (74591/500000)⟩⟩, ⟨.polynomial 43, [6, 22, 4, 414, 376], ⟨areaIndex (2,3,5), true, (87701/250000)⟩⟩, ⟨.polynomial 36, [0, 407, 5, 411, 375], ⟨areaIndex (2,3,6), true, (107031/1000000)⟩⟩, ⟨.polynomial 37, [416, 408, 5, 412, 376], ⟨areaIndex (2,4,6), true, (107543/1000000)⟩⟩, ⟨.polynomial 9, [5, 409, 413, 41, 377], ⟨areaIndex (2,1,6), true, (26753/250000)⟩⟩, ⟨.polynomial 12, [5, 395, 425, 404, 21], ⟨areaIndex (3,1,9), true, (102731/500000)⟩⟩, ⟨.polynomial 46, [434, 396, 426, 27, 387], ⟨areaIndex (2,1,9), true, (181487/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,1,9), true, (181487/1000000)⟩, ⟨areaIndex (3,1,9), true, (102731/500000)⟩, ⟨areaIndex (2,1,6), true, (26753/250000)⟩, ⟨areaIndex (2,4,6), true, (107543/1000000)⟩, ⟨areaIndex (2,3,6), true, (107031/1000000)⟩, ⟨areaIndex (2,3,5), true, (87701/250000)⟩, ⟨areaIndex (0,5,1), true, (74591/500000)⟩, ⟨areaIndex (0,3,1), true, (11959/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 14, [3, 42, 412, 434, 9, 432, 396], ⟨areaIndex (4,6,9), true, (181467/500000)⟩⟩, ⟨.polynomial 47, [398, 40, 1, 434, 29, 8, 382], ⟨areaIndex (0,3,9), true, (321297/1000000)⟩⟩, ⟨.polynomial 15, [373, 398, 414, 435, 30, 434, 418], ⟨areaIndex (0,3,9), false, (172743/250000)⟩⟩, ⟨.polynomial 15, [419, 1, 415, 436, 31, 435, 399], ⟨areaIndex (5,6,9), true, (47779/125000)⟩⟩, ⟨.polynomial 15, [420, 2, 416, 437, 32, 436, 375], ⟨areaIndex (0,2,3), true, (76231/250000)⟩⟩, ⟨.polynomial 16, [418, 3, 32, 437, 417, 30, 401], ⟨areaIndex (6,7,9), true, (14367/62500)⟩⟩, ⟨.polynomial 17, [18, 26, 416, 442, 425, 438, 391], ⟨areaIndex (0,4,6), true, (268643/1000000)⟩⟩, ⟨.polynomial 44, [14, 10, 27, 19, 439, 426, 402], ⟨areaIndex (3,1,6), true, (85833/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,1,6), true, (85833/500000)⟩, ⟨areaIndex (0,4,6), true, (268643/1000000)⟩, ⟨areaIndex (6,7,9), true, (14367/62500)⟩, ⟨areaIndex (0,2,3), true, (76231/250000)⟩, ⟨areaIndex (5,6,9), true, (47779/125000)⟩, ⟨areaIndex (0,3,9), false, (172743/250000)⟩, ⟨areaIndex (0,3,9), true, (321297/1000000)⟩, ⟨areaIndex (4,6,9), true, (181467/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 45, [0, 36, 29, 13, 9, 424, 389], ⟨areaIndex (3,6,9), true, (20809/100000)⟩⟩, ⟨.polynomial 51, [415, 426, 17, 418, 20, 411, 41], ⟨areaIndex (4,1,7), true, (116519/500000)⟩⟩, ⟨.polynomial 52, [5, 409, 22, 435, 23, 414, 400], ⟨areaIndex (2,7,8), true, (126483/1000000)⟩⟩, ⟨.polynomial 39, [443, 398, 25], ⟨areaIndex (0,3,1), false, (379671/1000000)⟩⟩, ⟨.polynomial 21, [396, 428, 27], ⟨areaIndex (2,3,5), false, (321233/500000)⟩⟩, ⟨.polynomial 22, [17, 425, 4], ⟨areaIndex (2,3,9), true, (408121/1000000)⟩⟩, ⟨.polynomial 23, [17, 426, 13], ⟨areaIndex (2,4,9), true, (563477/1000000)⟩⟩, ⟨.polynomial 24, [431, 17, 37], ⟨areaIndex (2,5,1), true, (288609/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,5,1), true, (288609/500000)⟩, ⟨areaIndex (2,4,9), true, (563477/1000000)⟩, ⟨areaIndex (2,3,9), true, (408121/1000000)⟩, ⟨areaIndex (2,3,5), false, (321233/500000)⟩, ⟨areaIndex (0,3,1), false, (379671/1000000)⟩, ⟨areaIndex (2,7,8), true, (126483/1000000)⟩, ⟨areaIndex (4,1,7), true, (116519/500000)⟩, ⟨areaIndex (3,6,9), true, (20809/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 25, [432, 428, 12], ⟨areaIndex (2,5,9), true, (71029/125000)⟩⟩, ⟨.polynomial 26, [430, 429, 11], ⟨areaIndex (2,7,9), true, (6498/15625)⟩⟩, ⟨.polynomial 27, [13, 410], ⟨areaIndex (2,3,7), true, (39487/250000)⟩⟩, ⟨.polynomial 40, [15, 38], ⟨areaIndex (0,5,9), true, (216957/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨areaIndex (0,5,1), false, (379671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [417, 25, 453, 457, 27, 5, 427], ⟨areaIndex (5,1,6), true, (7547/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [418, 26, 454, 458, 449, 22, 23], ⟨areaIndex (1,6,9), true, (4453/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [419, 27, 455, 459, 448, 12, 427], ⟨areaIndex (6,7,8), true, (101247/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (6,7,8), true, (101247/1000000)⟩, ⟨areaIndex (1,6,9), true, (4453/31250)⟩, ⟨areaIndex (5,1,6), true, (7547/20000)⟩, ⟨areaIndex (0,5,1), false, (379671/1000000)⟩, ⟨areaIndex (0,5,9), true, (216957/1000000)⟩, ⟨areaIndex (2,3,7), true, (39487/250000)⟩, ⟨areaIndex (2,7,9), true, (6498/15625)⟩, ⟨areaIndex (2,5,9), true, (71029/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [407, 15, 436, 28, 461, 31, 451], ⟨areaIndex (0,1,6), true, (13359/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [406, 3, 27, 441, 442, 427, 15], ⟨areaIndex (4,6,7), true, (6829/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [406, 22, 438, 442, 420, 6], ⟨areaIndex (0,5,6), false, (110583/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [407, 23, 439, 443, 32, 13], ⟨areaIndex (2,3,6), true, (53527/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [408, 24, 440, 444, 448, 13], ⟨areaIndex (2,4,6), true, (107593/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [409, 25, 441, 445, 13, 29], ⟨areaIndex (2,1,6), true, (107023/1000000)⟩⟩, ⟨.polynomial 49, [466, 23, 1], ⟨areaIndex (0,2,4), true, (117309/250000)⟩⟩, ⟨.polynomial 33, [12, 448, 440], ⟨areaIndex (2,3,4), true, (85987/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,4), true, (85987/250000)⟩, ⟨areaIndex (0,2,4), true, (117309/250000)⟩, ⟨areaIndex (2,1,6), true, (107023/1000000)⟩, ⟨areaIndex (2,4,6), true, (107593/1000000)⟩, ⟨areaIndex (2,3,6), true, (53527/500000)⟩, ⟨areaIndex (0,5,6), false, (110583/250000)⟩, ⟨areaIndex (4,6,7), true, (6829/62500)⟩, ⟨areaIndex (0,1,6), true, (13359/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [4, 2, 24], ⟨areaIndex (2,3,1), true, (385743/1000000)⟩⟩, ⟨.polynomial 34, [5, 445, 24], ⟨areaIndex (2,3,9), true, (25509/62500)⟩⟩, ⟨.polynomial 1, [5, 446, 33], ⟨areaIndex (2,4,9), true, (563527/1000000)⟩⟩, ⟨.polynomial 2, [451, 5, 13], ⟨areaIndex (2,5,1), true, (577373/1000000)⟩⟩, ⟨.polynomial 53, [10, 435, 12], ⟨areaIndex (4,6,8), true, (303511/1000000)⟩⟩, ⟨.polynomial 6, [470, 12, 469, 43, 10], ⟨areaIndex (0,3,1), true, (191393/1000000)⟩⟩, ⟨.polynomial 48, [471, 465, 0, 18, 35], ⟨areaIndex (0,5,1), true, (149241/1000000)⟩⟩, ⟨.polynomial 43, [7, 22, 5, 459, 421], ⟨areaIndex (2,3,5), true, (43863/125000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,3,5), true, (43863/125000)⟩, ⟨areaIndex (0,5,1), true, (149241/1000000)⟩, ⟨areaIndex (0,3,1), true, (191393/1000000)⟩, ⟨areaIndex (4,6,8), true, (303511/1000000)⟩, ⟨areaIndex (2,5,1), true, (577373/1000000)⟩, ⟨areaIndex (2,4,9), true, (563527/1000000)⟩, ⟨areaIndex (2,3,9), true, (25509/62500)⟩, ⟨areaIndex (2,3,1), true, (385743/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [0, 452, 6, 456, 420], ⟨areaIndex (2,3,6), true, (1673/15625)⟩⟩, ⟨.polynomial 37, [461, 453, 6, 457, 421], ⟨areaIndex (2,4,6), true, (269/2500)⟩⟩, ⟨.polynomial 9, [6, 454, 458, 42, 422], ⟨areaIndex (2,1,6), true, (21409/200000)⟩⟩, ⟨.polynomial 12, [5, 440, 470, 449, 22], ⟨areaIndex (3,1,9), true, (205479/1000000)⟩⟩, ⟨.polynomial 46, [479, 441, 471, 27, 432], ⟨areaIndex (2,1,9), true, (2836/15625)⟩⟩, ⟨.polynomial 47, [442, 40, 0, 478, 28, 7, 426], ⟨areaIndex (0,3,9), true, (321369/1000000)⟩⟩, ⟨.polynomial 15, [462, 0, 458, 479, 29, 478, 442], ⟨areaIndex (5,6,9), true, (382267/1000000)⟩⟩, ⟨.polynomial 15, [463, 1, 459, 480, 30, 479, 418], ⟨areaIndex (0,2,3), true, (38119/125000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,2,3), true, (38119/125000)⟩, ⟨areaIndex (5,6,9), true, (382267/1000000)⟩, ⟨areaIndex (0,3,9), true, (321369/1000000)⟩, ⟨areaIndex (2,1,9), true, (2836/15625)⟩, ⟨areaIndex (3,1,9), true, (205479/1000000)⟩, ⟨areaIndex (2,1,6), true, (21409/200000)⟩, ⟨areaIndex (2,4,6), true, (269/2500)⟩, ⟨areaIndex (2,3,6), true, (1673/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 16, [461, 2, 30, 480, 460, 73, 444], ⟨areaIndex (6,7,9), true, (57477/250000)⟩⟩, ⟨.polynomial 44, [11, 7, 24, 17, 481, 468, 444], ⟨areaIndex (3,1,6), true, (85851/500000)⟩⟩, ⟨.polynomial 45, [0, 33, 27, 10, 6, 466, 431], ⟨areaIndex (3,6,9), true, (208157/1000000)⟩⟩, ⟨.polynomial 51, [457, 468, 15, 460, 18, 453, 38], ⟨areaIndex (4,1,7), true, (11657/50000)⟩⟩, ⟨.polynomial 52, [4, 451, 20, 477, 21, 456, 442], ⟨areaIndex (2,7,8), true, (126499/1000000)⟩⟩, ⟨.polynomial 22, [12, 465, 2], ⟨areaIndex (2,3,9), true, (408229/1000000)⟩⟩, ⟨.polynomial 54, [471, 1, 453], ⟨areaIndex (2,4,8), true, (312499/1000000)⟩⟩, ⟨.polynomial 24, [471, 12, 33], ⟨areaIndex (2,5,1), true, (115479/200000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,5,1), true, (115479/200000)⟩, ⟨areaIndex (2,4,8), true, (312499/1000000)⟩, ⟨areaIndex (2,3,9), true, (408229/1000000)⟩, ⟨areaIndex (2,7,8), true, (126499/1000000)⟩, ⟨areaIndex (4,1,7), true, (11657/50000)⟩, ⟨areaIndex (3,6,9), true, (208157/1000000)⟩, ⟨areaIndex (3,1,6), true, (85851/500000)⟩, ⟨areaIndex (6,7,9), true, (57477/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 25, [472, 468, 9], ⟨areaIndex (2,5,9), true, (568267/1000000)⟩⟩, ⟨.polynomial 26, [470, 469, 8], ⟨areaIndex (2,7,9), true, (103977/250000)⟩⟩, ⟨.polynomial 40, [11, 31], ⟨areaIndex (0,5,9), true, (216979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [455, 18, 491, 495, 20, 3, 465], ⟨areaIndex (5,1,6), true, (23589/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [456, 19, 492, 496, 485, 7, 464], ⟨areaIndex (6,7,8), true, (101251/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [442, 1, 18, 477, 478, 463, 9], ⟨areaIndex (4,6,7), true, (27319/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [442, 15, 474, 478, 22, 8], ⟨areaIndex (2,3,6), true, (26771/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [443, 16, 475, 479, 7, 18], ⟨areaIndex (2,1,6), true, (107051/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,1,6), true, (107051/1000000)⟩, ⟨areaIndex (2,3,6), true, (26771/250000)⟩, ⟨areaIndex (4,6,7), true, (27319/250000)⟩, ⟨areaIndex (6,7,8), true, (101251/1000000)⟩, ⟨areaIndex (5,1,6), true, (23589/62500)⟩, ⟨areaIndex (0,5,9), true, (216979/1000000)⟩, ⟨areaIndex (2,7,9), true, (103977/250000)⟩, ⟨areaIndex (2,5,9), true, (568267/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-38119/125000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-216979/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-312499/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-568267/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-26771/250000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-303511/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-101251/1000000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-27319/250000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-103977/250000),[])]
def factor19 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (3,8,4,6) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]
def factor30 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor31 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((56171/100000),[])]
def factor32 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-107051/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (38119/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((38119/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (216979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((216979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,4,8), true, (312499/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((312499/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (568267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((568267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (26771/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((26771/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (303511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((303511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,8), true, (101251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((101251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,7), true, (27319/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((27319/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,9), true, (103977/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((103977/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), false, (56171/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((56171/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (107051/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((107051/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((120911/250000),(109131/200000)), ((56961/200000),(303659/1000000)), ((401391/500000),(86763/100000)), ((632651/1000000),(426657/500000)), ((409921/500000),(868521/1000000)), ((791303/1000000),(424629/500000)), ((332889/1000000),(173291/500000)), ((24797/125000),(58123/250000)), ((135873/200000),(423469/500000)), ((77533/250000),(69639/125000)), ((59163/62500),1), ((75371/500000),(380573/1000000)), ((10063/40000),(150127/500000)), ((59927/62500),1)]

def box0 : Box := [((231273/500000),(143171/250000)), ((46903/200000),(338053/1000000)), ((185939/250000),(870549/1000000)), ((4739/8000),(859109/1000000)), ((640159/1000000),(870549/1000000)), ((14753/20000),(859109/1000000)), ((75867/250000),(423373/1000000)), ((14083/100000),(135639/500000)), ((8948/15625),(853849/1000000)), ((277093/1000000),(583639/1000000)), ((26577/31250),1), ((73109/500000),(112979/250000)), ((46903/200000),(466833/1000000)), ((849573/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(231273/500000)⟩, ⟨0,1,false,(338053/1000000)⟩, ⟨0,2,true,(185939/250000)⟩, ⟨1,1,true,(46903/200000)⟩, ⟨1,5,true,(14753/20000)⟩, ⟨2,12,false,(466833/1000000)⟩, ⟨3,12,true,(46903/200000)⟩, ⟨4,11,true,(73109/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((231273/500000),(143171/250000)), ((46903/200000),(338053/1000000)), ((185939/250000),(434773/500000)), ((4739/8000),(859109/1000000)), ((401391/500000),(870549/1000000)), ((14753/20000),(426891/500000)), ((75867/250000),(423373/1000000)), ((14083/100000),(135639/500000)), ((8948/15625),(853849/1000000)), ((277093/1000000),(583639/1000000)), ((895619/1000000),1), ((73109/500000),(450873/1000000)), ((46903/200000),(151141/500000)), ((57197/62500),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(450873/1000000)⟩, ⟨6,4,true,(401391/500000)⟩, ⟨6,12,false,(151141/500000)⟩, ⟨6,13,true,(872737/1000000)⟩, ⟨7,2,false,(434773/500000)⟩, ⟨7,10,true,(895619/1000000)⟩, ⟨8,5,false,(426891/500000)⟩, ⟨8,13,true,(57197/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((231273/500000),(143171/250000)), ((46903/200000),(338053/1000000)), ((185939/250000),(434773/500000)), ((4739/8000),(859109/1000000)), ((401391/500000),(870549/1000000)), ((14753/20000),(426891/500000)), ((75867/250000),(386627/1000000)), ((168627/1000000),(66467/250000)), ((606467/1000000),(849919/1000000)), ((29641/100000),(143891/250000)), ((895619/1000000),1), ((73109/500000),(105841/250000)), ((46903/200000),(151141/500000)), ((57197/62500),1)]
def cutGroup2 : List Cut := [⟨9,7,true,(168627/1000000)⟩, ⟨10,11,false,(105841/250000)⟩, ⟨11,8,false,(849919/1000000)⟩, ⟨12,8,true,(606467/1000000)⟩, ⟨13,9,true,(29641/100000)⟩, ⟨14,9,false,(143891/250000)⟩, ⟨15,7,false,(66467/250000)⟩, ⟨16,6,false,(386627/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((231273/500000),(143171/250000)), ((46903/200000),(63007/200000)), ((401391/500000),(434773/500000)), ((4739/8000),(426891/500000)), ((401391/500000),(434773/500000)), ((14753/20000),(426891/500000)), ((65503/200000),(386627/1000000)), ((168627/1000000),(66467/250000)), ((650423/1000000),(849919/1000000)), ((29641/100000),(569181/1000000)), ((895619/1000000),1), ((146449/1000000),(105841/250000)), ((46903/200000),(151141/500000)), ((57197/62500),1)]
def cutGroup3 : List Cut := [⟨17,1,false,(63007/200000)⟩, ⟨17,6,true,(65503/200000)⟩, ⟨18,8,true,(650423/1000000)⟩, ⟨19,9,false,(569181/1000000)⟩, ⟨20,3,false,(426891/500000)⟩, ⟨21,2,true,(401391/500000)⟩, ⟨21,4,false,(434773/500000)⟩, ⟨22,11,true,(146449/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((231273/500000),(109131/200000)), ((46903/200000),(63007/200000)), ((401391/500000),(868521/1000000)), ((77251/125000),(426657/500000)), ((401391/500000),(868521/1000000)), ((154041/200000),(426657/500000)), ((65503/200000),(386627/1000000)), ((168627/1000000),(66467/250000)), ((650423/1000000),(849919/1000000)), ((29641/100000),(569181/1000000)), ((895619/1000000),1), ((146449/1000000),(382223/1000000)), ((46903/200000),(151141/500000)), ((57197/62500),1)]
def cutGroup4 : List Cut := [⟨23,2,false,(868521/1000000)⟩, ⟨23,3,true,(77251/125000)⟩, ⟨23,11,false,(382223/1000000)⟩, ⟨24,4,false,(868521/1000000)⟩, ⟨25,3,false,(426657/500000)⟩, ⟨26,5,false,(426657/500000)⟩, ⟨27,0,false,(109131/200000)⟩, ⟨27,5,true,(154041/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((120911/250000),(109131/200000)), ((10063/40000),(19353/62500)), ((401391/500000),(868521/1000000)), ((632651/1000000),(426657/500000)), ((401391/500000),(868521/1000000)), ((791303/1000000),(426657/500000)), ((65503/200000),(386627/1000000)), ((168627/1000000),(66467/250000)), ((650423/1000000),(849919/1000000)), ((29641/100000),(569181/1000000)), ((895619/1000000),1), ((146449/1000000),(382223/1000000)), ((29749/125000),(151141/500000)), ((57197/62500),1)]
def cutGroup5 : List Cut := [⟨27,12,true,(29749/125000)⟩, ⟨28,1,true,(29749/125000)⟩, ⟨29,3,true,(632651/1000000)⟩, ⟨0,0,true,(120911/250000)⟩, ⟨0,1,false,(19353/62500)⟩, ⟨1,1,true,(10063/40000)⟩, ⟨1,5,true,(156797/200000)⟩, ⟨3,5,true,(791303/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((120911/250000),(109131/200000)), ((10063/40000),(19353/62500)), ((401391/500000),(86763/100000)), ((632651/1000000),(426657/500000)), ((409921/500000),(868521/1000000)), ((791303/1000000),(426657/500000)), ((65503/200000),(386627/1000000)), ((168627/1000000),(66467/250000)), ((650423/1000000),(849919/1000000)), ((29641/100000),(569181/1000000)), ((59163/62500),1), ((75371/500000),(380573/1000000)), ((10063/40000),(150127/500000)), ((57197/62500),1)]
def cutGroup6 : List Cut := [⟨3,12,true,(10063/40000)⟩, ⟨4,11,true,(75371/500000)⟩, ⟨6,4,true,(409921/500000)⟩, ⟨6,12,false,(150127/500000)⟩, ⟨7,2,false,(86763/100000)⟩, ⟨7,10,true,(59163/62500)⟩, ⟨7,11,false,(76351/200000)⟩, ⟨30,11,false,(380573/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((120911/250000),(109131/200000)), ((10063/40000),(19353/62500)), ((401391/500000),(86763/100000)), ((632651/1000000),(426657/500000)), ((409921/500000),(868521/1000000)), ((791303/1000000),(424629/500000)), ((65503/200000),(386627/1000000)), ((18953/100000),(66467/250000)), ((135873/200000),(423469/500000)), ((77533/250000),(69639/125000)), ((59163/62500),1), ((75371/500000),(380573/1000000)), ((10063/40000),(150127/500000)), ((59927/62500),1)]
def cutGroup7 : List Cut := [⟨8,5,false,(424629/500000)⟩, ⟨8,13,true,(59927/62500)⟩, ⟨9,7,true,(86911/500000)⟩, ⟨11,8,false,(423469/500000)⟩, ⟨31,7,true,(18953/100000)⟩, ⟨12,8,true,(135873/200000)⟩, ⟨13,9,true,(77533/250000)⟩, ⟨14,9,false,(69639/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨15,7,false,(58123/250000)⟩, ⟨16,1,true,(56961/200000)⟩, ⟨16,6,false,(173291/500000)⟩, ⟨16,7,true,(24797/125000)⟩, ⟨32,1,false,(303659/1000000)⟩, ⟨32,6,true,(332889/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor17.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor17 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hACP hBEP hBFP hBHP hBPS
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
  exact coordinate_false p hbox hs hstate54

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := Stage0.phaseOne_box p hc hACP hBEP hBFP hBHP hBPS
  exact Stage1.excluded p hc hbox hACP hBEP hBFP hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rmppmp
