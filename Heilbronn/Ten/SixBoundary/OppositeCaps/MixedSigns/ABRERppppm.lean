module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rppppm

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf3 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb4 := (Bracket.fact (3,6,5) false) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (6,8,5) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb7 := (Bracket.fact (5,6,0) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 7) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,4,0)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (5,7,0) false
    exact h
  let tb8 := (Bracket.fact (5,7,0) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,9,0) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,9,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb11 := (Bracket.fact (6,9,3) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb12 := (Bracket.fact (6,9,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb13 := (Bracket.fact (6,9,4) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb14 := (Bracket.fact (7,9,4) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (0,8,7) true
    change 0 < sarea (W 0) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (0,8,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 4) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hnear hfar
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
  have hf16 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb17 := (Bracket.fact (2,5,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,9⟩) ht17
      (by decide : Plucker.infer ⟨2,0,4,7,9⟩ tb17 = some (Bracket.fact (2,7,9) true))
  let tb18 := (Bracket.fact (2,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,8), false, (5983173/13805000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,8) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((5983173/13805000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 4 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 45, 25], ⟨areaIndex (0,4,7), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [49, 39, 47, 43, 7], ⟨areaIndex (0,4,6), true, (157213/1000000)⟩⟩, ⟨.polynomial 2, [54, 27, 50, 34, 5], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩, ⟨.polynomial 3, [50, 17, 43, 26, 3], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 4, [53, 29, 49, 36, 3], ⟨areaIndex (2,3,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 5, [38, 51, 23, 58, 35, 53, 13], ⟨areaIndex (2,4,6), true, (12569/125000)⟩⟩, ⟨.polynomial 6, [33, 47, 25, 52, 29, 4, 8], ⟨areaIndex (0,5,6), true, (20467/200000)⟩⟩, ⟨.polynomial 7, [53, 38, 45, 43, 51, 1, 18], ⟨areaIndex (3,6,8), true, (57933/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,6,8), true, (57933/500000)⟩, ⟨areaIndex (0,5,6), true, (20467/200000)⟩, ⟨areaIndex (2,4,6), true, (12569/125000)⟩, ⟨areaIndex (2,3,7), true, (111043/1000000)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (0,4,7), true, (68553/500000)⟩, ⟨areaIndex (0,4,6), true, (157213/1000000)⟩, ⟨areaIndex (0,4,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 38, 35, 58, 51, 43, 16], ⟨areaIndex (2,4,6), true, (25947/250000)⟩⟩, ⟨.polynomial 9, [55, 47, 1], ⟨areaIndex (0,3,8), true, (150933/500000)⟩⟩, ⟨.polynomial 10, [7, 47, 25], ⟨areaIndex (0,4,8), true, (161553/500000)⟩⟩, ⟨.polynomial 11, [6, 43, 36], ⟨areaIndex (2,3,4), true, (297043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [23, 3, 10, 62, 2, 46, 36], ⟨areaIndex (3,6,8), true, (124417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [23, 43, 6, 63, 10, 45, 30], ⟨areaIndex (4,6,7), true, (1546/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [21, 36, 55, 60, 57, 41, 33], ⟨areaIndex (4,5,6), true, (64371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [21, 2, 53, 61, 63, 4], ⟨areaIndex (0,4,6), true, (164339/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,6), true, (164339/1000000)⟩, ⟨areaIndex (4,5,6), true, (64371/500000)⟩, ⟨areaIndex (4,6,7), true, (1546/15625)⟩, ⟨areaIndex (3,6,8), true, (124417/1000000)⟩, ⟨areaIndex (2,3,4), true, (297043/1000000)⟩, ⟨areaIndex (0,4,8), true, (161553/500000)⟩, ⟨areaIndex (0,3,8), true, (150933/500000)⟩, ⟨areaIndex (2,4,6), true, (25947/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [22, 3, 54, 62, 25, 40], ⟨areaIndex (3,4,6), false, (553073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,8, false⟩, [23, 4, 55, 63, 21, 18], ⟨areaIndex (4,6,8), false, (579687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [22, 33, 55, 15, 71, 6, 52], ⟨areaIndex (2,3,7), true, (591/5000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [22, 44, 51, 0, 31, 30], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [3, 6, 41, 45, 68, 4], ⟨areaIndex (0,4,7), true, (151789/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 34, 36, 7, 9, 56, 55], ⟨areaIndex (2,3,7), true, (62867/500000)⟩⟩, ⟨.polynomial 12, [68, 60, 9], ⟨areaIndex (0,3,8), true, (310417/1000000)⟩⟩, ⟨.polynomial 13, [2, 60, 38], ⟨areaIndex (0,4,8), true, (337789/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,8), true, (337789/1000000)⟩, ⟨areaIndex (0,3,8), true, (310417/1000000)⟩, ⟨areaIndex (2,3,7), true, (62867/500000)⟩, ⟨areaIndex (0,4,7), true, (151789/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (2,3,7), true, (591/5000)⟩, ⟨areaIndex (4,6,8), false, (579687/1000000)⟩, ⟨areaIndex (3,4,6), false, (553073/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 14, [2, 56, 49], ⟨areaIndex (2,3,4), true, (155867/500000)⟩⟩, ⟨.polynomial 15, [11, 40, 38], ⟨areaIndex (4,6,8), true, (17809/62500)⟩⟩, ⟨.polynomial 16, [74, 22, 73, 69, 34], ⟨areaIndex (0,4,1), true, (126211/1000000)⟩⟩, ⟨.polynomial 1, [75, 65, 73, 3, 33], ⟨areaIndex (0,4,6), true, (166711/1000000)⟩⟩, ⟨.polynomial 17, [76, 14, 0, 53, 11], ⟨areaIndex (0,4,7), true, (38047/250000)⟩⟩, ⟨.polynomial 5, [62, 75, 14, 82, 59, 77, 37], ⟨areaIndex (2,4,6), true, (13043/125000)⟩⟩, ⟨.polynomial 18, [0, 7, 4, 83, 61, 76, 39], ⟨areaIndex (2,6,8), true, (101077/1000000)⟩⟩, ⟨.polynomial 6, [58, 72, 50, 77, 54, 3, 33], ⟨areaIndex (0,5,6), true, (53467/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,5,6), true, (53467/500000)⟩, ⟨areaIndex (2,6,8), true, (101077/1000000)⟩, ⟨areaIndex (2,4,6), true, (13043/125000)⟩, ⟨areaIndex (0,4,7), true, (38047/250000)⟩, ⟨areaIndex (0,4,6), true, (166711/1000000)⟩, ⟨areaIndex (0,4,1), true, (126211/1000000)⟩, ⟨areaIndex (4,6,8), true, (17809/62500)⟩, ⟨areaIndex (2,3,4), true, (155867/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [78, 64, 71, 7, 77, 2, 43], ⟨areaIndex (3,6,7), true, (48371/500000)⟩⟩, ⟨.polynomial 7, [79, 64, 71, 8, 10, 3, 44], ⟨areaIndex (3,6,8), true, (63281/500000)⟩⟩, ⟨.polynomial 20, [84, 72, 3], ⟨areaIndex (0,2,8), true, (287077/1000000)⟩⟩, ⟨.polynomial 21, [81, 74, 2], ⟨areaIndex (0,3,7), true, (141371/500000)⟩⟩, ⟨.polynomial 9, [82, 74, 2], ⟨areaIndex (0,3,8), true, (156281/500000)⟩⟩, ⟨.polynomial 10, [8, 74, 52], ⟨areaIndex (0,4,8), true, (84547/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [48, 68, 6, 88, 9, 70, 55], ⟨areaIndex (4,6,7), true, (100977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [19, 67, 78, 89, 2, 73, 59], ⟨areaIndex (3,6,8), true, (32421/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,8), true, (32421/250000)⟩, ⟨areaIndex (4,6,7), true, (100977/1000000)⟩, ⟨areaIndex (0,4,8), true, (84547/250000)⟩, ⟨areaIndex (0,3,8), true, (156281/500000)⟩, ⟨areaIndex (0,3,7), true, (141371/500000)⟩, ⟨areaIndex (0,2,8), true, (287077/1000000)⟩, ⟨areaIndex (3,6,8), true, (63281/500000)⟩, ⟨areaIndex (3,6,7), true, (48371/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [46, 0, 78, 86, 88, 2], ⟨areaIndex (0,4,6), true, (20847/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [24, 2, 8, 66, 89, 0], ⟨areaIndex (0,4,7), true, (619/4000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [24, 55, 57, 3, 17, 77, 76], ⟨areaIndex (2,3,7), true, (128091/1000000)⟩⟩, ⟨.polynomial 12, [89, 81, 3], ⟨areaIndex (0,3,8), true, (78921/250000)⟩⟩, ⟨.polynomial 13, [2, 81, 59], ⟨areaIndex (0,4,8), true, (1363/4000)⟩⟩, ⟨.polynomial 14, [2, 77, 70], ⟨areaIndex (2,3,4), true, (314091/1000000)⟩⟩, ⟨.polynomial 1, [94, 84, 92, 1, 52], ⟨areaIndex (0,4,6), true, (16719/100000)⟩⟩, ⟨.polynomial 17, [95, 8, 0, 72, 30], ⟨areaIndex (0,4,7), true, (154819/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,7), true, (154819/1000000)⟩, ⟨areaIndex (0,4,6), true, (16719/100000)⟩, ⟨areaIndex (2,3,4), true, (314091/1000000)⟩, ⟨areaIndex (0,4,8), true, (1363/4000)⟩, ⟨areaIndex (0,3,8), true, (78921/250000)⟩, ⟨areaIndex (2,3,7), true, (128091/1000000)⟩, ⟨areaIndex (0,4,7), true, (619/4000)⟩, ⟨areaIndex (0,4,6), true, (20847/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [75, 89, 67, 94, 71, 1, 50], ⟨areaIndex (0,5,6), true, (53583/500000)⟩⟩, ⟨.polynomial 19, [95, 81, 88, 3, 13, 19, 60], ⟨areaIndex (3,6,7), true, (781/8000)⟩⟩, ⟨.polynomial 22, [99, 74, 87, 4, 15, 75, 59], ⟨areaIndex (2,7,8), true, (3901/40000)⟩⟩, ⟨.polynomial 21, [97, 90, 1], ⟨areaIndex (0,3,7), true, (2269/8000)⟩⟩, ⟨.polynomial 10, [4, 89, 67], ⟨areaIndex (0,4,8), true, (340819/1000000)⟩⟩, ⟨.polynomial 23, [85, 2, 68], ⟨areaIndex (2,4,8), true, (11341/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [64, 84, 5, 104, 6, 86, 71], ⟨areaIndex (4,6,7), true, (25333/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [35, 83, 94, 105, 11, 89, 75], ⟨areaIndex (3,6,8), true, (65103/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,6,8), true, (65103/500000)⟩, ⟨areaIndex (4,6,7), true, (25333/250000)⟩, ⟨areaIndex (2,4,8), true, (11341/40000)⟩, ⟨areaIndex (0,4,8), true, (340819/1000000)⟩, ⟨areaIndex (0,3,7), true, (2269/8000)⟩, ⟨areaIndex (2,7,8), true, (3901/40000)⟩, ⟨areaIndex (3,6,7), true, (781/8000)⟩, ⟨areaIndex (0,5,6), true, (53583/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [62, 0, 94, 102, 104, 3], ⟨areaIndex (0,4,6), true, (167201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [40, 2, 7, 82, 105, 0], ⟨areaIndex (0,4,7), true, (155267/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [40, 71, 73, 3, 12, 93, 92], ⟨areaIndex (2,3,7), true, (128469/1000000)⟩⟩, ⟨.polynomial 12, [105, 97, 3], ⟨areaIndex (0,3,8), true, (158103/500000)⟩⟩, ⟨.polynomial 13, [2, 97, 75], ⟨areaIndex (0,4,8), true, (341267/1000000)⟩⟩, ⟨.polynomial 14, [2, 93, 86], ⟨areaIndex (2,3,4), true, (314469/1000000)⟩⟩, ⟨.polynomial 15, [7, 77, 75], ⟨areaIndex (4,6,8), true, (71833/250000)⟩⟩, ⟨.polynomial 1, [111, 101, 109, 2, 69], ⟨areaIndex (0,4,6), true, (167273/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,6), true, (167273/1000000)⟩, ⟨areaIndex (4,6,8), true, (71833/250000)⟩, ⟨areaIndex (2,3,4), true, (314469/1000000)⟩, ⟨areaIndex (0,4,8), true, (341267/1000000)⟩, ⟨areaIndex (0,3,8), true, (158103/500000)⟩, ⟨areaIndex (2,3,7), true, (128469/1000000)⟩, ⟨areaIndex (0,4,7), true, (155267/1000000)⟩, ⟨areaIndex (0,4,6), true, (167201/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [112, 9, 0, 89, 47], ⟨areaIndex (0,4,7), true, (155279/1000000)⟩⟩, ⟨.polynomial 18, [35, 5, 2, 118, 11, 111, 74], ⟨areaIndex (2,6,8), true, (51281/500000)⟩⟩, ⟨.polynomial 6, [93, 107, 85, 112, 89, 2, 68], ⟨areaIndex (0,5,6), true, (53603/500000)⟩⟩, ⟨.polynomial 19, [113, 99, 106, 5, 15, 37, 78], ⟨areaIndex (3,6,7), true, (9781/100000)⟩⟩, ⟨.polynomial 20, [118, 106, 2], ⟨areaIndex (0,2,8), true, (144281/500000)⟩⟩, ⟨.polynomial 21, [115, 108, 1], ⟨areaIndex (0,3,7), true, (28381/100000)⟩⟩, ⟨.polynomial 10, [5, 107, 85], ⟨areaIndex (0,4,8), true, (341279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [81, 101, 4, 121, 6, 103, 88], ⟨areaIndex (4,6,7), true, (50697/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,6,7), true, (50697/500000)⟩, ⟨areaIndex (0,4,8), true, (341279/1000000)⟩, ⟨areaIndex (0,3,7), true, (28381/100000)⟩, ⟨areaIndex (0,2,8), true, (144281/500000)⟩, ⟨areaIndex (3,6,7), true, (9781/100000)⟩, ⟨areaIndex (0,5,6), true, (53603/500000)⟩, ⟨areaIndex (2,6,8), true, (51281/500000)⟩, ⟨areaIndex (0,4,7), true, (155279/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [52, 100, 111, 122, 12, 106, 92], ⟨areaIndex (3,6,8), true, (130293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [79, 0, 111, 119, 121, 2], ⟨areaIndex (0,4,6), true, (6691/40000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [57, 2, 6, 99, 122, 0], ⟨areaIndex (0,4,7), true, (155357/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [57, 88, 90, 3, 13, 110, 109], ⟨areaIndex (2,3,7), true, (12853/100000)⟩⟩, ⟨.polynomial 12, [122, 114, 3], ⟨areaIndex (0,3,8), true, (316293/1000000)⟩⟩, ⟨.polynomial 13, [2, 114, 92], ⟨areaIndex (0,4,8), true, (341357/1000000)⟩⟩, ⟨.polynomial 14, [2, 110, 103], ⟨areaIndex (2,3,4), true, (31453/100000)⟩⟩, ⟨.polynomial 1, [127, 117, 125, 1, 85], ⟨areaIndex (0,4,6), true, (20911/125000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,6), true, (20911/125000)⟩, ⟨areaIndex (2,3,4), true, (31453/100000)⟩, ⟨areaIndex (0,4,8), true, (341357/1000000)⟩, ⟨areaIndex (0,3,8), true, (316293/1000000)⟩, ⟨areaIndex (2,3,7), true, (12853/100000)⟩, ⟨areaIndex (0,4,7), true, (155357/1000000)⟩, ⟨areaIndex (0,4,6), true, (6691/40000)⟩, ⟨areaIndex (3,6,8), true, (130293/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [128, 8, 0, 105, 63], ⟨areaIndex (0,4,7), true, (155359/1000000)⟩⟩, ⟨.polynomial 6, [108, 122, 100, 127, 104, 1, 83], ⟨areaIndex (0,5,6), true, (107213/1000000)⟩⟩, ⟨.polynomial 19, [128, 114, 121, 3, 12, 52, 93], ⟨areaIndex (3,6,7), true, (48923/500000)⟩⟩, ⟨.polynomial 22, [132, 107, 120, 4, 14, 108, 92], ⟨areaIndex (2,7,8), true, (48869/500000)⟩⟩, ⟨.polynomial 21, [130, 123, 1], ⟨areaIndex (0,3,7), true, (141923/500000)⟩⟩, ⟨.polynomial 23, [117, 1, 100], ⟨areaIndex (2,4,8), true, (141869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [96, 116, 4, 136, 5, 118, 103], ⟨areaIndex (4,6,7), true, (25351/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [67, 115, 126, 137, 10, 121, 107], ⟨areaIndex (3,6,8), true, (32577/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,8), true, (32577/250000)⟩, ⟨areaIndex (4,6,7), true, (25351/250000)⟩, ⟨areaIndex (2,4,8), true, (141869/500000)⟩, ⟨areaIndex (0,3,7), true, (141923/500000)⟩, ⟨areaIndex (2,7,8), true, (48869/500000)⟩, ⟨areaIndex (3,6,7), true, (48923/500000)⟩, ⟨areaIndex (0,5,6), true, (107213/1000000)⟩, ⟨areaIndex (0,4,7), true, (155359/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [71, 1, 5, 113, 136, 8], ⟨areaIndex (0,4,7), true, (38843/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [71, 102, 104, 2, 10, 124, 123], ⟨areaIndex (2,3,7), true, (6427/50000)⟩⟩, ⟨.polynomial 12, [136, 128, 2], ⟨areaIndex (0,3,8), true, (79077/250000)⟩⟩, ⟨.polynomial 13, [2, 128, 106], ⟨areaIndex (0,4,8), true, (85343/250000)⟩⟩, ⟨.polynomial 14, [2, 124, 117], ⟨areaIndex (2,3,4), true, (15727/50000)⟩⟩, ⟨.polynomial 15, [6, 108, 106], ⟨areaIndex (4,6,8), true, (71851/250000)⟩⟩, ⟨.polynomial 1, [142, 132, 140, 2, 100], ⟨areaIndex (0,4,6), true, (16729/100000)⟩⟩, ⟨.polynomial 18, [65, 4, 1, 148, 9, 141, 104], ⟨areaIndex (2,6,8), true, (51303/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,6,8), true, (51303/500000)⟩, ⟨areaIndex (0,4,6), true, (16729/100000)⟩, ⟨areaIndex (4,6,8), true, (71851/250000)⟩, ⟨areaIndex (2,3,4), true, (15727/50000)⟩, ⟨areaIndex (0,4,8), true, (85343/250000)⟩, ⟨areaIndex (0,3,8), true, (79077/250000)⟩, ⟨areaIndex (2,3,7), true, (6427/50000)⟩, ⟨areaIndex (0,4,7), true, (38843/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [123, 137, 115, 142, 119, 1, 98], ⟨areaIndex (0,5,6), true, (53607/500000)⟩⟩, ⟨.polynomial 19, [143, 129, 136, 4, 12, 67, 108], ⟨areaIndex (3,6,7), true, (97853/1000000)⟩⟩, ⟨.polynomial 20, [148, 136, 2], ⟨areaIndex (0,2,8), true, (144303/500000)⟩⟩, ⟨.polynomial 21, [145, 138, 1], ⟨areaIndex (0,3,7), true, (283853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [110, 130, 3, 150, 11, 132, 117], ⟨areaIndex (4,6,7), true, (50703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [81, 129, 140, 151, 10, 135, 121], ⟨areaIndex (3,6,8), true, (13031/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [85, 1, 4, 127, 150, 7], ⟨areaIndex (0,4,7), true, (1243/8000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [86, 2, 5, 128, 150, 76, 144], ⟨areaIndex (0,1,7), true, (132979/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,1,7), true, (132979/1000000)⟩, ⟨areaIndex (0,4,7), true, (1243/8000)⟩, ⟨areaIndex (3,6,8), true, (13031/100000)⟩, ⟨areaIndex (4,6,7), true, (50703/500000)⟩, ⟨areaIndex (0,3,7), true, (283853/1000000)⟩, ⟨areaIndex (0,2,8), true, (144303/500000)⟩, ⟨areaIndex (3,6,7), true, (97853/1000000)⟩, ⟨areaIndex (0,5,6), true, (53607/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [86, 117, 119, 3, 11, 139, 138], ⟨areaIndex (2,3,7), true, (128541/1000000)⟩⟩, ⟨.polynomial 12, [151, 143, 3], ⟨areaIndex (0,3,8), true, (31631/100000)⟩⟩, ⟨.polynomial 13, [3, 143, 121], ⟨areaIndex (0,4,8), true, (2731/8000)⟩⟩, ⟨.polynomial 14, [2, 139, 132], ⟨areaIndex (2,3,4), true, (314541/1000000)⟩⟩, ⟨.polynomial 1, [156, 146, 154, 1, 114], ⟨areaIndex (0,4,6), true, (167291/1000000)⟩⟩, ⟨.polynomial 6, [136, 150, 128, 155, 132, 0, 111], ⟨areaIndex (0,5,6), true, (21443/200000)⟩⟩, ⟨.polynomial 19, [156, 142, 149, 2, 10, 80, 121], ⟨areaIndex (3,6,7), true, (48927/500000)⟩⟩, ⟨.polynomial 22, [160, 135, 148, 3, 12, 136, 120], ⟨areaIndex (2,7,8), true, (6109/62500)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,7,8), true, (6109/62500)⟩, ⟨areaIndex (3,6,7), true, (48927/500000)⟩, ⟨areaIndex (0,5,6), true, (21443/200000)⟩, ⟨areaIndex (0,4,6), true, (167291/1000000)⟩, ⟨areaIndex (2,3,4), true, (314541/1000000)⟩, ⟨areaIndex (0,4,8), true, (2731/8000)⟩, ⟨areaIndex (0,3,8), true, (31631/100000)⟩, ⟨areaIndex (2,3,7), true, (128541/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [138, 151, 85, 1, 159, 11, 121], ⟨areaIndex (1,6,7), true, (95449/1000000)⟩⟩, ⟨.polynomial 21, [159, 152, 2], ⟨areaIndex (0,3,7), true, (141927/500000)⟩⟩, ⟨.polynomial 23, [146, 2, 129], ⟨areaIndex (2,4,8), true, (8867/31250)⟩⟩, ⟨.polynomial 25, [144, 143, 2], ⟨areaIndex (2,1,7), true, (281449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [126, 146, 6, 166, 13, 148, 133], ⟨areaIndex (4,6,7), true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, true⟩, [126, 142, 14, 3, 122, 119], ⟨areaIndex (4,1,7), false, (566387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [101, 1, 7, 143, 166, 9], ⟨areaIndex (0,4,7), true, (9711/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [101, 132, 134, 2, 11, 154, 153], ⟨areaIndex (2,3,7), true, (64271/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,7), true, (64271/500000)⟩, ⟨areaIndex (0,4,7), true, (9711/62500)⟩, ⟨areaIndex (4,1,7), false, (566387/1000000)⟩, ⟨areaIndex (4,6,7), true, (101407/1000000)⟩, ⟨areaIndex (2,1,7), true, (281449/1000000)⟩, ⟨areaIndex (2,4,8), true, (8867/31250)⟩, ⟨areaIndex (0,3,7), true, (141927/500000)⟩, ⟨areaIndex (1,6,7), true, (95449/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [1, 157, 135], ⟨areaIndex (0,4,8), true, (5334/15625)⟩⟩, ⟨.polynomial 14, [1, 153, 146], ⟨areaIndex (2,3,4), true, (157271/500000)⟩⟩, ⟨.polynomial 15, [5, 137, 135], ⟨areaIndex (4,6,8), true, (287407/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,6,8), true, (287407/1000000)⟩, ⟨areaIndex (2,3,4), true, (157271/500000)⟩, ⟨areaIndex (0,4,8), true, (5334/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-5334/15625),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-157271/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-8867/31250),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-287407/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-167291/1000000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-64271/500000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-132979/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-9711/62500),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-281449/1000000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,3,8,7) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation26
def terms : SignedPoly := earSupportTerms (1,0,2,7,4) true (323761/250000)
end CoordinateRelation26
def factor26 : Polynomial := [((-728657/1000000),[5]), ((728657/1000000),[0]), ((323761/250000),[5, 8]), ((-323761/250000),[0, 8])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-31631/100000),[])]
def factor28 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-141927/500000),[])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,6) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]
def factor40 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state15, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (5334/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((5334/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (157271/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((157271/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (8867/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((8867/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (4,6,8), true, (287407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((287407/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (167291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((167291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (64271/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((64271/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (132979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((132979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (9711/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((9711/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
  · have he := hb (⟨areaIndex (2,1,7), true, (281449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((281449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,3,8,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 7 4 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,0,2), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,7), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,7,4), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (4,1,7), false, (566387/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((566387/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,3,8), true, (31631/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((31631/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (141927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((141927/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,6) [7] false (by decide +kernel)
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

def terminalBox : Box := [((7961/62500),(10973/20000)), ((12479/100000),(437381/1000000)), ((71633/100000),(854639/1000000)), ((71633/100000),(854639/1000000)), ((71633/100000),(854639/1000000)), ((71633/100000),(54539/62500)), ((41709/250000),(536239/1000000)), ((153847/1000000),(112517/250000)), ((113589/200000),(426263/500000)), ((337943/1000000),(607911/1000000)), ((178917/200000),1), ((27377/125000),(64343/125000)), ((12479/100000),(263397/500000)), ((43151/50000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(517631/1000000)), ((482369/1000000),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((165353/250000),1), ((31/251),(535119/1000000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,0,false,(558181/1000000)⟩, ⟨1,5,true,(441819/1000000)⟩, ⟨2,11,false,(535119/1000000)⟩, ⟨3,1,false,(517631/1000000)⟩, ⟨3,2,true,(482369/1000000)⟩, ⟨4,10,true,(285369/500000)⟩, ⟨5,10,true,(165353/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(517631/1000000)), ((482369/1000000),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((31/251),(77289/125000)), ((31/251),(587707/1000000)), ((176601/1000000),(220/251)), ((170709/1000000),(136361/200000)), ((165353/250000),1), ((31/251),(535119/1000000)), ((31/251),(31657/55000)), ((39161/62500),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(22721/40000)⟩, ⟨7,13,true,(39161/62500)⟩, ⟨8,6,false,(77289/125000)⟩, ⟨9,7,false,(161721/250000)⟩, ⟨10,7,false,(587707/1000000)⟩, ⟨11,9,true,(170709/1000000)⟩, ⟨12,8,true,(176601/1000000)⟩, ⟨13,9,false,(136361/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(558181/1000000)), ((31/251),(517631/1000000)), ((482369/1000000),(220/251)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((355343/500000),(220/251)), ((164463/1000000),(295273/500000)), ((31/251),(462333/1000000)), ((400319/1000000),(220/251)), ((170709/1000000),(161721/250000)), ((165353/250000),1), ((31/251),(535119/1000000)), ((31/251),(31657/55000)), ((39161/62500),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(462333/1000000)⟩, ⟨15,6,false,(295273/500000)⟩, ⟨16,6,true,(164463/1000000)⟩, ⟨17,8,true,(348541/1000000)⟩, ⟨18,8,true,(400319/1000000)⟩, ⟨18,9,false,(161721/250000)⟩, ⟨19,5,true,(355343/500000)⟩, ⟨20,4,true,(111239/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(558181/1000000)), ((31/251),(470329/1000000)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((164463/1000000),(295273/500000)), ((31/251),(462333/1000000)), ((11253/20000),(220/251)), ((253/1000),(161721/250000)), ((165353/250000),1), ((108923/500000),(535119/1000000)), ((31/251),(138761/250000)), ((39161/62500),1)]
def cutGroup3 : List Cut := [⟨20,12,false,(138761/250000)⟩, ⟨21,4,true,(355343/500000)⟩, ⟨22,2,true,(529671/1000000)⟩, ⟨23,9,true,(253/1000)⟩, ⟨24,1,false,(470329/1000000)⟩, ⟨25,2,true,(355343/500000)⟩, ⟨26,8,true,(11253/20000)⟩, ⟨27,11,true,(108923/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(558181/1000000)), ((31/251),(470329/1000000)), ((355343/500000),(429401/500000)), ((356569/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((164463/1000000),(563641/1000000)), ((126479/1000000),(462333/1000000)), ((11253/20000),(220/251)), ((253/1000),(161721/250000)), ((888697/1000000),1), ((108923/500000),(535119/1000000)), ((31/251),(138761/250000)), ((857557/1000000),1)]
def cutGroup4 : List Cut := [⟨0,3,true,(356569/500000)⟩, ⟨4,10,true,(332539/500000)⟩, ⟨5,2,false,(429401/500000)⟩, ⟨5,10,true,(888697/1000000)⟩, ⟨6,13,true,(200997/250000)⟩, ⟨7,13,true,(857557/1000000)⟩, ⟨28,7,true,(126479/1000000)⟩, ⟨8,6,false,(563641/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(558181/1000000)), ((31/251),(470329/1000000)), ((355343/500000),(429401/500000)), ((356569/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((10291/62500),(563641/1000000)), ((75369/500000),(460961/1000000)), ((11253/20000),(856907/1000000)), ((71141/250000),(161721/250000)), ((888697/1000000),1), ((108923/500000),(133129/250000)), ((31/251),(138761/250000)), ((857557/1000000),1)]
def cutGroup5 : List Cut := [⟨8,11,false,(133129/250000)⟩, ⟨29,8,false,(429401/500000)⟩, ⟨30,8,false,(856907/1000000)⟩, ⟨31,9,true,(140663/500000)⟩, ⟨32,7,true,(75369/500000)⟩, ⟨14,7,false,(460961/1000000)⟩, ⟨16,6,true,(10291/62500)⟩, ⟨33,9,true,(71141/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126479/1000000),(558181/1000000)), ((31/251),(470329/1000000)), ((355343/500000),(429401/500000)), ((356569/500000),(873521/1000000)), ((355343/500000),(429401/500000)), ((356569/500000),(873521/1000000)), ((10291/62500),(563641/1000000)), ((75369/500000),(460961/1000000)), ((11253/20000),(856907/1000000)), ((71141/250000),(627297/1000000)), ((888697/1000000),1), ((108923/500000),(133129/250000)), ((12449/100000),(106921/200000)), ((857557/1000000),1)]
def cutGroup6 : List Cut := [⟨18,9,false,(627297/1000000)⟩, ⟨19,5,true,(356569/500000)⟩, ⟨34,4,false,(429401/500000)⟩, ⟨35,0,true,(126479/1000000)⟩, ⟨20,3,false,(873521/1000000)⟩, ⟨20,12,false,(106921/200000)⟩, ⟨36,5,false,(873521/1000000)⟩, ⟨37,12,true,(12449/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126649/1000000),(558181/1000000)), ((12449/100000),(441363/1000000)), ((356569/500000),(429401/500000)), ((356569/500000),(429401/500000)), ((356569/500000),(429401/500000)), ((356569/500000),(873521/1000000)), ((10291/62500),(13977/25000)), ((75369/500000),(460961/1000000)), ((11253/20000),(856907/1000000)), ((328751/1000000),(627297/1000000)), ((888697/1000000),1), ((108923/500000),(133129/250000)), ((12449/100000),(106921/200000)), ((857557/1000000),1)]
def cutGroup7 : List Cut := [⟨38,1,true,(12449/100000)⟩, ⟨21,3,false,(429401/500000)⟩, ⟨21,4,true,(356569/500000)⟩, ⟨23,9,true,(328751/1000000)⟩, ⟨24,1,false,(441363/1000000)⟩, ⟨39,6,false,(13977/25000)⟩, ⟨25,2,true,(356569/500000)⟩, ⟨40,0,true,(126649/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126649/1000000),(10973/20000)), ((124519/1000000),(441363/1000000)), ((356569/500000),(854639/1000000)), ((71633/100000),(429401/500000)), ((356569/500000),(429401/500000)), ((356569/500000),(873521/1000000)), ((10291/62500),(13977/25000)), ((75369/500000),(460961/1000000)), ((11253/20000),(856907/1000000)), ((328751/1000000),(627297/1000000)), ((178917/200000),1), ((27377/125000),(258713/500000)), ((124519/1000000),(106921/200000)), ((857557/1000000),1)]
def cutGroup8 : List Cut := [⟨41,1,true,(124519/1000000)⟩, ⟨27,11,true,(27377/125000)⟩, ⟨0,3,true,(71633/100000)⟩, ⟨1,0,false,(10973/20000)⟩, ⟨2,11,false,(258713/500000)⟩, ⟨42,12,true,(124519/1000000)⟩, ⟨5,2,false,(854639/1000000)⟩, ⟨5,10,true,(178917/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126649/1000000),(10973/20000)), ((124519/1000000),(441363/1000000)), ((356569/500000),(854639/1000000)), ((71633/100000),(429401/500000)), ((356569/500000),(429401/500000)), ((356569/500000),(436673/500000)), ((10291/62500),(550777/1000000)), ((153847/1000000),(112517/250000)), ((11253/20000),(426263/500000)), ((328751/1000000),(627297/1000000)), ((178917/200000),1), ((27377/125000),(64343/125000)), ((124519/1000000),(106921/200000)), ((43151/50000),1)]
def cutGroup9 : List Cut := [⟨7,5,false,(436673/500000)⟩, ⟨7,13,true,(43151/50000)⟩, ⟨8,6,false,(550777/1000000)⟩, ⟨8,11,false,(64343/125000)⟩, ⟨29,8,false,(854639/1000000)⟩, ⟨30,8,false,(426263/500000)⟩, ⟨32,7,true,(153847/1000000)⟩, ⟨14,7,false,(112517/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((7961/62500),(10973/20000)), ((124519/1000000),(441363/1000000)), ((356569/500000),(854639/1000000)), ((71633/100000),(429401/500000)), ((356569/500000),(854639/1000000)), ((71633/100000),(436673/500000)), ((41709/250000),(536239/1000000)), ((153847/1000000),(112517/250000)), ((113589/200000),(426263/500000)), ((328751/1000000),(607911/1000000)), ((178917/200000),1), ((27377/125000),(64343/125000)), ((124519/1000000),(263397/500000)), ((43151/50000),1)]
def cutGroup10 : List Cut := [⟨15,6,false,(536239/1000000)⟩, ⟨16,6,true,(41709/250000)⟩, ⟨18,8,true,(113589/200000)⟩, ⟨18,9,false,(607911/1000000)⟩, ⟨19,5,true,(71633/100000)⟩, ⟨34,4,false,(854639/1000000)⟩, ⟨35,0,true,(7961/62500)⟩, ⟨20,12,false,(263397/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨36,5,false,(54539/62500)⟩, ⟨37,12,true,(12479/100000)⟩, ⟨38,1,true,(12479/100000)⟩, ⟨21,3,false,(854639/1000000)⟩, ⟨21,4,true,(71633/100000)⟩, ⟨23,9,true,(337943/1000000)⟩, ⟨24,1,false,(437381/1000000)⟩, ⟨25,2,true,(71633/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state15, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hACP hAPR hBEP hBFP hBHP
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
  exact coordinate_bounds p hs hstate15

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (6,9,3) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-131524604477/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-16983697163/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5907538383/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-9207908151/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-241336757403/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-58324197037/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-180091/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-133131/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-97012938531/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-36468741187/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-22059136759/125000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((36475072169/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((3560646347/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-13228395761/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,8,7) true
    change 0 < sarea (W 0) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (0,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 4) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb18 := (Bracket.fact (2,4,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 0 true
            [(1,[0, 4]), (-1,[0, 1]), (1,[1])] ((6663096017/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 5) (W 0) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (25500755551/40000000000)⟩, ⟨areaIndex (3,1,9), false, (12395875823/20000000000)⟩, ⟨areaIndex (3,4,8), false, (18030717641/100000000000)⟩, ⟨areaIndex (3,4,1), false, (17194816099/20000000000)⟩, ⟨areaIndex (2,1,7), false, (355450556477/500000000000)⟩, ⟨areaIndex (2,5,1), false, (25046573281/31250000000)⟩, ⟨areaIndex (2,4,1), false, (17407593037/20000000000)⟩, ⟨areaIndex (2,3,1), false, (39805234611/62500000000)⟩, ⟨areaIndex (2,3,4), false, (623757419511/1000000000000)⟩, ⟨areaIndex (0,4,8), false, (635623/1000000)⟩, ⟨areaIndex (0,3,8), false, (26218105751/50000000000)⟩, ⟨areaIndex (0,3,5), false, (854639/1000000)⟩, ⟨areaIndex (0,3,4), false, (810160132971/1000000000000)⟩, ⟨areaIndex (0,2,7), false, (493658025341/1000000000000)⟩, ⟨areaIndex (0,2,5), false, (6663096017/10000000000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (1157215123/3125000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (31555401963/250000000000)⟩, ⟨areaIndex (4,5,1), true, (2805183901/20000000000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (71633/100000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (71633/100000)⟩, ⟨areaIndex (3,4,5), true, (145361/1000000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (71633/100000)⟩, ⟨areaIndex (2,4,5), true, (103007020069/500000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (94268861907/1000000000000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (71633/100000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (25500755551/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((25500755551/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (12395875823/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((12395875823/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (18030717641/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((18030717641/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (17194816099/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((17194816099/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (355450556477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((355450556477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25046573281/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25046573281/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17407593037/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17407593037/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (39805234611/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((39805234611/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (623757419511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((623757419511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (635623/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((635623/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (26218105751/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((26218105751/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (854639/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((854639/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (810160132971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((810160132971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (493658025341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((493658025341/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (6663096017/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6663096017/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1157215123/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1157215123/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (31555401963/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-31555401963/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (2805183901/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-2805183901/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (71633/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-71633/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (71633/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-71633/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (145361/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-145361/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (71633/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-71633/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (103007020069/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-103007020069/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (94268861907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-94268861907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (71633/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-71633/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 3 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 3 4 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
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
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    signed_clause hs C21.terms (by simpa [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [40, 36, 29], ⟨areaIndex (2,3,4), true, (70067/250000)⟩⟩, ⟨.polynomial 1, [57, 37, 55, 38, 5], ⟨areaIndex (0,2,4), true, (18331/62500)⟩⟩, ⟨.polynomial 2, [1, 29, 44, 33, 5], ⟨areaIndex (2,3,5), true, (280689/1000000)⟩⟩, ⟨.polynomial 3, [1, 32, 55, 39, 11], ⟨areaIndex (0,4,7), true, (73601/500000)⟩⟩, ⟨.polynomial 4, [41, 33, 40, 34, 12], ⟨areaIndex (4,1,7), true, (53401/250000)⟩⟩, ⟨.polynomial 5, [55, 22, 51, 32, 6], ⟨areaIndex (0,5,1), true, (149349/1000000)⟩⟩, ⟨.polynomial 6, [44, 55, 29, 63, 40, 58, 17], ⟨areaIndex (2,4,6), true, (13959/125000)⟩⟩, ⟨.polynomial 7, [45, 55, 29, 64, 43, 58, 19], ⟨areaIndex (2,5,7), true, (163851/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,7), true, (163851/1000000)⟩, ⟨areaIndex (2,4,6), true, (13959/125000)⟩, ⟨areaIndex (0,5,1), true, (149349/1000000)⟩, ⟨areaIndex (4,1,7), true, (53401/250000)⟩, ⟨areaIndex (0,4,7), true, (73601/500000)⟩, ⟨areaIndex (2,3,5), true, (280689/1000000)⟩, ⟨areaIndex (0,2,4), true, (18331/62500)⟩, ⟨areaIndex (2,3,4), true, (70067/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 55, 29, 65, 43, 59, 20], ⟨areaIndex (2,5,8), true, (328309/1000000)⟩⟩, ⟨.polynomial 9, [2, 56, 29, 66, 44, 58, 21], ⟨areaIndex (2,6,8), true, (102511/1000000)⟩⟩, ⟨.polynomial 10, [9, 53, 39, 63, 46, 57, 19], ⟨areaIndex (2,3,7), true, (122649/1000000)⟩⟩, ⟨.polynomial 11, [60, 3, 56, 8, 59, 45, 25], ⟨areaIndex (3,6,7), true, (100987/1000000)⟩⟩, ⟨.polynomial 12, [61, 3, 56, 9, 59, 46, 26], ⟨areaIndex (3,6,8), true, (61971/500000)⟩⟩, ⟨.polynomial 13, [67, 41, 56, 12, 66, 42, 25], ⟨areaIndex (2,7,8), true, (48113/500000)⟩⟩, ⟨.polynomial 14, [69, 58, 4], ⟨areaIndex (0,2,8), true, (288511/1000000)⟩⟩, ⟨.polynomial 15, [64, 60, 3], ⟨areaIndex (0,3,7), true, (286987/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,7), true, (286987/1000000)⟩, ⟨areaIndex (0,2,8), true, (288511/1000000)⟩, ⟨areaIndex (2,7,8), true, (48113/500000)⟩, ⟨areaIndex (3,6,8), true, (61971/500000)⟩, ⟨areaIndex (3,6,7), true, (100987/1000000)⟩, ⟨areaIndex (2,3,7), true, (122649/1000000)⟩, ⟨areaIndex (2,6,8), true, (102511/1000000)⟩, ⟨areaIndex (2,5,8), true, (328309/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 60, 3], ⟨areaIndex (0,3,8), true, (154971/500000)⟩⟩, ⟨.polynomial 17, [13, 60, 36], ⟨areaIndex (0,4,8), true, (166601/500000)⟩⟩, ⟨.polynomial 18, [7, 54, 47], ⟨areaIndex (2,3,4), true, (308649/1000000)⟩⟩, ⟨.polynomial 19, [55, 5, 38], ⟨areaIndex (2,4,8), true, (141113/500000)⟩⟩, ⟨.polynomial 20, [12, 6, 36], ⟨areaIndex (2,5,8), true, (353077/1000000)⟩⟩, ⟨.polynomial 21, [2], ⟨areaIndex (2,3,1), true, (308649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [35, 54, 67, 77, 5, 61, 47], ⟨areaIndex (3,6,8), true, (133869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [33, 0, 67, 72, 75, 5], ⟨areaIndex (0,4,6), true, (91091/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,6), true, (91091/500000)⟩, ⟨areaIndex (3,6,8), true, (133869/1000000)⟩, ⟨areaIndex (2,3,1), true, (308649/1000000)⟩, ⟨areaIndex (2,5,8), true, (353077/1000000)⟩, ⟨areaIndex (2,4,8), true, (141113/500000)⟩, ⟨areaIndex (2,3,4), true, (308649/1000000)⟩, ⟨areaIndex (0,4,8), true, (166601/500000)⟩, ⟨areaIndex (0,3,8), true, (154971/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [34, 1, 68, 73, 36, 52], ⟨areaIndex (3,4,6), false, (506289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,8, false⟩, [35, 2, 69, 74, 34, 27], ⟨areaIndex (4,6,8), false, (55267/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [36, 3, 70, 75, 20, 53, 44], ⟨areaIndex (5,1,6), true, (36137/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [34, 53, 60, 68, 65, 58, 51], ⟨areaIndex (4,5,6), true, (30121/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [33, 1, 61, 62, 34, 52], ⟨areaIndex (4,1,6), false, (326059/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [34, 2, 62, 63, 65, 51, 24], ⟨areaIndex (4,6,7), true, (53497/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [5, 0, 18, 59, 82, 6], ⟨areaIndex (0,4,7), true, (180127/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 46, 50, 1, 12, 72, 70], ⟨areaIndex (2,3,7), true, (3459/25000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,7), true, (3459/25000)⟩, ⟨areaIndex (0,4,7), true, (180127/1000000)⟩, ⟨areaIndex (4,6,7), true, (53497/500000)⟩, ⟨areaIndex (4,1,6), false, (326059/500000)⟩, ⟨areaIndex (4,5,6), true, (30121/200000)⟩, ⟨areaIndex (5,1,6), true, (36137/125000)⟩, ⟨areaIndex (4,6,8), false, (55267/125000)⟩, ⟨areaIndex (3,4,6), false, (506289/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 4,1, true⟩, [6, 47, 51, 2, 3, 32], ⟨areaIndex (4,1,7), false, (511417/1000000)⟩⟩, ⟨.polynomial 22, [82, 77, 10], ⟨areaIndex (0,3,8), true, (319869/1000000)⟩⟩, ⟨.polynomial 23, [3, 77, 53], ⟨areaIndex (0,4,8), true, (366127/1000000)⟩⟩, ⟨.polynomial 0, [3, 71, 64], ⟨areaIndex (2,3,4), true, (8109/25000)⟩⟩, ⟨.polynomial 24, [65, 24, 6], ⟨areaIndex (3,4,6), true, (300981/1000000)⟩⟩, ⟨.polynomial 25, [7, 56, 52], ⟨areaIndex (4,6,8), true, (146497/500000)⟩⟩, ⟨.polynomial 26, [90, 82, 87, 3, 48], ⟨areaIndex (0,4,6), true, (94011/500000)⟩⟩, ⟨.polynomial 2, [3, 66, 17, 70, 42], ⟨areaIndex (2,3,5), true, (322439/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,5), true, (322439/1000000)⟩, ⟨areaIndex (0,4,6), true, (94011/500000)⟩, ⟨areaIndex (4,6,8), true, (146497/500000)⟩, ⟨areaIndex (3,4,6), true, (300981/1000000)⟩, ⟨areaIndex (2,3,4), true, (8109/25000)⟩, ⟨areaIndex (0,4,8), true, (366127/1000000)⟩, ⟨areaIndex (0,3,8), true, (319869/1000000)⟩, ⟨areaIndex (4,1,7), false, (511417/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [92, 10, 1, 69, 15], ⟨areaIndex (0,4,7), true, (453/2500)⟩⟩, ⟨.polynomial 6, [79, 90, 13, 98, 75, 93, 52], ⟨areaIndex (2,4,6), true, (57163/500000)⟩⟩, ⟨.polynomial 7, [80, 26, 64, 99, 78, 93, 54], ⟨areaIndex (2,5,7), true, (82941/500000)⟩⟩, ⟨.polynomial 9, [1, 9, 5, 100, 23, 92, 55], ⟨areaIndex (2,6,8), true, (111169/1000000)⟩⟩, ⟨.polynomial 28, [7, 87, 14, 10, 73, 88, 53], ⟨areaIndex (3,6,7), true, (111487/1000000)⟩⟩, ⟨.polynomial 12, [94, 24, 89, 5, 11, 79, 59], ⟨areaIndex (3,6,8), true, (13893/100000)⟩⟩, ⟨.polynomial 13, [100, 74, 89, 10, 31, 75, 58], ⟨areaIndex (2,7,8), true, (102379/1000000)⟩⟩, ⟨.polynomial 14, [102, 91, 3], ⟨areaIndex (0,2,8), true, (297169/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,8), true, (297169/1000000)⟩, ⟨areaIndex (2,7,8), true, (102379/1000000)⟩, ⟨areaIndex (3,6,8), true, (13893/100000)⟩, ⟨areaIndex (3,6,7), true, (111487/1000000)⟩, ⟨areaIndex (2,6,8), true, (111169/1000000)⟩, ⟨areaIndex (2,5,7), true, (82941/500000)⟩, ⟨areaIndex (2,4,6), true, (57163/500000)⟩, ⟨areaIndex (0,4,7), true, (453/2500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 15, [97, 93, 3], ⟨areaIndex (0,3,7), true, (297487/1000000)⟩⟩, ⟨.polynomial 16, [98, 93, 3], ⟨areaIndex (0,3,8), true, (32493/100000)⟩⟩, ⟨.polynomial 17, [9, 93, 69], ⟨areaIndex (0,4,8), true, (459/1250)⟩⟩, ⟨.polynomial 19, [87, 4, 70], ⟨areaIndex (2,4,8), true, (288379/1000000)⟩⟩, ⟨.polynomial 20, [9, 5, 68], ⟨areaIndex (2,5,8), true, (361261/1000000)⟩⟩, ⟨.polynomial 29, [82, 8, 23], ⟨areaIndex (3,4,6), true, (311481/1000000)⟩⟩, ⟨.polynomial 21, [18], ⟨areaIndex (2,3,1), true, (8109/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [65, 9, 99, 104, 107, 4], ⟨areaIndex (0,4,6), true, (47053/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,4,6), true, (47053/250000)⟩, ⟨areaIndex (2,3,1), true, (8109/25000)⟩, ⟨areaIndex (3,4,6), true, (311481/1000000)⟩, ⟨areaIndex (2,5,8), true, (361261/1000000)⟩, ⟨areaIndex (2,4,8), true, (288379/1000000)⟩, ⟨areaIndex (0,4,8), true, (459/1250)⟩, ⟨areaIndex (0,3,8), true, (32493/100000)⟩, ⟨areaIndex (0,3,7), true, (297487/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [31, 26, 11, 85, 108, 0], ⟨areaIndex (0,4,7), true, (36247/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [31, 72, 76, 27, 21, 98, 96], ⟨areaIndex (2,3,7), true, (4427/31250)⟩⟩, ⟨.polynomial 23, [1, 101, 77], ⟨areaIndex (0,4,8), true, (73447/200000)⟩⟩, ⟨.polynomial 0, [1, 95, 88], ⟨areaIndex (2,3,4), true, (20479/62500)⟩⟩, ⟨.polynomial 26, [112, 104, 109, 1, 70], ⟨areaIndex (0,4,6), true, (94109/500000)⟩⟩, ⟨.polynomial 2, [1, 88, 6, 92, 64], ⟨areaIndex (2,3,5), true, (40981/125000)⟩⟩, ⟨.polynomial 27, [114, 32, 1, 91, 37], ⟨areaIndex (0,4,7), true, (45309/250000)⟩⟩, ⟨.polynomial 7, [101, 14, 85, 120, 99, 114, 75], ⟨areaIndex (2,5,7), true, (21069/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,5,7), true, (21069/125000)⟩, ⟨areaIndex (0,4,7), true, (45309/250000)⟩, ⟨areaIndex (2,3,5), true, (40981/125000)⟩, ⟨areaIndex (0,4,6), true, (94109/500000)⟩, ⟨areaIndex (2,3,4), true, (20479/62500)⟩, ⟨areaIndex (0,4,8), true, (73447/200000)⟩, ⟨areaIndex (2,3,7), true, (4427/31250)⟩, ⟨areaIndex (0,4,7), true, (36247/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [22, 14, 26, 121, 12, 113, 76], ⟨areaIndex (2,6,8), true, (112589/1000000)⟩⟩, ⟨.polynomial 28, [11, 108, 35, 15, 94, 109, 74], ⟨areaIndex (3,6,7), true, (28469/250000)⟩⟩, ⟨.polynomial 12, [115, 13, 110, 4, 16, 100, 80], ⟨areaIndex (3,6,8), true, (70767/500000)⟩⟩, ⟨.polynomial 13, [121, 95, 110, 7, 19, 96, 79], ⟨areaIndex (2,7,8), true, (12969/125000)⟩⟩, ⟨.polynomial 14, [123, 112, 3], ⟨areaIndex (0,2,8), true, (298589/1000000)⟩⟩, ⟨.polynomial 15, [118, 114, 3], ⟨areaIndex (0,3,7), true, (74969/250000)⟩⟩, ⟨.polynomial 16, [119, 114, 3], ⟨areaIndex (0,3,8), true, (163767/500000)⟩⟩, ⟨.polynomial 17, [8, 114, 90], ⟨areaIndex (0,4,8), true, (91809/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,8), true, (91809/250000)⟩, ⟨areaIndex (0,3,8), true, (163767/500000)⟩, ⟨areaIndex (0,3,7), true, (74969/250000)⟩, ⟨areaIndex (0,2,8), true, (298589/1000000)⟩, ⟨areaIndex (2,7,8), true, (12969/125000)⟩, ⟨areaIndex (3,6,8), true, (70767/500000)⟩, ⟨areaIndex (3,6,7), true, (28469/250000)⟩, ⟨areaIndex (2,6,8), true, (112589/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [108, 4, 91], ⟨areaIndex (2,4,8), true, (36219/125000)⟩⟩, ⟨.polynomial 20, [9, 5, 89], ⟨areaIndex (2,5,8), true, (45663/125000)⟩⟩, ⟨.polynomial 29, [103, 8, 44], ⟨areaIndex (3,4,6), true, (31387/100000)⟩⟩, ⟨.polynomial 21, [15], ⟨areaIndex (2,3,1), true, (20479/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [50, 91, 95, 46, 16, 117, 115], ⟨areaIndex (2,3,7), true, (142359/1000000)⟩⟩, ⟨.polynomial 0, [0, 113, 106], ⟨areaIndex (2,3,4), true, (328359/1000000)⟩⟩, ⟨.polynomial 2, [0, 105, 2, 109, 81], ⟨areaIndex (2,3,5), true, (164493/500000)⟩⟩, ⟨.polynomial 7, [117, 9, 101, 136, 115, 130, 91], ⟨areaIndex (2,5,7), true, (169159/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,7), true, (169159/1000000)⟩, ⟨areaIndex (2,3,5), true, (164493/500000)⟩, ⟨areaIndex (2,3,4), true, (328359/1000000)⟩, ⟨areaIndex (2,3,7), true, (142359/1000000)⟩, ⟨areaIndex (2,3,1), true, (20479/62500)⟩, ⟨areaIndex (3,4,6), true, (31387/100000)⟩, ⟨areaIndex (2,5,8), true, (45663/125000)⟩, ⟨areaIndex (2,4,8), true, (36219/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [38, 9, 42, 137, 7, 129, 92], ⟨areaIndex (2,6,8), true, (56557/500000)⟩⟩, ⟨.polynomial 28, [6, 124, 51, 10, 110, 125, 90], ⟨areaIndex (3,6,7), true, (14333/125000)⟩⟩, ⟨.polynomial 12, [131, 8, 126, 3, 11, 116, 96], ⟨areaIndex (3,6,8), true, (7131/50000)⟩⟩, ⟨.polynomial 13, [137, 111, 126, 5, 14, 112, 95], ⟨areaIndex (2,7,8), true, (20799/200000)⟩⟩, ⟨.polynomial 14, [139, 128, 3], ⟨areaIndex (0,2,8), true, (149557/500000)⟩⟩, ⟨.polynomial 15, [134, 130, 3], ⟨areaIndex (0,3,7), true, (37583/125000)⟩⟩, ⟨.polynomial 16, [135, 130, 3], ⟨areaIndex (0,3,8), true, (16431/50000)⟩⟩, ⟨.polynomial 19, [123, 3, 106], ⟨areaIndex (2,4,8), true, (57999/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,8), true, (57999/200000)⟩, ⟨areaIndex (0,3,8), true, (16431/50000)⟩, ⟨areaIndex (0,3,7), true, (37583/125000)⟩, ⟨areaIndex (0,2,8), true, (149557/500000)⟩, ⟨areaIndex (2,7,8), true, (20799/200000)⟩, ⟨areaIndex (3,6,8), true, (7131/50000)⟩, ⟨areaIndex (3,6,7), true, (14333/125000)⟩, ⟨areaIndex (2,6,8), true, (56557/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [8, 4, 104], ⟨areaIndex (2,5,8), true, (183077/500000)⟩⟩, ⟨.polynomial 29, [118, 7, 59], ⟨areaIndex (3,4,6), true, (157329/500000)⟩⟩, ⟨.polynomial 21, [12], ⟨areaIndex (2,3,1), true, (328359/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [65, 106, 110, 61, 13, 132, 130], ⟨areaIndex (2,3,7), true, (71253/500000)⟩⟩, ⟨.polynomial 0, [0, 128, 121], ⟨areaIndex (2,3,4), true, (164253/500000)⟩⟩, ⟨.polynomial 2, [0, 120, 2, 124, 96], ⟨areaIndex (2,3,5), true, (164613/500000)⟩⟩, ⟨.polynomial 7, [132, 8, 116, 151, 130, 145, 106], ⟨areaIndex (2,5,7), true, (169359/1000000)⟩⟩, ⟨.polynomial 9, [53, 8, 57, 152, 7, 144, 107], ⟨areaIndex (2,6,8), true, (22659/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,6,8), true, (22659/200000)⟩, ⟨areaIndex (2,5,7), true, (169359/1000000)⟩, ⟨areaIndex (2,3,5), true, (164613/500000)⟩, ⟨areaIndex (2,3,4), true, (164253/500000)⟩, ⟨areaIndex (2,3,7), true, (71253/500000)⟩, ⟨areaIndex (2,3,1), true, (328359/1000000)⟩, ⟨areaIndex (3,4,6), true, (157329/500000)⟩, ⟨areaIndex (2,5,8), true, (183077/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [6, 139, 66, 9, 125, 140, 105], ⟨areaIndex (3,6,7), true, (57481/500000)⟩⟩, ⟨.polynomial 12, [146, 8, 141, 3, 10, 131, 111], ⟨areaIndex (3,6,8), true, (35731/250000)⟩⟩, ⟨.polynomial 13, [152, 126, 141, 5, 13, 127, 110], ⟨areaIndex (2,7,8), true, (13009/125000)⟩⟩, ⟨.polynomial 14, [154, 143, 3], ⟨areaIndex (0,2,8), true, (59859/200000)⟩⟩, ⟨.polynomial 15, [149, 145, 3], ⟨areaIndex (0,3,7), true, (150481/500000)⟩⟩, ⟨.polynomial 16, [150, 145, 3], ⟨areaIndex (0,3,8), true, (82231/250000)⟩⟩, ⟨.polynomial 19, [138, 3, 121], ⟨areaIndex (2,4,8), true, (36259/125000)⟩⟩, ⟨.polynomial 20, [8, 4, 119], ⟨areaIndex (2,5,8), true, (366431/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,8), true, (366431/1000000)⟩, ⟨areaIndex (2,4,8), true, (36259/125000)⟩, ⟨areaIndex (0,3,8), true, (82231/250000)⟩, ⟨areaIndex (0,3,7), true, (150481/500000)⟩, ⟨areaIndex (0,2,8), true, (59859/200000)⟩, ⟨areaIndex (2,7,8), true, (13009/125000)⟩, ⟨areaIndex (3,6,8), true, (35731/250000)⟩, ⟨areaIndex (3,6,7), true, (57481/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [133, 7, 74], ⟨areaIndex (3,4,6), true, (78739/250000)⟩⟩, ⟨.polynomial 21, [12], ⟨areaIndex (2,3,1), true, (164253/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [80, 121, 125, 76, 13, 147, 145], ⟨areaIndex (2,3,7), true, (17817/125000)⟩⟩, ⟨.polynomial 0, [0, 143, 136], ⟨areaIndex (2,3,4), true, (41067/125000)⟩⟩, ⟨.polynomial 2, [0, 135, 2, 139, 111], ⟨areaIndex (2,3,5), true, (82319/250000)⟩⟩, ⟨.polynomial 7, [147, 8, 131, 166, 145, 160, 121], ⟨areaIndex (2,5,7), true, (33887/200000)⟩⟩, ⟨.polynomial 9, [68, 8, 72, 167, 7, 159, 122], ⟨areaIndex (2,6,8), true, (113347/1000000)⟩⟩, ⟨.polynomial 28, [6, 154, 81, 9, 140, 155, 120], ⟨areaIndex (3,6,7), true, (7191/62500)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,6,7), true, (7191/62500)⟩, ⟨areaIndex (2,6,8), true, (113347/1000000)⟩, ⟨areaIndex (2,5,7), true, (33887/200000)⟩, ⟨areaIndex (2,3,5), true, (82319/250000)⟩, ⟨areaIndex (2,3,4), true, (41067/125000)⟩, ⟨areaIndex (2,3,7), true, (17817/125000)⟩, ⟨areaIndex (2,3,1), true, (164253/500000)⟩, ⟨areaIndex (3,4,6), true, (78739/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [161, 8, 156, 3, 10, 146, 126], ⟨areaIndex (3,6,8), true, (35753/250000)⟩⟩, ⟨.polynomial 13, [167, 141, 156, 5, 13, 142, 125], ⟨areaIndex (2,7,8), true, (104097/1000000)⟩⟩, ⟨.polynomial 14, [169, 158, 3], ⟨areaIndex (0,2,8), true, (299347/1000000)⟩⟩, ⟨.polynomial 15, [164, 160, 3], ⟨areaIndex (0,3,7), true, (4704/15625)⟩⟩, ⟨.polynomial 16, [165, 160, 3], ⟨areaIndex (0,3,8), true, (82253/250000)⟩⟩, ⟨.polynomial 19, [153, 3, 136], ⟨areaIndex (2,4,8), true, (290097/1000000)⟩⟩, ⟨.polynomial 20, [8, 4, 134], ⟨areaIndex (2,5,8), true, (91633/250000)⟩⟩, ⟨.polynomial 29, [148, 7, 89], ⟨areaIndex (3,4,6), true, (6301/20000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,6), true, (6301/20000)⟩, ⟨areaIndex (2,5,8), true, (91633/250000)⟩, ⟨areaIndex (2,4,8), true, (290097/1000000)⟩, ⟨areaIndex (0,3,8), true, (82253/250000)⟩, ⟨areaIndex (0,3,7), true, (4704/15625)⟩, ⟨areaIndex (0,2,8), true, (299347/1000000)⟩, ⟨areaIndex (2,7,8), true, (104097/1000000)⟩, ⟨areaIndex (3,6,8), true, (35753/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 21, [12], ⟨areaIndex (2,3,1), true, (41067/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [95, 136, 140, 91, 13, 162, 160], ⟨areaIndex (2,3,7), true, (142543/1000000)⟩⟩, ⟨.polynomial 0, [0, 158, 151], ⟨areaIndex (2,3,4), true, (328543/1000000)⟩⟩, ⟨.polynomial 2, [0, 150, 2, 154, 126], ⟨areaIndex (2,3,5), true, (329287/1000000)⟩⟩, ⟨.polynomial 7, [162, 8, 146, 181, 160, 175, 136], ⟨areaIndex (2,5,7), true, (169459/1000000)⟩⟩, ⟨.polynomial 9, [83, 8, 87, 182, 7, 174, 137], ⟨areaIndex (2,6,8), true, (56681/500000)⟩⟩, ⟨.polynomial 28, [6, 169, 96, 9, 155, 170, 135], ⟨areaIndex (3,6,7), true, (23017/200000)⟩⟩, ⟨.polynomial 12, [176, 8, 171, 3, 10, 161, 141], ⟨areaIndex (3,6,8), true, (447/3125)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,6,8), true, (447/3125)⟩, ⟨areaIndex (3,6,7), true, (23017/200000)⟩, ⟨areaIndex (2,6,8), true, (56681/500000)⟩, ⟨areaIndex (2,5,7), true, (169459/1000000)⟩, ⟨areaIndex (2,3,5), true, (329287/1000000)⟩, ⟨areaIndex (2,3,4), true, (328543/1000000)⟩, ⟨areaIndex (2,3,7), true, (142543/1000000)⟩, ⟨areaIndex (2,3,1), true, (41067/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [182, 156, 171, 5, 13, 157, 140], ⟨areaIndex (2,7,8), true, (104103/1000000)⟩⟩, ⟨.polynomial 14, [184, 173, 3], ⟨areaIndex (0,2,8), true, (149681/500000)⟩⟩, ⟨.polynomial 15, [179, 175, 3], ⟨areaIndex (0,3,7), true, (60217/200000)⟩⟩, ⟨.polynomial 16, [180, 175, 3], ⟨areaIndex (0,3,8), true, (4113/12500)⟩⟩, ⟨.polynomial 19, [168, 3, 151], ⟨areaIndex (2,4,8), true, (290103/1000000)⟩⟩, ⟨.polynomial 20, [8, 4, 149], ⟨areaIndex (2,5,8), true, (183281/500000)⟩⟩, ⟨.polynomial 29, [163, 7, 104], ⟨areaIndex (3,4,6), true, (315079/1000000)⟩⟩, ⟨.polynomial 21, [12], ⟨areaIndex (2,3,1), true, (328543/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,3,1), true, (328543/1000000)⟩, ⟨areaIndex (3,4,6), true, (315079/1000000)⟩, ⟨areaIndex (2,5,8), true, (183281/500000)⟩, ⟨areaIndex (2,4,8), true, (290103/1000000)⟩, ⟨areaIndex (0,3,8), true, (4113/12500)⟩, ⟨areaIndex (0,3,7), true, (60217/200000)⟩, ⟨areaIndex (0,2,8), true, (149681/500000)⟩, ⟨areaIndex (2,7,8), true, (104103/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [110, 151, 155, 106, 13, 177, 175], ⟨areaIndex (2,3,7), true, (8909/62500)⟩⟩, ⟨.polynomial 0, [0, 173, 166], ⟨areaIndex (2,3,4), true, (10267/31250)⟩⟩, ⟨.polynomial 30, [189, 166, 6, 169, 150], ⟨areaIndex (3,5,8), true, (70633/500000)⟩⟩, ⟨.polynomial 2, [1, 166, 3, 170, 142], ⟨areaIndex (2,3,5), true, (329289/1000000)⟩⟩, ⟨.polynomial 7, [178, 9, 162, 197, 176, 191, 152], ⟨areaIndex (2,5,7), true, (169467/1000000)⟩⟩, ⟨.polynomial 9, [99, 9, 103, 198, 8, 190, 153], ⟨areaIndex (2,6,8), true, (113367/1000000)⟩⟩, ⟨.polynomial 28, [7, 185, 112, 10, 171, 186, 151], ⟨areaIndex (3,6,7), true, (57547/500000)⟩⟩, ⟨.polynomial 12, [192, 9, 187, 3, 11, 177, 157], ⟨areaIndex (3,6,8), true, (17881/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,6,8), true, (17881/125000)⟩, ⟨areaIndex (3,6,7), true, (57547/500000)⟩, ⟨areaIndex (2,6,8), true, (113367/1000000)⟩, ⟨areaIndex (2,5,7), true, (169467/1000000)⟩, ⟨areaIndex (2,3,5), true, (329289/1000000)⟩, ⟨areaIndex (3,5,8), true, (70633/500000)⟩, ⟨areaIndex (2,3,4), true, (10267/31250)⟩, ⟨areaIndex (2,3,7), true, (8909/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [198, 172, 187, 6, 14, 173, 156], ⟨areaIndex (2,7,8), true, (20821/200000)⟩⟩, ⟨.polynomial 14, [200, 189, 3], ⟨areaIndex (0,2,8), true, (299367/1000000)⟩⟩, ⟨.polynomial 15, [195, 191, 3], ⟨areaIndex (0,3,7), true, (150547/500000)⟩⟩, ⟨.polynomial 16, [196, 191, 3], ⟨areaIndex (0,3,8), true, (41131/125000)⟩⟩, ⟨.polynomial 20, [7, 3, 164], ⟨areaIndex (2,5,8), true, (91643/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [159, 5, 193, 198, 160, 10], ⟨areaIndex (3,5,6), false, (52643/100000)⟩⟩, ⟨.polynomial 7, [188, 3, 172, 207, 186, 201, 162], ⟨areaIndex (2,5,7), true, (169469/1000000)⟩⟩, ⟨.polynomial 12, [200, 2, 195, 11, 3, 185, 165], ⟨areaIndex (3,6,8), true, (143051/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,6,8), true, (143051/1000000)⟩, ⟨areaIndex (2,5,7), true, (169469/1000000)⟩, ⟨areaIndex (3,5,6), false, (52643/100000)⟩, ⟨areaIndex (2,5,8), true, (91643/250000)⟩, ⟨areaIndex (0,3,8), true, (41131/125000)⟩, ⟨areaIndex (0,3,7), true, (150547/500000)⟩, ⟨areaIndex (0,2,8), true, (299367/1000000)⟩, ⟨areaIndex (2,7,8), true, (20821/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [206, 180, 195, 14, 6, 181, 164], ⟨areaIndex (2,7,8), true, (52053/500000)⟩⟩, ⟨.polynomial 16, [202, 197, 1], ⟨areaIndex (0,3,8), true, (329051/1000000)⟩⟩, ⟨.polynomial 19, [190, 1, 173], ⟨areaIndex (2,4,8), true, (145053/500000)⟩⟩, ⟨.polynomial 20, [4, 2, 171], ⟨areaIndex (2,5,8), true, (14663/40000)⟩⟩, ⟨.polynomial 9, [114, 2, 118, 213, 1, 205, 168], ⟨areaIndex (2,6,8), true, (113369/1000000)⟩⟩, ⟨.polynomial 12, [206, 1, 201, 17, 3, 191, 171], ⟨areaIndex (3,6,8), true, (35763/250000)⟩⟩, ⟨.polynomial 14, [213, 202, 1], ⟨areaIndex (0,2,8), true, (299369/1000000)⟩⟩, ⟨.polynomial 16, [208, 203, 1], ⟨areaIndex (0,3,8), true, (82263/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,8), true, (82263/250000)⟩, ⟨areaIndex (0,2,8), true, (299369/1000000)⟩, ⟨areaIndex (3,6,8), true, (35763/250000)⟩, ⟨areaIndex (2,6,8), true, (113369/1000000)⟩, ⟨areaIndex (2,5,8), true, (14663/40000)⟩, ⟨areaIndex (2,4,8), true, (145053/500000)⟩, ⟨areaIndex (0,3,8), true, (329051/1000000)⟩, ⟨areaIndex (2,7,8), true, (52053/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-299369/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-82263/250000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-91809/250000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-146497/500000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((52643/100000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,3,8,7) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation28
def terms : SignedPoly := earSupportTerms (1,0,2,7,4) true (323761/250000)
end CoordinateRelation28
def factor28 : Polynomial := [((-783627/1000000),[5]), ((783627/1000000),[0]), ((323761/250000),[5, 8]), ((-323761/250000),[0, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,8), true, (299369/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((299369/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨areaIndex (0,3,8), true, (82263/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((82263/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (91809/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((91809/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (146497/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((146497/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), false, (52643/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((52643/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,3,8,7) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 7 4 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,0,2), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,7), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,7,4), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (4,1,7), false, (511417/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((511417/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((82613/500000),(2161/4000)), ((132039/1000000),(423403/1000000)), ((90199/125000),(844939/1000000)), ((90199/125000),(844939/1000000)), ((90199/125000),(844939/1000000)), ((90199/125000),(869563/1000000)), ((194031/1000000),(127871/250000)), ((175273/1000000),(435437/1000000)), ((311489/500000),(33727/40000)), ((75879/200000),(586063/1000000)), ((455879/500000),1), ((15393/62500),(95763/200000)), ((132039/1000000),(510897/1000000)), ((873981/1000000),1)]

def box0 : Box := [((4123/31250),(546171/1000000)), ((62779/500000),(437381/1000000)), ((71633/100000),(854639/1000000)), ((718721/1000000),(854639/1000000)), ((71633/100000),(854639/1000000)), ((71633/100000),(54539/62500)), ((41709/250000),(536239/1000000)), ((153847/1000000),(112517/250000)), ((113589/200000),(426263/500000)), ((337943/1000000),(607911/1000000)), ((178917/200000),1), ((24209/100000),(487403/1000000)), ((62779/500000),(263397/500000)), ((43151/50000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127423/1000000)⟩, ⟨1,0,true,(4123/31250)⟩, ⟨2,1,true,(62779/500000)⟩, ⟨3,11,true,(24209/100000)⟩, ⟨4,3,true,(718721/1000000)⟩, ⟨5,0,false,(546171/1000000)⟩, ⟨6,11,false,(487403/1000000)⟩, ⟨7,12,true,(62779/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((4123/31250),(546171/1000000)), ((62779/500000),(437381/1000000)), ((71633/100000),(53011/62500)), ((718721/1000000),(854639/1000000)), ((71633/100000),(854639/1000000)), ((71633/100000),(872443/1000000)), ((41709/250000),(521681/1000000)), ((80217/500000),(112517/250000)), ((113589/200000),(105919/125000)), ((337943/1000000),(607911/1000000)), ((905501/1000000),1), ((24209/100000),(487403/1000000)), ((62779/500000),(263397/500000)), ((433411/500000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(53011/62500)⟩, ⟨8,10,true,(905501/1000000)⟩, ⟨9,5,false,(872443/1000000)⟩, ⟨9,13,true,(433411/500000)⟩, ⟨10,6,false,(521681/1000000)⟩, ⟨11,8,false,(53011/62500)⟩, ⟨12,8,false,(105919/125000)⟩, ⟨13,7,true,(80217/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4123/31250),(546171/1000000)), ((62779/500000),(437381/1000000)), ((71633/100000),(53011/62500)), ((718721/1000000),(854639/1000000)), ((71633/100000),(53011/62500)), ((718721/1000000),(872443/1000000)), ((1899/10000),(521681/1000000)), ((80217/500000),(443367/1000000)), ((580149/1000000),(105919/125000)), ((337943/1000000),(119819/200000)), ((905501/1000000),1), ((24209/100000),(487403/1000000)), ((62779/500000),(64693/125000)), ((433411/500000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(443367/1000000)⟩, ⟨15,6,true,(168347/1000000)⟩, ⟨16,6,true,(1899/10000)⟩, ⟨17,8,true,(580149/1000000)⟩, ⟨17,9,false,(119819/200000)⟩, ⟨18,5,true,(718721/1000000)⟩, ⟨19,4,false,(53011/62500)⟩, ⟨20,12,false,(64693/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((4123/31250),(546171/1000000)), ((125783/1000000),(85459/200000)), ((718721/1000000),(53011/62500)), ((718721/1000000),(53011/62500)), ((718721/1000000),(53011/62500)), ((718721/1000000),(435651/500000)), ((1899/10000),(521681/1000000)), ((80217/500000),(443367/1000000)), ((580149/1000000),(105919/125000)), ((14149/40000),(119819/200000)), ((905501/1000000),1), ((24209/100000),(487403/1000000)), ((125783/1000000),(64693/125000)), ((433411/500000),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(435651/500000)⟩, ⟨22,12,true,(125783/1000000)⟩, ⟨23,1,true,(125783/1000000)⟩, ⟨24,3,false,(53011/62500)⟩, ⟨24,4,true,(718721/1000000)⟩, ⟨25,9,true,(14149/40000)⟩, ⟨26,1,false,(85459/200000)⟩, ⟨27,2,true,(718721/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((39769/250000),(542361/1000000)), ((8161/62500),(85459/200000)), ((718721/1000000),(53011/62500)), ((720461/1000000),(53011/62500)), ((718721/1000000),(53011/62500)), ((718721/1000000),(435651/500000)), ((1899/10000),(521681/1000000)), ((80217/500000),(443367/1000000)), ((75637/125000),(105919/125000)), ((14149/40000),(119819/200000)), ((905501/1000000),1), ((3051/12500),(24047/50000)), ((8161/62500),(64693/125000)), ((433411/500000),1)]
def cutGroup4 : List Cut := [⟨28,8,true,(75637/125000)⟩, ⟨1,0,true,(39769/250000)⟩, ⟨2,1,true,(8161/62500)⟩, ⟨3,11,true,(3051/12500)⟩, ⟨4,3,true,(720461/1000000)⟩, ⟨5,0,false,(542361/1000000)⟩, ⟨6,11,false,(24047/50000)⟩, ⟨7,12,true,(8161/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((39769/250000),(542361/1000000)), ((8161/62500),(85459/200000)), ((718721/1000000),(846051/1000000)), ((720461/1000000),(53011/62500)), ((718721/1000000),(53011/62500)), ((718721/1000000),(435201/500000)), ((1899/10000),(128747/250000)), ((172169/1000000),(443367/1000000)), ((75637/125000),(105643/125000)), ((14149/40000),(119819/200000)), ((909311/1000000),1), ((3051/12500),(24047/50000)), ((8161/62500),(64693/125000)), ((87167/100000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(846051/1000000)⟩, ⟨8,10,true,(909311/1000000)⟩, ⟨9,5,false,(435201/500000)⟩, ⟨9,13,true,(87167/100000)⟩, ⟨10,6,false,(128747/250000)⟩, ⟨11,8,false,(846051/1000000)⟩, ⟨12,8,false,(105643/125000)⟩, ⟨13,7,true,(172169/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((39769/250000),(542361/1000000)), ((8161/62500),(85459/200000)), ((718721/1000000),(846051/1000000)), ((720461/1000000),(53011/62500)), ((718721/1000000),(846051/1000000)), ((720461/1000000),(870017/1000000)), ((192291/1000000),(128747/250000)), ((172169/1000000),(218849/500000)), ((75637/125000),(105643/125000)), ((14149/40000),(295069/500000)), ((909311/1000000),1), ((3051/12500),(24047/50000)), ((32703/250000),(513361/1000000)), ((87167/100000),1)]
def cutGroup6 : List Cut := [⟨14,7,false,(218849/500000)⟩, ⟨16,6,true,(192291/1000000)⟩, ⟨17,9,false,(295069/500000)⟩, ⟨18,5,true,(720461/1000000)⟩, ⟨19,4,false,(846051/1000000)⟩, ⟨20,12,false,(513361/1000000)⟩, ⟨21,5,false,(870017/1000000)⟩, ⟨22,12,true,(32703/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((82613/500000),(542361/1000000)), ((65977/500000),(212443/500000)), ((720461/1000000),(846051/1000000)), ((720461/1000000),(846051/1000000)), ((720461/1000000),(846051/1000000)), ((720461/1000000),(870017/1000000)), ((192291/1000000),(128747/250000)), ((172169/1000000),(218849/500000)), ((75637/125000),(105643/125000)), ((74289/200000),(295069/500000)), ((909311/1000000),1), ((3051/12500),(24047/50000)), ((32703/250000),(513361/1000000)), ((87167/100000),1)]
def cutGroup7 : List Cut := [⟨23,1,true,(32703/250000)⟩, ⟨24,3,false,(846051/1000000)⟩, ⟨24,4,true,(720461/1000000)⟩, ⟨25,9,true,(74289/200000)⟩, ⟨26,1,false,(212443/500000)⟩, ⟨27,2,true,(720461/1000000)⟩, ⟨1,0,true,(82613/500000)⟩, ⟨2,1,true,(65977/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((82613/500000),(2161/4000)), ((65977/500000),(212443/500000)), ((720461/1000000),(844939/1000000)), ((90199/125000),(846051/1000000)), ((720461/1000000),(846051/1000000)), ((720461/1000000),(434883/500000)), ((192291/1000000),(128747/250000)), ((172169/1000000),(218849/500000)), ((75637/125000),(105643/125000)), ((74289/200000),(295069/500000)), ((455879/500000),1), ((15393/62500),(95763/200000)), ((65977/500000),(513361/1000000)), ((87167/100000),1)]
def cutGroup8 : List Cut := [⟨3,11,true,(15393/62500)⟩, ⟨4,3,true,(90199/125000)⟩, ⟨5,0,false,(2161/4000)⟩, ⟨6,11,false,(95763/200000)⟩, ⟨7,12,true,(65977/500000)⟩, ⟨8,2,false,(844939/1000000)⟩, ⟨8,10,true,(455879/500000)⟩, ⟨9,5,false,(434883/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((82613/500000),(2161/4000)), ((65977/500000),(212443/500000)), ((720461/1000000),(844939/1000000)), ((90199/125000),(846051/1000000)), ((720461/1000000),(846051/1000000)), ((720461/1000000),(434883/500000)), ((194031/1000000),(127871/250000)), ((175273/1000000),(435437/1000000)), ((311489/500000),(33727/40000)), ((74289/200000),(295069/500000)), ((455879/500000),1), ((15393/62500),(95763/200000)), ((65977/500000),(513361/1000000)), ((873981/1000000),1)]
def cutGroup9 : List Cut := [⟨9,13,true,(873981/1000000)⟩, ⟨10,6,false,(127871/250000)⟩, ⟨11,8,false,(844939/1000000)⟩, ⟨12,8,false,(33727/40000)⟩, ⟨13,7,true,(175273/1000000)⟩, ⟨14,7,false,(435437/1000000)⟩, ⟨16,6,true,(194031/1000000)⟩, ⟨17,8,true,(311489/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((82613/500000),(2161/4000)), ((132039/1000000),(212443/500000)), ((720461/1000000),(844939/1000000)), ((90199/125000),(844939/1000000)), ((720461/1000000),(844939/1000000)), ((90199/125000),(869563/1000000)), ((194031/1000000),(127871/250000)), ((175273/1000000),(435437/1000000)), ((311489/500000),(33727/40000)), ((74289/200000),(586063/1000000)), ((455879/500000),1), ((15393/62500),(95763/200000)), ((132039/1000000),(510897/1000000)), ((873981/1000000),1)]
def cutGroup10 : List Cut := [⟨17,9,false,(586063/1000000)⟩, ⟨18,5,true,(90199/125000)⟩, ⟨19,4,false,(844939/1000000)⟩, ⟨20,12,false,(510897/1000000)⟩, ⟨21,5,false,(869563/1000000)⟩, ⟨22,12,true,(132039/1000000)⟩, ⟨23,1,true,(132039/1000000)⟩, ⟨24,3,false,(844939/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,4,true,(90199/125000)⟩, ⟨25,9,true,(75879/200000)⟩, ⟨26,1,false,(423403/1000000)⟩, ⟨27,2,true,(90199/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hACP hAPR hBEP hBFP hBHP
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
  exact coordinate_bounds p hbox hs hstate19

end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-40130240331/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((13267955627/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-164464243029/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((264773931/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-184501346657/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((1483489149/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-60929740917/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-123147761953/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-52527/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((73082789713/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-57231/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-214403733689/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-22546511353/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-26439409909/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((6460911277/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-8896859677/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-103766118751/1000000000000))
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
  have hf19 : SFact.Holds W (Bracket.fact (5,3,7) false) := by
    have hout : ¬ InTriangle (W 7) (W 5) (W 3) (W 4) := by
      intro hq
      have hc := p.one_triangle_cost (i := 5) (j := 2) (k := 4) (by decide) (by decide) (by decide) 1 hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 3 4 true
            [(1,[2, 3]), (-1,[2]), (-1,[3, 4]), (1,[])] ((34801/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (279/1000:ℝ) ≤ sarea (W 5) (W 3) (W 4) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,3,7) false
    exact h
  let tb20 := (Bracket.fact (5,3,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,1,7), false, (14838368429/31250000000)⟩, ⟨areaIndex (3,4,8), false, (20833653451/125000000000)⟩, ⟨areaIndex (3,4,1), false, (13309289353/15625000000)⟩, ⟨areaIndex (3,4,5), false, (34801/125000)⟩, ⟨areaIndex (2,1,7), false, (27830429041/40000000000)⟩, ⟨areaIndex (2,5,1), false, (24686097149/31250000000)⟩, ⟨areaIndex (2,4,8), false, (519605720611/1000000000000)⟩, ⟨areaIndex (2,3,1), false, (6199114627/10000000000)⟩, ⟨areaIndex (2,3,5), false, (7129/10000)⟩, ⟨areaIndex (2,3,4), false, (6023570131/10000000000)⟩, ⟨areaIndex (0,4,8), false, (598651/1000000)⟩, ⟨areaIndex (0,3,8), false, (12397974887/25000000000)⟩, ⟨areaIndex (0,3,5), false, (844939/1000000)⟩, ⟨areaIndex (0,3,4), false, (797693618971/1000000000000)⟩, ⟨areaIndex (0,2,5), false, (20348057/31250000)⟩, ⟨areaIndex (0,2,4), false, (669256236667/1000000000000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (200443804531/500000000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (69623784549/500000000000)⟩, ⟨areaIndex (4,5,1), true, (2315710647/15625000000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (90199/125000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (90199/125000)⟩, ⟨areaIndex (3,4,5), true, (155061/1000000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (90199/125000)⟩, ⟨areaIndex (2,4,5), true, (6888274803/31250000000)⟩, ⟨areaIndex (2,3,7), true, (22626283131/200000000000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (23175587251/50000000000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (202306381029/1000000000000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (90199/125000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,7) true (14838368429/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((14838368429/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (20833653451/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((20833653451/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (13309289353/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((13309289353/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (34801/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((34801/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (27830429041/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((27830429041/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (24686097149/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((24686097149/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (519605720611/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((519605720611/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (6199114627/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((6199114627/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (7129/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((7129/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (6023570131/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((6023570131/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (598651/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((598651/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (12397974887/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((12397974887/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (844939/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((844939/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (797693618971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((797693618971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (20348057/31250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((20348057/31250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (669256236667/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((669256236667/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (200443804531/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-200443804531/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (69623784549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-69623784549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (2315710647/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-2315710647/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (90199/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-90199/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (90199/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-90199/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (155061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-155061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (90199/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-90199/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (6888274803/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-6888274803/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,7) true (22626283131/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-22626283131/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (23175587251/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-23175587251/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (202306381029/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-202306381029/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (90199/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-90199/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 8 2 3 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 4 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 3 5 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 4 6 3 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,4,8)
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,5,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 51, 44], ⟨areaIndex (3,6,8), false, (309919/1000000)⟩⟩, ⟨.polynomial 1, [41, 38, 31], ⟨areaIndex (2,3,4), true, (299131/1000000)⟩⟩, ⟨.polynomial 2, [56, 46, 53, 49, 13], ⟨areaIndex (0,4,6), true, (182467/1000000)⟩⟩, ⟨.polynomial 3, [56, 47, 54, 49, 14], ⟨areaIndex (0,5,6), true, (222243/1000000)⟩⟩, ⟨.polynomial 4, [62, 41, 60, 42, 8], ⟨areaIndex (0,2,4), true, (301789/1000000)⟩⟩, ⟨.polynomial 5, [59, 32, 55, 37, 17], ⟨areaIndex (3,4,7), true, (127587/1000000)⟩⟩, ⟨.polynomial 6, [59, 35, 55, 38, 19], ⟨areaIndex (3,5,8), true, (138361/1000000)⟩⟩, ⟨.polynomial 7, [5, 35, 49, 39, 9], ⟨areaIndex (2,3,5), true, (76049/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,5), true, (76049/250000)⟩, ⟨areaIndex (3,5,8), true, (138361/1000000)⟩, ⟨areaIndex (3,4,7), true, (127587/1000000)⟩, ⟨areaIndex (0,2,4), true, (301789/1000000)⟩, ⟨areaIndex (0,5,6), true, (222243/1000000)⟩, ⟨areaIndex (0,4,6), true, (182467/1000000)⟩, ⟨areaIndex (2,3,4), true, (299131/1000000)⟩, ⟨areaIndex (3,6,8), false, (309919/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 2, 45, 39, 8], ⟨areaIndex (2,3,4), true, (41903/125000)⟩⟩, ⟨.polynomial 9, [40, 30, 38, 33, 12], ⟨areaIndex (4,1,8), true, (72637/250000)⟩⟩, ⟨.polynomial 10, [49, 61, 33, 69, 45, 64, 22], ⟨areaIndex (2,4,6), true, (57987/500000)⟩⟩, ⟨.polynomial 11, [50, 61, 33, 70, 48, 64, 24], ⟨areaIndex (2,5,7), true, (34413/200000)⟩⟩, ⟨.polynomial 12, [3, 55, 6, 67, 49, 61, 22], ⟨areaIndex (2,3,7), true, (484/3125)⟩⟩, ⟨.polynomial 13, [66, 50, 40, 8, 63, 52, 22], ⟨areaIndex (0,5,7), true, (260099/1000000)⟩⟩, ⟨.polynomial 14, [65, 50, 58, 5, 63, 3, 29], ⟨areaIndex (3,6,8), true, (1337/10000)⟩⟩, ⟨.polynomial 15, [42, 51, 40, 54, 8, 52, 24], ⟨areaIndex (5,7,8), true, (98469/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,7,8), true, (98469/1000000)⟩, ⟨areaIndex (3,6,8), true, (1337/10000)⟩, ⟨areaIndex (0,5,7), true, (260099/1000000)⟩, ⟨areaIndex (2,3,7), true, (484/3125)⟩, ⟨areaIndex (2,5,7), true, (34413/200000)⟩, ⟨areaIndex (2,4,6), true, (57987/500000)⟩, ⟨areaIndex (4,1,8), true, (72637/250000)⟩, ⟨areaIndex (2,3,4), true, (41903/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 4, 61, 8, 66, 51, 30], ⟨areaIndex (3,6,7), true, (107871/1000000)⟩⟩, ⟨.polynomial 17, [49, 73, 65, 4, 70, 54, 30], ⟨areaIndex (2,5,7), true, (177641/1000000)⟩⟩, ⟨.polynomial 18, [74, 47, 61, 9, 73, 12, 31], ⟨areaIndex (2,7,8), true, (58117/500000)⟩⟩, ⟨.polynomial 19, [14, 46, 56, 72, 75, 51, 27], ⟨areaIndex (0,4,7), true, (194187/1000000)⟩⟩, ⟨.polynomial 20, [52, 65, 68, 3, 73, 40, 33], ⟨areaIndex (5,6,7), true, (129563/1000000)⟩⟩, ⟨.polynomial 21, [34, 73, 52], ⟨areaIndex (0,4,1), true, (101449/500000)⟩⟩, ⟨.polynomial 22, [34, 74, 50], ⟨areaIndex (0,5,1), true, (155653/1000000)⟩⟩, ⟨.polynomial 23, [74, 68, 6], ⟨areaIndex (0,3,7), true, (293871/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,7), true, (293871/1000000)⟩, ⟨areaIndex (0,5,1), true, (155653/1000000)⟩, ⟨areaIndex (0,4,1), true, (101449/500000)⟩, ⟨areaIndex (5,6,7), true, (129563/1000000)⟩, ⟨areaIndex (0,4,7), true, (194187/1000000)⟩, ⟨areaIndex (2,7,8), true, (58117/500000)⟩, ⟨areaIndex (2,5,7), true, (177641/1000000)⟩, ⟨areaIndex (3,6,7), true, (107871/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 68, 9], ⟨areaIndex (0,3,8), true, (3197/10000)⟩⟩, ⟨.polynomial 25, [5, 68, 43], ⟨areaIndex (0,4,8), true, (380187/1000000)⟩⟩, ⟨.polynomial 26, [13, 8, 53], ⟨areaIndex (2,3,5), true, (425521/1000000)⟩⟩, ⟨.polynomial 27, [21, 10, 47], ⟨areaIndex (3,4,6), true, (164229/500000)⟩⟩, ⟨.polynomial 28, [55, 11, 7], ⟨areaIndex (3,5,6), true, (165217/500000)⟩⟩, ⟨.polynomial 29, [8, 13, 45], ⟨areaIndex (5,6,8), true, (40129/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,8, false⟩, [43, 2, 27, 81, 5, 59], ⟨areaIndex (3,6,8), true, (71241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [43, 2, 27, 82, 44, 79], ⟨areaIndex (0,4,6), false, (375669/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,6), false, (375669/1000000)⟩, ⟨areaIndex (3,6,8), true, (71241/500000)⟩, ⟨areaIndex (5,6,8), true, (40129/125000)⟩, ⟨areaIndex (3,5,6), true, (165217/500000)⟩, ⟨areaIndex (3,4,6), true, (164229/500000)⟩, ⟨areaIndex (2,3,5), true, (425521/1000000)⟩, ⟨areaIndex (0,4,8), true, (380187/1000000)⟩, ⟨areaIndex (0,3,8), true, (3197/10000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,4, false⟩, [44, 59, 18, 8, 45, 80], ⟨areaIndex (0,4,7), false, (362093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [45, 60, 19, 9, 92, 6], ⟨areaIndex (2,3,7), true, (158233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [46, 61, 20, 10, 88, 66], ⟨areaIndex (3,4,7), true, (130317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [47, 62, 21, 11, 9, 64, 56], ⟨areaIndex (4,7,8), true, (124609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [47, 5, 80, 87, 90, 10], ⟨areaIndex (0,4,6), true, (100721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [48, 6, 81, 88, 50, 66], ⟨areaIndex (3,4,6), false, (48107/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [49, 7, 82, 89, 50, 31], ⟨areaIndex (3,5,6), false, (502089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 8, 83, 90, 17, 70, 29], ⟨areaIndex (4,1,6), true, (158303/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,6), true, (158303/500000)⟩, ⟨areaIndex (3,5,6), false, (502089/1000000)⟩, ⟨areaIndex (3,4,6), false, (48107/100000)⟩, ⟨areaIndex (0,4,6), true, (100721/500000)⟩, ⟨areaIndex (4,7,8), true, (124609/1000000)⟩, ⟨areaIndex (3,4,7), true, (130317/1000000)⟩, ⟨areaIndex (2,3,7), true, (158233/1000000)⟩, ⟨areaIndex (0,4,7), false, (362093/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,8, false⟩, [51, 9, 84, 91, 50, 41], ⟨areaIndex (4,6,8), false, (6334/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [52, 10, 85, 92, 18, 69, 58], ⟨areaIndex (5,1,6), true, (76943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [51, 7, 79, 8, 80, 73], ⟨areaIndex (4,1,7), true, (133761/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 69, 77, 84, 82, 75, 67], ⟨areaIndex (4,5,6), true, (40017/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [50, 8, 25, 81, 79, 0, 14], ⟨areaIndex (5,6,7), true, (9301/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [50, 3, 79, 80, 82, 67, 2], ⟨areaIndex (4,6,7), true, (56773/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [8, 0, 29, 11, 100, 9], ⟨areaIndex (0,4,7), true, (54593/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,5, true⟩, [9, 1, 30, 12, 100, 95, 43], ⟨areaIndex (0,5,7), true, (10321/31250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,7), true, (10321/31250)⟩, ⟨areaIndex (0,4,7), true, (54593/250000)⟩, ⟨areaIndex (4,6,7), true, (56773/500000)⟩, ⟨areaIndex (5,6,7), true, (9301/62500)⟩, ⟨areaIndex (4,5,6), true, (40017/250000)⟩, ⟨areaIndex (4,1,7), true, (133761/500000)⟩, ⟨areaIndex (5,1,6), true, (76943/250000)⟩, ⟨areaIndex (4,6,8), false, (6334/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [10, 2, 31, 13, 76, 72, 6], ⟨areaIndex (5,1,7), true, (65353/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 4, 32, 76, 78, 70, 68], ⟨areaIndex (4,7,8), true, (31863/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,6, true⟩, [9, 66, 0, 4, 22, 19], ⟨areaIndex (3,6,7), true, (115263/1000000)⟩⟩, ⟨.polynomial 30, [63, 3, 78], ⟨areaIndex (0,3,7), false, (421667/1000000)⟩⟩, ⟨.polynomial 31, [103, 97, 1], ⟨areaIndex (0,3,7), true, (301263/1000000)⟩⟩, ⟨.polynomial 0, [104, 97, 22], ⟨areaIndex (0,3,8), true, (164241/500000)⟩⟩, ⟨.polynomial 32, [7, 97, 4], ⟨areaIndex (0,4,8), true, (54853/125000)⟩⟩, ⟨.polynomial 33, [21, 37, 82], ⟨areaIndex (2,3,5), true, (214437/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,5), true, (214437/500000)⟩, ⟨areaIndex (0,4,8), true, (54853/125000)⟩, ⟨areaIndex (0,3,8), true, (164241/500000)⟩, ⟨areaIndex (0,3,7), true, (301263/1000000)⟩, ⟨areaIndex (0,3,7), false, (421667/1000000)⟩, ⟨areaIndex (3,6,7), true, (115263/1000000)⟩, ⟨areaIndex (4,7,8), true, (31863/250000)⟩, ⟨areaIndex (5,1,7), true, (65353/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [93, 37, 6], ⟨areaIndex (2,4,8), true, (168343/500000)⟩⟩, ⟨.polynomial 35, [22, 6, 11], ⟨areaIndex (3,4,6), true, (179563/500000)⟩⟩, ⟨.polynomial 36, [12, 8, 74], ⟨areaIndex (4,6,8), true, (166999/500000)⟩⟩, ⟨.polynomial 2, [113, 103, 110, 4, 70], ⟨areaIndex (0,4,6), true, (212439/1000000)⟩⟩, ⟨.polynomial 5, [114, 87, 7, 92, 72], ⟨areaIndex (3,4,7), true, (131673/1000000)⟩⟩, ⟨.polynomial 6, [114, 90, 7, 93, 74], ⟨areaIndex (3,5,8), true, (7399/50000)⟩⟩, ⟨.polynomial 37, [113, 22, 2, 88, 24], ⟨areaIndex (0,1,6), true, (51137/500000)⟩⟩, ⟨.polynomial 38, [114, 4, 107, 5, 31], ⟨areaIndex (3,6,8), true, (42897/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,8), true, (42897/250000)⟩, ⟨areaIndex (0,1,6), true, (51137/500000)⟩, ⟨areaIndex (3,5,8), true, (7399/50000)⟩, ⟨areaIndex (3,4,7), true, (131673/1000000)⟩, ⟨areaIndex (0,4,6), true, (212439/1000000)⟩, ⟨areaIndex (4,6,8), true, (166999/500000)⟩, ⟨areaIndex (3,4,6), true, (179563/500000)⟩, ⟨areaIndex (2,4,8), true, (168343/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [120, 3, 11, 101, 31], ⟨areaIndex (2,3,7), true, (178833/1000000)⟩⟩, ⟨.polynomial 10, [104, 116, 21, 124, 100, 119, 77], ⟨areaIndex (2,4,6), true, (59133/500000)⟩⟩, ⟨.polynomial 40, [0, 12, 7, 125, 9, 117, 79], ⟨areaIndex (2,6,8), true, (126893/1000000)⟩⟩, ⟨.polynomial 41, [9, 110, 21, 13, 6, 111, 77], ⟨areaIndex (3,6,7), true, (34637/250000)⟩⟩, ⟨.polynomial 17, [100, 124, 116, 3, 121, 105, 81], ⟨areaIndex (2,5,7), true, (45929/250000)⟩⟩, ⟨.polynomial 42, [9, 96, 23, 122, 114, 101, 30], ⟨areaIndex (0,4,7), true, (28907/125000)⟩⟩, ⟨.polynomial 43, [103, 8, 86, 14, 3, 97, 31], ⟨areaIndex (2,7,8), true, (8147/62500)⟩⟩, ⟨.polynomial 44, [98, 12, 96, 27, 9, 25, 33], ⟨areaIndex (5,7,8), true, (130439/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,7,8), true, (130439/1000000)⟩, ⟨areaIndex (2,7,8), true, (8147/62500)⟩, ⟨areaIndex (0,4,7), true, (28907/125000)⟩, ⟨areaIndex (2,5,7), true, (45929/250000)⟩, ⟨areaIndex (3,6,7), true, (34637/250000)⟩, ⟨areaIndex (2,6,8), true, (126893/1000000)⟩, ⟨areaIndex (2,4,6), true, (59133/500000)⟩, ⟨areaIndex (2,3,7), true, (178833/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [104, 117, 120, 4, 125, 26, 85], ⟨areaIndex (5,6,7), true, (155929/1000000)⟩⟩, ⟨.polynomial 45, [20, 25, 100], ⟨areaIndex (0,3,5), true, (144907/200000)⟩⟩, ⟨.polynomial 46, [125, 11, 100], ⟨areaIndex (0,3,1), true, (144137/500000)⟩⟩, ⟨.polynomial 23, [126, 120, 7], ⟨areaIndex (0,3,7), true, (81137/250000)⟩⟩, ⟨.polynomial 24, [127, 120, 12], ⟨areaIndex (0,3,8), true, (89397/250000)⟩⟩, ⟨.polynomial 25, [7, 120, 27], ⟨areaIndex (0,4,8), true, (112927/250000)⟩⟩, ⟨.polynomial 47, [30, 121, 6], ⟨areaIndex (0,5,8), true, (553711/1000000)⟩⟩, ⟨.polynomial 26, [14, 10, 106], ⟨areaIndex (2,3,5), true, (455549/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,5), true, (455549/1000000)⟩, ⟨areaIndex (0,5,8), true, (553711/1000000)⟩, ⟨areaIndex (0,4,8), true, (112927/250000)⟩, ⟨areaIndex (0,3,8), true, (89397/250000)⟩, ⟨areaIndex (0,3,7), true, (81137/250000)⟩, ⟨areaIndex (0,3,1), true, (144137/500000)⟩, ⟨areaIndex (0,3,5), true, (144907/200000)⟩, ⟨areaIndex (5,6,7), true, (155929/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [19, 12, 34], ⟨areaIndex (3,4,6), true, (383767/1000000)⟩⟩, ⟨.polynomial 29, [8, 9, 97], ⟨areaIndex (5,6,8), true, (47421/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,4, false⟩, [95, 1, 22, 133, 95], ⟨areaIndex (0,4,6), false, (320927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,8, false⟩, [96, 2, 23, 134, 6, 112], ⟨areaIndex (3,6,8), true, (45719/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, false⟩, [96, 111, 36, 8, 97, 132], ⟨areaIndex (0,4,7), false, (162893/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [97, 112, 37, 9, 144, 5], ⟨areaIndex (2,3,7), true, (2894/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [98, 113, 38, 10, 140, 118], ⟨areaIndex (3,4,7), true, (67973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [99, 114, 39, 11, 9, 116, 108], ⟨areaIndex (4,7,8), true, (132481/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,7,8), true, (132481/1000000)⟩, ⟨areaIndex (3,4,7), true, (67973/500000)⟩, ⟨areaIndex (2,3,7), true, (2894/15625)⟩, ⟨areaIndex (0,4,7), false, (162893/500000)⟩, ⟨areaIndex (3,6,8), true, (45719/250000)⟩, ⟨areaIndex (0,4,6), false, (320927/1000000)⟩, ⟨areaIndex (5,6,8), true, (47421/125000)⟩, ⟨areaIndex (3,4,6), true, (383767/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [36, 20, 133, 139, 65, 116, 39], ⟨areaIndex (5,1,6), true, (318211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [100, 5, 133, 140, 15, 10], ⟨areaIndex (0,5,6), true, (23971/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [101, 6, 134, 141, 102, 28], ⟨areaIndex (3,5,6), false, (100057/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [100, 4, 128, 5, 129, 122], ⟨areaIndex (4,1,7), true, (54853/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [98, 4, 21, 129, 127, 48, 10], ⟨areaIndex (5,6,7), true, (161079/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [98, 4, 127, 128, 130, 115, 1], ⟨areaIndex (4,6,7), true, (5717/50000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,5, true⟩, [56, 0, 26, 7, 20, 142, 4], ⟨areaIndex (0,5,7), true, (168499/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [57, 1, 27, 8, 123, 119, 6], ⟨areaIndex (5,1,7), true, (332529/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (5,1,7), true, (332529/1000000)⟩, ⟨areaIndex (0,5,7), true, (168499/500000)⟩, ⟨areaIndex (4,6,7), true, (5717/50000)⟩, ⟨areaIndex (5,6,7), true, (161079/1000000)⟩, ⟨areaIndex (4,1,7), true, (54853/200000)⟩, ⟨areaIndex (3,5,6), false, (100057/200000)⟩, ⟨areaIndex (0,5,6), true, (23971/100000)⟩, ⟨areaIndex (5,1,6), true, (318211/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [5, 3, 28, 123, 125, 117, 37], ⟨areaIndex (4,7,8), true, (689/5000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,6, true⟩, [56, 113, 0, 3, 16, 13], ⟨areaIndex (3,6,7), true, (17453/125000)⟩⟩, ⟨.polynomial 30, [22, 3, 125], ⟨areaIndex (0,3,5), true, (377273/500000)⟩⟩, ⟨.polynomial 30, [111, 4, 126], ⟨areaIndex (0,3,7), false, (414941/1000000)⟩⟩, ⟨.polynomial 31, [151, 145, 2], ⟨areaIndex (0,3,7), true, (40703/125000)⟩⟩, ⟨.polynomial 0, [152, 145, 17], ⟨areaIndex (0,3,8), true, (92219/250000)⟩⟩, ⟨.polynomial 48, [7, 145, 30], ⟨areaIndex (0,5,8), true, (560437/1000000)⟩⟩, ⟨.polynomial 35, [16, 5, 9], ⟨areaIndex (3,4,6), true, (38991/100000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,6), true, (38991/100000)⟩, ⟨areaIndex (0,5,8), true, (560437/1000000)⟩, ⟨areaIndex (0,3,8), true, (92219/250000)⟩, ⟨areaIndex (0,3,7), true, (40703/125000)⟩, ⟨areaIndex (0,3,7), false, (414941/1000000)⟩, ⟨areaIndex (0,3,5), true, (377273/500000)⟩, ⟨areaIndex (3,6,7), true, (17453/125000)⟩, ⟨areaIndex (4,7,8), true, (689/5000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [10, 7, 120], ⟨areaIndex (4,6,8), true, (17257/50000)⟩⟩, ⟨.polynomial 3, [6, 149, 156, 2, 116], ⟨areaIndex (0,5,6), true, (246599/1000000)⟩⟩, ⟨.polynomial 5, [160, 133, 5, 138, 118], ⟨areaIndex (3,4,7), true, (8509/62500)⟩⟩, ⟨.polynomial 6, [8, 136, 5, 139, 120], ⟨areaIndex (3,5,8), true, (79837/500000)⟩⟩, ⟨.polynomial 38, [159, 3, 152, 4, 107], ⟨areaIndex (0,4,6), true, (55143/250000)⟩⟩, ⟨.polynomial 38, [160, 4, 153, 5, 26], ⟨areaIndex (3,6,8), true, (106503/500000)⟩⟩, ⟨.polynomial 39, [166, 3, 9, 147, 25], ⟨areaIndex (2,3,7), true, (104773/500000)⟩⟩, ⟨.polynomial 49, [167, 14, 154, 148, 26], ⟨areaIndex (2,7,8), true, (72279/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,7,8), true, (72279/500000)⟩, ⟨areaIndex (2,3,7), true, (104773/500000)⟩, ⟨areaIndex (3,6,8), true, (106503/500000)⟩, ⟨areaIndex (0,4,6), true, (55143/250000)⟩, ⟨areaIndex (3,5,8), true, (79837/500000)⟩, ⟨areaIndex (3,4,7), true, (8509/62500)⟩, ⟨areaIndex (0,5,6), true, (246599/1000000)⟩, ⟨areaIndex (4,6,8), true, (17257/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 50, [11, 18, 157, 5, 27], ⟨areaIndex (3,6,7), true, (153147/1000000)⟩⟩, ⟨.polynomial 51, [6, 157, 16, 164, 142, 158, 30], ⟨areaIndex (3,7,8), true, (21267/200000)⟩⟩, ⟨.polynomial 17, [146, 170, 162, 3, 15, 151, 127], ⟨areaIndex (2,5,7), true, (195347/1000000)⟩⟩, ⟨.polynomial 42, [6, 142, 21, 16, 160, 147, 24], ⟨areaIndex (0,4,7), true, (242279/1000000)⟩⟩, ⟨.polynomial 44, [143, 11, 2, 72, 8, 22, 78], ⟨areaIndex (5,7,8), true, (70027/500000)⟩⟩, ⟨.polynomial 20, [149, 162, 165, 4, 18, 23, 130], ⟨areaIndex (5,6,7), true, (165073/1000000)⟩⟩, ⟨.polynomial 52, [150, 162, 166, 8, 19, 13, 131], ⟨areaIndex (5,6,8), true, (39857/100000)⟩⟩, ⟨.polynomial 53, [18, 3, 12], ⟨areaIndex (0,3,4), true, (704047/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,4), true, (704047/1000000)⟩, ⟨areaIndex (5,6,8), true, (39857/100000)⟩, ⟨areaIndex (5,6,7), true, (165073/1000000)⟩, ⟨areaIndex (5,7,8), true, (70027/500000)⟩, ⟨areaIndex (0,4,7), true, (242279/1000000)⟩, ⟨areaIndex (2,5,7), true, (195347/1000000)⟩, ⟨areaIndex (3,7,8), true, (21267/200000)⟩, ⟨areaIndex (3,6,7), true, (153147/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 54, [133, 18, 121], ⟨areaIndex (0,4,8), false, (595487/1000000)⟩⟩, ⟨.polynomial 22, [133, 46, 149], ⟨areaIndex (0,5,1), true, (164927/1000000)⟩⟩, ⟨.polynomial 45, [21, 27, 149], ⟨areaIndex (0,3,5), true, (377811/500000)⟩⟩, ⟨.polynomial 23, [174, 168, 10], ⟨areaIndex (0,3,7), true, (339147/1000000)⟩⟩, ⟨.polynomial 24, [175, 168, 14], ⟨areaIndex (0,3,8), true, (199503/500000)⟩⟩, ⟨.polynomial 47, [30, 168, 8], ⟨areaIndex (0,5,8), true, (142513/250000)⟩⟩, ⟨.polynomial 26, [15, 11, 153], ⟨areaIndex (2,3,5), true, (497893/1000000)⟩⟩, ⟨.polynomial 27, [20, 14, 33], ⟨areaIndex (3,4,6), true, (403631/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,6), true, (403631/1000000)⟩, ⟨areaIndex (2,3,5), true, (497893/1000000)⟩, ⟨areaIndex (0,5,8), true, (142513/250000)⟩, ⟨areaIndex (0,3,8), true, (199503/500000)⟩, ⟨areaIndex (0,3,7), true, (339147/1000000)⟩, ⟨areaIndex (0,3,5), true, (377811/500000)⟩, ⟨areaIndex (0,5,1), true, (164927/1000000)⟩, ⟨areaIndex (0,4,8), false, (595487/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [90, 129, 23], ⟨areaIndex (3,6,8), false, (1513/5000)⟩⟩, ⟨.polynomial 28, [156, 16, 11], ⟨areaIndex (3,5,6), true, (20561/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,5, true⟩, [143, 2, 21, 181, 142, 162], ⟨areaIndex (3,5,6), false, (494717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [143, 1, 25, 182, 144, 179], ⟨areaIndex (0,4,6), false, (299401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, false⟩, [144, 159, 37, 8, 145, 180], ⟨areaIndex (0,4,7), false, (77127/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [145, 160, 38, 9, 192, 6], ⟨areaIndex (2,3,7), true, (210083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [146, 161, 39, 10, 14, 166], ⟨areaIndex (3,4,7), true, (139731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [35, 22, 180, 186, 13, 163, 39], ⟨areaIndex (5,1,6), true, (65451/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,1,6), true, (65451/200000)⟩, ⟨areaIndex (3,4,7), true, (139731/1000000)⟩, ⟨areaIndex (2,3,7), true, (210083/1000000)⟩, ⟨areaIndex (0,4,7), false, (77127/250000)⟩, ⟨areaIndex (0,4,6), false, (299401/1000000)⟩, ⟨areaIndex (3,5,6), false, (494717/1000000)⟩, ⟨areaIndex (3,5,6), true, (20561/50000)⟩, ⟨areaIndex (3,6,8), false, (1513/5000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [147, 26, 180, 187, 13, 10], ⟨areaIndex (0,5,6), true, (62151/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,8, false⟩, [148, 27, 181, 188, 16, 138], ⟨areaIndex (4,6,8), false, (403399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [147, 3, 175, 4, 176, 169], ⟨areaIndex (4,1,7), true, (278799/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [145, 42, 27, 176, 174, 95, 20], ⟨areaIndex (5,6,7), true, (3327/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [145, 4, 174, 175, 177, 162, 1], ⟨areaIndex (4,6,7), true, (114873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,5, true⟩, [103, 0, 28, 6, 18, 189, 4], ⟨areaIndex (0,5,7), true, (173939/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [11, 2, 29, 169, 171, 163, 37], ⟨areaIndex (4,7,8), true, (70199/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,6, true⟩, [5, 159, 0, 2, 15, 33], ⟨areaIndex (3,6,7), true, (153709/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,6,7), true, (153709/1000000)⟩, ⟨areaIndex (4,7,8), true, (70199/500000)⟩, ⟨areaIndex (0,5,7), true, (173939/500000)⟩, ⟨areaIndex (4,6,7), true, (114873/1000000)⟩, ⟨areaIndex (5,6,7), true, (3327/20000)⟩, ⟨areaIndex (4,1,7), true, (278799/1000000)⟩, ⟨areaIndex (4,6,8), false, (403399/1000000)⟩, ⟨areaIndex (0,5,6), true, (62151/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [20, 28, 9], ⟨areaIndex (0,3,4), true, (721157/1000000)⟩⟩, ⟨.polynomial 30, [21, 3, 172], ⟨areaIndex (0,3,5), true, (31201/40000)⟩⟩, ⟨.polynomial 30, [158, 4, 173], ⟨areaIndex (0,3,7), false, (404061/1000000)⟩⟩, ⟨.polynomial 31, [198, 192, 3], ⟨areaIndex (0,3,7), true, (339709/1000000)⟩⟩, ⟨.polynomial 32, [32, 191, 5], ⟨areaIndex (0,4,8), true, (475677/1000000)⟩⟩, ⟨.polynomial 35, [14, 5, 8], ⟨areaIndex (3,4,6), true, (408313/1000000)⟩⟩, ⟨.polynomial 36, [9, 7, 166], ⟨areaIndex (4,6,8), true, (348271/1000000)⟩⟩, ⟨.polynomial 57, [5, 196, 202, 9, 4], ⟨areaIndex (0,5,6), true, (259601/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,5,6), true, (259601/1000000)⟩, ⟨areaIndex (4,6,8), true, (348271/1000000)⟩, ⟨areaIndex (3,4,6), true, (408313/1000000)⟩, ⟨areaIndex (0,4,8), true, (475677/1000000)⟩, ⟨areaIndex (0,3,7), true, (339709/1000000)⟩, ⟨areaIndex (0,3,7), false, (404061/1000000)⟩, ⟨areaIndex (0,3,5), true, (31201/40000)⟩, ⟨areaIndex (0,3,4), true, (721157/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [7, 179, 4, 184, 164], ⟨areaIndex (3,4,7), true, (70859/500000)⟩⟩, ⟨.polynomial 38, [204, 2, 197, 3, 24], ⟨areaIndex (0,4,6), true, (9301/40000)⟩⟩, ⟨.polynomial 38, [205, 3, 198, 4, 22], ⟨areaIndex (3,6,8), true, (23501/100000)⟩⟩, ⟨.polynomial 50, [7, 14, 200, 2, 22], ⟨areaIndex (3,6,7), true, (169211/1000000)⟩⟩, ⟨.polynomial 42, [2, 183, 15, 10, 201, 188, 25], ⟨areaIndex (0,4,7), true, (126991/500000)⟩⟩, ⟨.polynomial 20, [189, 202, 205, 1, 11, 16, 170], ⟨areaIndex (5,6,7), true, (4333/25000)⟩⟩, ⟨.polynomial 58, [171, 209, 4], ⟨areaIndex (3,4,6), false, (472169/1000000)⟩⟩, ⟨.polynomial 53, [11, 2, 6], ⟨areaIndex (0,3,4), true, (735409/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,4), true, (735409/1000000)⟩, ⟨areaIndex (3,4,6), false, (472169/1000000)⟩, ⟨areaIndex (5,6,7), true, (4333/25000)⟩, ⟨areaIndex (0,4,7), true, (126991/500000)⟩, ⟨areaIndex (3,6,7), true, (169211/1000000)⟩, ⟨areaIndex (3,6,8), true, (23501/100000)⟩, ⟨areaIndex (0,4,6), true, (9301/40000)⟩, ⟨areaIndex (3,4,7), true, (70859/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [173, 3, 7], ⟨areaIndex (0,3,7), false, (200997/500000)⟩⟩, ⟨.polynomial 54, [174, 36, 162], ⟨areaIndex (0,4,8), false, (565357/1000000)⟩⟩, ⟨.polynomial 54, [175, 13, 163], ⟨areaIndex (0,3,8), false, (244343/500000)⟩⟩, ⟨.polynomial 45, [15, 21, 190], ⟨areaIndex (0,3,5), true, (780587/1000000)⟩⟩, ⟨.polynomial 23, [215, 209, 8], ⟨areaIndex (0,3,7), true, (355211/1000000)⟩⟩, ⟨.polynomial 24, [216, 209, 10], ⟨areaIndex (0,3,8), true, (42101/100000)⟩⟩, ⟨.polynomial 25, [9, 209, 23], ⟨areaIndex (0,4,8), true, (24369/50000)⟩⟩, ⟨.polynomial 27, [14, 11, 26], ⟨areaIndex (3,4,6), true, (212901/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,6), true, (212901/500000)⟩, ⟨areaIndex (0,4,8), true, (24369/50000)⟩, ⟨areaIndex (0,3,8), true, (42101/100000)⟩, ⟨areaIndex (0,3,7), true, (355211/1000000)⟩, ⟨areaIndex (0,3,5), true, (780587/1000000)⟩, ⟨areaIndex (0,3,8), false, (244343/500000)⟩, ⟨areaIndex (0,4,8), false, (565357/1000000)⟩, ⟨areaIndex (0,3,7), false, (200997/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [9, 12, 27], ⟨areaIndex (3,4,7), false, (37617/200000)⟩⟩, ⟨.polynomial 55, [10, 170, 18], ⟨areaIndex (3,6,8), false, (36321/125000)⟩⟩, ⟨.polynomial 55, [11, 15, 19], ⟨areaIndex (3,4,8), true, (13889/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [185, 206, 19, 228, 14, 208, 193], ⟨areaIndex (4,6,7), true, (14499/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,5, true⟩, [185, 4, 18, 223, 184, 204], ⟨areaIndex (3,5,6), false, (482057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,8, false⟩, [186, 5, 19, 224, 7, 2], ⟨areaIndex (3,6,8), true, (47537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, false⟩, [186, 201, 32, 9, 187, 222], ⟨areaIndex (0,4,7), false, (36187/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [187, 202, 33, 10, 187], ⟨areaIndex (0,5,7), false, (49591/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,7), false, (49591/125000)⟩, ⟨areaIndex (0,4,7), false, (36187/125000)⟩, ⟨areaIndex (3,6,8), true, (47537/200000)⟩, ⟨areaIndex (3,5,6), false, (482057/1000000)⟩, ⟨areaIndex (4,6,7), true, (14499/125000)⟩, ⟨areaIndex (3,4,8), true, (13889/125000)⟩, ⟨areaIndex (3,6,8), false, (36321/125000)⟩, ⟨areaIndex (3,4,7), false, (37617/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [188, 203, 34, 11, 16, 208], ⟨areaIndex (3,4,7), true, (146131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [16, 21, 222, 228, 13, 35], ⟨areaIndex (0,5,6), true, (130533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, true⟩, [17, 22, 223, 229, 191, 9], ⟨areaIndex (3,4,6), false, (472119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,7, false⟩, [18, 23, 224, 230, 3, 206], ⟨areaIndex (5,6,7), false, (3833/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [17, 6, 224, 231, 20, 13], ⟨areaIndex (0,4,6), true, (3636/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,8, false⟩, [18, 7, 225, 232, 19, 182], ⟨areaIndex (4,6,8), false, (190947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,5, true⟩, [3, 10, 26, 5, 18, 230, 4], ⟨areaIndex (0,5,7), true, (362567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 25, 27, 210, 12, 204, 32], ⟨areaIndex (4,7,8), true, (148759/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,7,8), true, (148759/1000000)⟩, ⟨areaIndex (0,5,7), true, (362567/1000000)⟩, ⟨areaIndex (4,6,8), false, (190947/500000)⟩, ⟨areaIndex (0,4,6), true, (3636/15625)⟩, ⟨areaIndex (5,6,7), false, (3833/20000)⟩, ⟨areaIndex (3,4,6), false, (472119/1000000)⟩, ⟨areaIndex (0,5,6), true, (130533/500000)⟩, ⟨areaIndex (3,4,7), true, (146131/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 3,6, true⟩, [2, 200, 0, 12, 16, 10], ⟨areaIndex (3,6,7), true, (43971/250000)⟩⟩, ⟨.polynomial 59, [198, 236, 4], ⟨areaIndex (3,4,6), false, (47199/100000)⟩⟩, ⟨.polynomial 56, [21, 29, 9], ⟨areaIndex (0,3,4), true, (188831/250000)⟩⟩, ⟨.polynomial 30, [22, 4, 214], ⟨areaIndex (0,3,5), true, (405389/500000)⟩⟩, ⟨.polynomial 30, [200, 5, 215], ⟨areaIndex (0,3,7), false, (97343/250000)⟩⟩, ⟨.polynomial 31, [240, 234, 4], ⟨areaIndex (0,3,7), true, (90471/250000)⟩⟩, ⟨.polynomial 35, [13, 5, 18], ⟨areaIndex (3,4,6), true, (438007/1000000)⟩⟩, ⟨.polynomial 36, [19, 7, 207], ⟨areaIndex (4,6,8), true, (357751/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,8), true, (357751/1000000)⟩, ⟨areaIndex (3,4,6), true, (438007/1000000)⟩, ⟨areaIndex (0,3,7), true, (90471/250000)⟩, ⟨areaIndex (0,3,7), false, (97343/250000)⟩, ⟨areaIndex (0,3,5), true, (405389/500000)⟩, ⟨areaIndex (0,3,4), true, (188831/250000)⟩, ⟨areaIndex (3,4,6), false, (47199/100000)⟩, ⟨areaIndex (3,6,7), true, (43971/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 60, [5, 237, 243, 35, 3], ⟨areaIndex (0,4,6), true, (60267/250000)⟩⟩, ⟨.polynomial 5, [6, 220, 3, 225, 205], ⟨areaIndex (3,4,7), true, (37387/250000)⟩⟩, ⟨.polynomial 61, [7, 215, 242, 23, 32], ⟨areaIndex (3,4,5), true, (164009/1000000)⟩⟩, ⟨.polynomial 62, [8, 23, 2, 1, 9], ⟨areaIndex (0,4,7), true, (131001/500000)⟩⟩, ⟨.polynomial 63, [244, 12, 0, 217, 34], ⟨areaIndex (4,5,7), true, (9633/100000)⟩⟩, ⟨.polynomial 38, [248, 5, 241, 6, 27], ⟨areaIndex (0,4,6), true, (63673/250000)⟩⟩, ⟨.polynomial 50, [8, 26, 243, 4, 23], ⟨areaIndex (3,6,7), true, (193037/1000000)⟩⟩, ⟨.polynomial 64, [226, 27, 0, 2, 19], ⟨areaIndex (3,4,7), true, (153313/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,4,7), true, (153313/1000000)⟩, ⟨areaIndex (3,6,7), true, (193037/1000000)⟩, ⟨areaIndex (0,4,6), true, (63673/250000)⟩, ⟨areaIndex (4,5,7), true, (9633/100000)⟩, ⟨areaIndex (0,4,7), true, (131001/500000)⟩, ⟨areaIndex (3,4,5), true, (164009/1000000)⟩, ⟨areaIndex (3,4,7), true, (37387/250000)⟩, ⟨areaIndex (0,4,6), true, (60267/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [2, 227, 28, 12, 245, 5, 27], ⟨areaIndex (0,4,7), true, (55173/200000)⟩⟩, ⟨.polynomial 53, [214, 0, 1], ⟨areaIndex (0,3,7), false, (92129/250000)⟩⟩, ⟨.polynomial 23, [0, 247, 3], ⟨areaIndex (0,3,6), false, (82479/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,6), false, (82479/1000000)⟩, ⟨areaIndex (0,3,7), false, (92129/250000)⟩, ⟨areaIndex (0,4,7), true, (55173/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hACP hAPR hBEP hBFP hBHP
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
  exact false_of_endpoints (index := areaIndex (0,3,6))
    (l := 254) (u := 0) (low := (93/1000)) (high := (82479/1000000))
    hstate25 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hACP hAPR hBEP hBFP hBHP
  have hbox := Stage1.phaseOne_box p hc hbox hACP hAPR hBEP hBFP hBHP
  exact Stage2.excluded p hc hbox hACP hAPR hBEP hBFP hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rppppm
